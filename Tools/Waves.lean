import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import Lean.Util.SCC
import NetworkPQC.BGP.Guard
import NetworkPQC.BGP.Algorithms.Cost
import NetworkPQC.PQC.Requirements
import NetworkPQC.Migration.Budget

/-! Offline planner. The solver proposes an order and supplies graph
walks. A separate Lean checker certifies every successful proposal
before it is used. Input data and presentation are outside the proof. -/

open Lean NetworkPQC NetworkPQC.Migration NetworkPQC.Migration.Certificate

namespace WavesCLI

open NetworkPQC.PQC

/-- The legacy numbers are local shorthands for ML-DSA choices.
All other inputs require an exact name. -/
def parseSuite (j : Json) : Except String Sig := do
  if let Json.str s := j then
    if let some a := Sig.parse s then return a
  else if let .ok n := (fromJson? j : Except String Nat) then
    match n with
    | 44 => return .ml44
    | 65 => return .ml65
    | 87 => return .ml87
    | _ => pure ()
  throw "署名方式名が不明です。--catalog の名前、または数値44・65・87を指定してください。"

instance : FromJson Sig := ⟨parseSuite⟩
instance : ToJson Sig := ⟨fun a => .str a.name⟩

structure Link where
  source : Nat
  receiver : Nat
  hops : Nat
  suite : Sig
  extra : Nat
  extended : Bool
  dual : Bool
  fromSuite? : Option Sig := none
  deriving FromJson, ToJson

structure Rule where
  left : Nat
  right : Nat
  before : Bool
  leftOnly : Bool
  rightOnly : Bool
  after : Bool
  deriving FromJson, ToJson

def Rule.table (r : Rule) : Test Nat :=
  ⟨r.left,r.right,r.before,r.leftOnly,r.rightOnly,r.after⟩

structure Scenario where
  name : String
  nodes : List Nat
  targets : List Nat
  frozen : List Nat
  maxBatch : Nat
  maxEarly : Nat
  feeds : List Link
  checks : List Rule
  deriving FromJson, ToJson

structure Sizes where
  source : Nat
  receiver : Nat
  old : Nat
  pq : Nat
  dual : Nat
  limit : Nat
  bridge : Bool
  deriving ToJson

open NetworkPQC.BGP in
def Link.cost (a : Link) : Except String (Test Nat × Sizes) := do
  unless validAS a.source && validAS a.receiver do
    throw "BGPsecのAS番号は1以上4294967295以下で指定してください。"
  if a.source == a.receiver then throw "BGPsecの送受信者が同じです。"
  if a.hops == 0 then throw "BGPsecの経路には1区間以上が必要です。"
  let w : Algorithms.Work :=
    ⟨a.source,a.receiver,a.hops,a.extra,a.extended,a.dual,a.fromSuite?⟩
  let test := w.entry a.suite
  return (test,⟨a.source,a.receiver,w.single (Algorithms.initial w.previous),
    w.single a.suite.bytes,w.overlap a.suite,limit a.extended,test.leftOnly⟩)

abbrev Graph := Std.HashMap Nat (List Nat)

def adjacency (E : Edges) : Graph :=
  E.foldl (fun g (x,y) => g.insert x (y :: g.getD x [])) {}

def discover (n : Nat) (g : Graph) (seeds : List Nat) : Std.HashSet Nat × Edges := Id.run do
  let mut q := seeds.toArray
  let mut seen := Std.HashSet.ofList seeds
  let mut tree : Array (Nat × Nat) := #[]
  for i in [:n] do
    if h : i < q.size then
      let v := q[i]
      for w in g.getD v [] do
        unless seen.contains w do
          seen := seen.insert w
          q := q.push w
          tree := tree.push (v,w)
    else break
  return (seen,tree.toList)

/-- Emit prerequisites first. Move entire components into the early
prefix. The checker validates the order and the exact checkpoint. -/
def propose (nodes targets : List Nat) (E : Edges) : Proposal := Id.run do
  let g := adjacency E
  let (earlySet,tree) := discover nodes.length g targets
  let parts := Lean.SCC.scc nodes (fun v => g.getD v [])
  let (first,rest) := parts.partition fun c => earlySet.contains (c.headD 0)
  let groups := (first ++ rest).toArray.map List.toArray
  let mut lookup : Std.HashMap Nat (Nat × Nat) := {}
  let mut width := 0
  let mut wave := 0
  for i in [:groups.size] do
    let group := groups[i]!
    if group.size > width then
      width := group.size
      wave := i
    for j in [:group.size] do
      lookup := lookup.insert group[j]! (i,j)
  let owner := fun i j => ((groups[i]?.getD #[])[j]?).getD 0
  let table : Table := ⟨fun x => (lookup.getD x (0,0)).1,fun x => (lookup.getD x (0,0)).2,owner⟩
  let pivot := owner wave 0
  let out := discover nodes.length g [pivot]
  let back := discover nodes.length (adjacency (backward E)) [pivot]
  return ⟨table,width,⟨wave,pivot,out.2,back.2⟩,first.length,tree⟩

structure Plan where
  width : Nat
  waves : List (List Nat)
  boundary : Nat
  required : List Nat
  conflicts : List Nat
  possible : Bool
  interleaved : Bool
  deriving ToJson

structure Report where
  name : String
  population : Nat
  sizes : List Sizes
  failedBefore : List (Nat × Nat)
  failedAfter : List (Nat × Nat)
  plan : Option Plan
  deriving ToJson

/-- Render from the checked forward map. Input IDs are unique.
The order within a wave has no semantic meaning. -/
def render (xs : List Nat) (p : Proposal) : List (List Nat) := Id.run do
  let mut groups : Array (List Nat) := Array.replicate xs.length []
  for x in xs.reverse do
    groups := groups.modify (p.table.time x) (x :: ·)
  return (groups.filter (fun g => !g.isEmpty)).toList

def analyze (s : Scenario) : Except String Report := do
  if s.nodes.isEmpty then throw "母集団が空です。"
  let U := Std.HashSet.ofList s.nodes
  for ids in [s.nodes,s.targets,s.frozen] do
    unless (Std.HashSet.ofList ids).size == ids.length do throw "IDが重複しています。"
    unless ids.all (U.contains ·) do throw "対象または保留に母集団外のIDがあります。"
  let (entries,sizes) := (← s.feeds.mapM Link.cost).unzip
  let tests := entries ++ s.checks.map Rule.table
  unless inScope s.nodes tests do throw "接続条件に母集団外のIDがあります。"
  let failed (f : Test Nat → Bool) :=
    (tests.filter (fun e => !f e)).map fun e => (e.left,e.right)
  unless endpoints tests do
    return ⟨s.name,s.nodes.length,sizes,failed Test.before,failed Test.after,none⟩
  let E := needs tests
  let p := propose s.nodes s.targets E
  unless verify s.nodes s.targets tests p do
    throw "証明書の検査に失敗しました。実現可能性は判定できません。"
  let groups := render s.nodes p
  -- The mathematical time function permits gaps. The compact output
  -- format requires a contiguous numbering starting at zero.
  unless groups.zipIdx.all (fun (xs,i) => xs.all (fun x => p.table.time x == i)) &&
      groups.flatten.length == s.nodes.length && p.boundary ≤ groups.length do
    throw "切替順序を連続したステップに変換できません。"
  let ok := allows s.nodes s.frozen tests p s.maxEarly s.maxBatch
  let plan : Plan := ⟨p.width,groups,p.boundary,cohort s.nodes p,conflicts s.nodes s.frozen p,
    ok false,ok true⟩
  return ⟨s.name,s.nodes.length,sizes,[],[],some plan⟩

def readScenarios (input : String) : Except String (List Scenario) := do
  let xs : List Scenario ← fromJson? (← Json.parse input)
  if xs.isEmpty then throw "シナリオがありません。"
  return xs

def process (raw : String) : Except String (List Report) := do
  (← readScenarios raw).mapM fun s => (analyze s).mapError (s.name ++ "　" ++ ·)

def flag (b : Bool) := if b then "可能" else "不可"

structure Profile where
  name : String
  family : String
  draft : Bool
  signature : Nat
  publicKey : Nat
  capacity : List Nat
  deriving ToJson

def profile (a : Sig) : Profile :=
  let family := match a.family with
    | .ml => "ML-DSA"
    | .slh => "SLH-DSA"
    | .fn => "FN-DSA"
  ⟨a.name,family,a.draft,a.bytes,a.pkBytes,BGP.Profiles.row a.bytes⟩

def catalog := (toJson (Sig.all.map profile)).compress

structure Trial where
  suite : Sig
  draft : Bool
  result : Report
  deriving ToJson

structure Thresholds where
  eligible : List Sig
  basic : Option Nat
  oneName : Option Nat
  oneFamily : Option Nat
  coordinatedFamily : Option Nat
  deriving ToJson

/-- Use only FIPS 204 and 205 targets when counting alternatives.
All nodes in the policy inventory are required to agree on one name.
Choices are counted *after* the schedule, budget and freeze tests. -/
def thresholds (trials : List Trial) (roles : Nat) (partialWaves : Bool) : Thresholds :=
  let eligible := trials.filterMap fun t => do
    let p ← t.result.plan
    guard (!t.draft && (if partialWaves then p.interleaved else p.possible))
    return t.suite
  let b := eligible.toFinset
  let bound := quota standards.card roles
  ⟨eligible,bound b.card,bound (b.card - 1),bound (residual b),
    if (b.image Sig.family).card > 1 then some 2 else none⟩

structure Comparison where
  name : String
  population : Nat
  trials : List Trial
  atomic : Thresholds
  interleaved : Thresholds
  deriving ToJson

def compareAll (s : Scenario) : Except String Comparison := do
  if s.feeds.isEmpty then
    let _ ← analyze s
    let empty := thresholds [] s.nodes.length false
    return ⟨s.name,s.nodes.length,[],empty,empty⟩
  let trials ← Sig.all.mapM fun a => do
    let r ← analyze {s with feeds := s.feeds.map fun l => {l with suite := a}}
    return (⟨a,a.draft,r⟩ : Trial)
  let n := s.nodes.length
  return ⟨s.name,n,trials,thresholds trials n false,thresholds trials n true⟩

def compareInput (input : String) : Except String (List Comparison) := do
  (← readScenarios input).mapM fun s => (compareAll s).mapError (s.name ++ "　" ++ ·)

def describe (t : Thresholds) (mode : String) : String :=
  let count := fun v : Option Nat => (v.map toString).getD "不可"
  let names := if t.eligible.isEmpty then "なし" else String.intercalate "、" (t.eligible.map (·.name))
  String.intercalate "\n" [
    s!"  {mode}で予算内の方式　{names}",
    s!"    各拠点の最低対応数　停止なし {count t.basic}　1方式停止 {count t.oneName}　1系統停止 {count t.oneFamily}　事前調整で1系統停止 {count t.coordinatedFamily}"]

def renderComparison (c : Comparison) : String := Id.run do
  if c.trials.isEmpty then return s!"{c.name}　BGPsec接続がなく、比較対象外です。"
  let mut lines := #[s!"{c.name}（{c.population}拠点）",
    "  切替先　最大の共存時サイズ　最小同時数　先行数　予算内で一括反映／部分反映"]
  for t in c.trials do
    let name := t.suite.name ++ (if t.draft then "（草案）" else "")
    let maxBytes := t.result.sizes.foldl (fun n v => max n v.dual) 0
    let state := match t.result.plan with
      | none => s!"開始時の不成立 {t.result.failedBefore.length}件、完了時の不成立 {t.result.failedAfter.length}件"
      | some p => s!"{p.width}　{p.required.length}　{flag p.possible}／{flag p.interleaved}"
    lines := lines.push s!"  {name}　{maxBytes} B　{state}"
  lines := lines.push "  対応数の母集団はFIPS 204・205の15方式。全拠点で同じ方式を使い、停止後に計画を選びます。"
  lines := lines.push (describe c.atomic "一括反映")
  lines := lines.push (describe c.interleaved "部分反映")
  return String.intercalate "\n" lines.toList

def shortList {α : Type} [ToString α] (xs : List α) :=
  if xs.length ≤ 20 then toString xs else s!"{xs.take 20} ほか{xs.length - 20}件"

def summary (r : Report) : String := Id.run do
  let mut rows := [s!"{r.name}（全{r.population}台）"]
  for v in r.sizes.take 12 do
    let mix := if v.bridge then "移行中も配送可" else "片側だけの切替不可"
    rows := s!"  {v.source}→{v.receiver}　切替前 {v.old} / 切替後 {v.pq} / 共存時 {v.dual} B　上限 {v.limit} B　{mix}" :: rows
  if r.sizes.length > 12 then rows := "  残りの接続は --json で確認できます。" :: rows
  match r.plan with
  | none =>
    rows := "  開始または完了状態で条件を満たさないため移行不可" :: rows
    rows := s!"  開始時の不成立 {shortList r.failedBefore}　完了時の不成立 {shortList r.failedAfter}" :: rows
  | some plan =>
    rows := s!"  最小同時切替台数 {plan.width}　対象の切替までに必要 {plan.required.length}/{r.population}台 {shortList plan.required}" :: rows
    rows := s!"  保留と衝突 {shortList plan.conflicts}　指定上限で一括反映 {flag plan.possible}　部分反映を許容 {flag plan.interleaved}" :: rows
    let label := if plan.possible then "切替順" else "上限と保留を外した場合の切替順"
    rows := s!"  {label} {shortList plan.waves}　対象到達まで {plan.boundary}回" :: rows
  return String.intercalate "\n" rows.reverse

def parseTiming (args : List String) : Except String Timing := do
  let some [lo,hi,a,b] := args.mapM String.toNat?
    | throw "切替時刻と配送遅延の下限・上限を4個の非負整数で指定してください。"
  if lo > hi || a > b then throw "下限は上限以下にしてください。"
  return ⟨lo,hi,a,b⟩

/-- A per-feed timing calculation. The link may choose its sending
format independently at every tick, outside the batch scheduling model. -/
def guardReport (w : Timing) (rows : List Report) : String := Id.run do
  let mut lines := #[s!"切替時刻 {w.earliest}〜{w.latest}　配送遅延 {w.fast}〜{w.slow}　時刻は整数",
    s!"両方の受信方針に届き得る送信区間 [{w.start}, {w.stop})　{w.width}刻み",
    "各接続を独立に計算。毎刻1件を想定し、区間外は切替前と切替後の方式をそれぞれ使います。"]
  for r in rows do
    unless r.sizes.isEmpty do
      lines := lines.push r.name
      for v in r.sizes do
        let note :=
          if v.old > v.limit || v.pq > v.limit then "切替前後のサイズ条件が不成立"
          else if w.width = 0 || v.dual = v.old then "併記・保留ともに不要"
          else if v.bridge then "区間中は併記。保留0件"
          else s!"最低{w.width}件を保留"
        lines := lines.push s!"  {v.source}→{v.receiver}　{note}"
  return String.intercalate "\n" lines.toList

/-- Data used in the offline five-node demonstrator. For each four-bit
bridge mask and each target ID, certify width and the ordering. -/
def labTable : Except String String := do
  let ids := [64496,64497,64498,64499,64500]
  let mut cases : Array Plan := #[]
  for mask in [:16] do
    let links := (List.range 4).map fun j =>
      Link.mk (64496+j) (64497+j) 1 .ml44 (if j < 2 then 1550 else 0) true (mask.testBit j) none
    for target in ids do
      let r ← analyze ⟨"lab",ids,[target],[],5,5,links,[]⟩
      let some plan := r.plan | throw "Missing lab plan."
      cases := cases.push plan
  let mut sizes : Array Sizes := #[]
  for extra in [1550,0] do
    for ext in [false,true] do
      for both in [false,true] do
        let (_,v) ← (Link.mk 64496 64497 1 .ml44 extra ext both none).cost
        sizes := sizes.push v
  return (Json.mkObj [("plans",toJson cases),("sizes",toJson sizes)]).compress

def help := String.intercalate "\n" [
  "lake env lean --run Tools/Waves.lean [--json] examples/waves.json",
  "lake env lean --run Tools/Waves.lean --guard 10 13 1 4 examples/waves.json",
  "lake env lean --run Tools/Waves.lean --compare examples/algorithms.json",
  "  --catalog で17方式の署名長・公開鍵長・容量をJSON出力します。",
  "  --compare FILE は全接続の切替先だけを一括変更して比較します。--compare-json FILE は詳細をJSON出力します。",
  "  --guard 切替下限 切替上限 遅延下限 遅延上限 FILE　BGPsecの接続別に必要な併記・保留期間を計算します。",
  "  各接続の移行前後と、片側だけが切り替わった場合の許容条件から計算します。",
  "  frozen は対象到達まで切替を保留するIDです。事前に併記を有効化した接続は保留中も併記します。"]

private def ensure (b : Bool) (reason : String) : IO Unit :=
  unless b do throw (IO.userError s!"Failed waves test: {reason}")

private def checked {α : Type} (a : Except String α) : IO α :=
  match a with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

def checkComparison : IO Unit := do
  let page ← IO.FS.readFile "docs/algorithms-lab.html"
  ensure (page.contains ("id=\"catalog\">" ++ catalog ++ "</script>")) "stale algorithm catalogue"
  for a in Sig.all do
    ensure ((← checked (parseSuite (toJson a))) == a) "name round trip"
  for j in [toJson (66 : Nat), .str "44", .str "ml-dsa-44", .str "SLH-DSA-128s",
      .str "SLH-DSA-SHA2-128S",.str "Falcon-512",.str "FN-DSA-512 ",.bool true,.null] do
    if let .ok _ := parseSuite j then throw (IO.userError "accepted invalid suite")
  let text ← IO.FS.readFile "examples/algorithms.json"
  let results ← checked (process text)
  ensure (results.map (fun r => r.plan.map (·.width)) ==
    [some 3, some 1, some 3, some 3, some 3]) "profile widths"
  let rows ← checked (compareInput text)
  ensure (rows.all (fun r => r.trials.map (·.suite) == Sig.all)) "missing profiles"
  let some first := rows.head? | throw (IO.userError "missing comparison")
  ensure (first.atomic.basic == some 14 && first.atomic.oneName == some 14 &&
    first.atomic.oneFamily == some 15 && first.atomic.coordinatedFamily == some 2 &&
    first.interleaved.basic == some 15 && first.interleaved.oneFamily.isNone &&
    first.interleaved.coordinatedFamily.isNone) "quota"
  let bad := text.replace "ML-DSA-44" "bogus"
  if let .ok _ := compareInput bad then throw (IO.userError "accepted invalid fromSuite")
  let badTarget := text.replace "ML-DSA-87" "bogus"
  if let .ok _ := compareInput badTarget then throw (IO.userError "accepted invalid suite")
  let mixed ← checked (compareInput (← IO.FS.readFile "examples/waves.json"))
  ensure (mixed.map (·.trials.length) == [17,17,17,17,17,0,17]) "non-BGP scenario"

def selfTest : IO Unit := do
  checkComparison
  let timing ← checked (parseTiming ["10","13","1","4"])
  ensure (timing.start == 6 && timing.stop == 12 && timing.width == 6) "guard"
  for invalid in [["1","0","1","2"],["0","0","2","1"],["-1","2","1","2"],[]] do
    if let .ok _ := parseTiming invalid then throw (IO.userError "invalid bounds")
  let page ← IO.FS.readFile "docs/waves-lab.html"
  let table ← checked labTable
  ensure (page.contains ("id=\"data\">" ++ table ++ "</script>")) "stale lab table"
  let text ← IO.FS.readFile "examples/waves.json"
  let cases ← checked (readScenarios text)
  let results ← checked (process text)
  ensure (results.map (fun r => r.plan.map (·.width)) ==
    [some 3,some 3,some 2,some 1,some 3,some 1,none]) "width"
  let plans := results.filterMap (·.plan)
  ensure (plans.map (·.possible) == [false,true,true,true,false,true]) "atomic"
  ensure (plans.map (·.interleaved) == [false,false,false,true,false,true]) "partial"
  ensure (plans.map (·.required.length) == [3,3,2,1,3,3]) "early"
  let some bad := results.getLast? | throw (IO.userError "missing endpoint failure")
  ensure (bad.failedAfter == [(64496,64497)] && bad.failedBefore.isEmpty) "endpoint"
  let some a := cases.head? | throw (IO.userError "missing first case")
  let some f := a.feeds.head? | throw (IO.userError "missing link")
  for invalid in [{a with nodes := []},{a with nodes := a.nodes ++ a.nodes},
      {a with frozen := [1]},{a with targets := [1]},{a with targets := [64496,64496]},
      {a with feeds := [{f with hops := 0}]},
      {a with feeds := [{f with source := f.receiver}]},{a with feeds := [{f with receiver := 0}]},
      {a with nodes := 0 :: a.nodes, feeds := [{f with source := 0}]},
      {a with nodes := 4294967296 :: a.nodes, feeds := [{f with receiver := 4294967296}]}] do
    if let .ok _ := analyze invalid then throw (IO.userError "accepted invalid input")
  for raw in ["","[]","{}","[{}]"] do
    if let .ok _ := process raw then throw (IO.userError "accepted malformed input")
  let nodes := [0,7,30,21]
  let rs := [0]
  let inputs : List (Test Nat) :=
    [⟨0,7,true,false,true,true⟩,⟨7,30,true,false,true,true⟩,⟨30,0,true,false,true,true⟩]
  let p := propose nodes rs (needs inputs)
  ensure (verify nodes rs inputs p && p.width == 3) "cycle"
  for invalid in [{p with width := 2},{p with width := 4},{p with boundary := 0},
      {p with boundary := 2},{p with tree := [(0,30)]},
      {p with witness := {p.witness with outward := []}},
      {p with witness := {p.witness with inward := []}},
      {p with table := {p.table with index := fun _ => 0}},
      {p with table := {p.table with owner := fun _ _ => 7}}] do
    ensure (!(verify nodes rs inputs invalid)) "bad certificate accepted"
  let e : List (Test Nat) := [⟨30,0,true,false,true,true⟩]
  let q := propose nodes [] (needs e)
  ensure (verify nodes [] e q && q.boundary == 0 && q.width == 1 &&
    strict (needs e) q.table.time && fits nodes nodes q 0 1) "isolated IDs and no targets"
  ensure (!(verify nodes [] e {q with table := {q.table with time := fun _ => 0}})) "bad order"
  IO.println "Waves CLI checks passed. Verified budgets, examples, bad inputs and altered certificates."

end WavesCLI

open WavesCLI in
def main (args : List String) : IO UInt32 := do
  if args == ["--test"] then
    selfTest
    return 0
  if args == ["--help"] then
    IO.println help
    return 0
  if args == ["--catalog"] then
    IO.println catalog
    return 0
  if let [opt,file] := args then
    if opt == "--compare" || opt == "--compare-json" then
      match compareInput (← IO.FS.readFile file) with
      | .error msg => IO.eprintln msg; return 1
      | .ok rows =>
        if opt == "--compare-json" then IO.println (toJson rows).compress
        else IO.println (String.intercalate "\n\n" (rows.map renderComparison))
        return 0
  if args == ["--lab"] then
    match labTable with
    | .ok table => IO.println table; return 0
    | .error msg => IO.eprintln msg; return 1
  if let ["--guard",lo,hi,a,b,file] := args then
    match parseTiming [lo,hi,a,b] with
    | .error msg => IO.eprintln msg; return 1
    | .ok timing =>
      match process (← IO.FS.readFile file) with
      | .error msg => IO.eprintln msg; return 1
      | .ok rows => IO.println (guardReport timing rows); return 0
  let some (file,machine) := (match args with
    | ["--json",file] => some (file,true)
    | [file] => some (file,false)
    | _ => none) | IO.eprintln help; return 1
  match process (← IO.FS.readFile file) with
  | .error msg => IO.eprintln msg; return 1
  | .ok rows =>
    if machine then IO.println (toJson rows).compress
    else IO.println (String.intercalate "\n\n" (rows.map summary))
    return 0
