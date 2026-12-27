import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NetworkPQC.Threshold.Coverage
import NetworkPQC.Threshold.Completions
import NetworkPQC.Threshold.Verification
import NetworkPQC.BGP.Retirement
import NetworkPQC.Threshold.Sampling
import NetworkPQC.Threshold.Participation

/-! Offline analysis of a fixed, explicitly enumerated population. -/

open Lean NetworkPQC NetworkPQC.Adoption NetworkPQC.Threshold.Topology
namespace Report

def help := String.intercalate "\n" [
  "lake env lean --run Tools/Adoption.lean report examples/adoption.json",
  "  report FILE      実装・使用・必須の各割合、受信方針と経路の充足状況",
  "  json FILE        導入率と対象受信者、署名停止に対する判定をJSONで出力",
  "  FILEはケース単独または配列のJSONファイル。-は標準入力",
  "  plan FILE        固定する台数を変え、選べる配置と任意の配置を比較（小規模向け）",
  "  sample N I A S E P R C   一様配置で指定の署名者P台と必須受信者R台がそろう割合。両者の重複C台",
  "  votes N I S E Q F        全N票、必要票数Q、不正上限F。Eは検証時にPQC必須の投票ID数",
  "  Nは母集団、Iは実装、Aは使用、Sは署名、Eは必須。台数は異なるID数です。"]

structure Request where
  receiver : Nat
  name : String
  paths : List (List Nat)
  deriving FromJson

structure Scenario where
  name : String
  population : List Nat
  installed : List Nat
  signed : List Nat
  verified : List Nat
  policies : List (Nat × String)
  losses : Nat
  demands : List Request
  eligibleSigners? : Option (List Nat)
  testAdditional? : Option Nat
  goalBasisPoints? : Option Nat
  deriving FromJson

def Scenario.pool (z : Scenario) : Finset Nat :=
  (z.eligibleSigners?.getD z.installed).toFinset

def phase : String → Except String Phase
  | "pqOnly" => .ok .pqOnly
  | "dual" => .ok .dual
  | "legacy" => .ok .legacy
  | other => .error s!"不明な受信方針です（{other}）。"

def readSurvey (z : Scenario) : Except String (Survey Nat) := do
  let modes ← z.policies.mapM fun (a,p) => do return (a, ← phase p)
  let w : Survey Nat := ⟨z.population.toFinset, z.installed.toFinset, z.signed, z.verified, modes⟩
  unless w.population.Nonempty do throw "母集団が空です。"
  unless w.installed ⊆ w.population do throw "母集団に含まれない実装IDがあります。"
  unless w.users ⊆ w.installed do throw "使用記録に未実装のIDがあります。"
  unless w.signers ⊆ z.pool ∧ z.pool ⊆ w.installed do
    throw "署名可能なIDには確認済みの署名者全員を含め、実装済みのIDだけを指定してください。"
  if let some m := z.testAdditional? then
    unless w.signers.card + m ≤ z.pool.card do throw "確認済みを除いた署名可能なID数を超えています。"
  if let some goal := z.goalBasisPoints? then
    unless goal ≤ 10000 do throw "配置割合の目標は0〜10,000で指定してください。"
  unless w.receivers ⊆ w.population do throw "母集団に含まれない受信IDがあります。"
  unless w.someRequired ⊆ w.installed do throw "未実装のIDでPQCが必須です。"
  if z.demands.isEmpty then throw "対象を1件以上指定してください。"
  for d in z.demands do
    unless d.receiver ∈ w.receivers do throw s!"受信ID {d.receiver} の方針がありません。"
    for p in d.paths do
      unless p.toFinset ⊆ w.population do throw "経路に母集団外のIDがあります。"
      if d.receiver ∈ p then throw "受信ID自身を含む経路は使えません。"
  return w

def flag (b : Bool) : String := if b then "成立" else "不成立"

def ids (xs : Finset Nat) : String :=
  if xs = ∅ then "なし" else String.intercalate "," ((xs.sort (· ≤ ·)).map toString)

/-- Exact counts are always printed. Keep a strict partial result distinct
from both endpoints, including when rounding to two decimal places would
turn a missing signer into apparent universal coverage. -/
def rate (part n : Nat) : String :=
  if n = 0 then "分母なし" else
    let a := (10000 * part + n/2) / n
    let percent :=
      if 0 < part ∧ part < n ∧ (a = 0 ∨ a = 10000) then
        let fine := (100000 * part + n/2) / n
        if fine = 0 then "<0.001%" else if fine = 100000 then ">99.999%" else
          let pad := if fine%1000 < 10 then "00" else if fine%1000 < 100 then "0" else ""
          s!"{fine/1000}.{pad}{fine%1000}%"
      else
        let pad := if a%100 < 10 then "0" else ""
        s!"{a/100}.{pad}{a%100}%"
    s!"{part}/{n}（{percent}）"

def parse (input : String) : Except String (List Scenario) := do
  let doc ← Json.parse input
  let cases : List Scenario ← match doc with
    | .obj _ => return [← fromJson? doc]
    | _ => fromJson? doc
  if cases.isEmpty then throw "シナリオがありません。"
  return cases

def rangeText : Verdict → String
  | .guaranteed => "観測済みの署名者だけで成立"
  | .impossible => "署名可能な全員が署名しても不成立"
  | .undetermined => "署名記録の欠落次第で両方あり得ます"

def report (z : Scenario) (plan : Bool) : Except String String := do
  let w ← readSurvey z
  let n := w.population.card
  let x := w.counts
  let requests := z.demands.map fun d => (d.receiver,d.paths.map List.eraseDups)
  let r := Coverage.targets requests
  let ds := requests.map Prod.snd
  let t := z.losses
  let robust := meetsAll w.signers t ds
  let covered := Coverage.served w t requests
  let eligible := Coverage.eligible w
  let b := (Coverage.reachable w.signers t requests ∩ eligible).card
  let lo := x.required + b - eligible.card
  let hi := min x.required b
  let mut lines := [
    s!"【{z.name}】",
    s!"実装　{rate x.installed n}　使用　{rate x.users n}　必須　{rate x.required n}",
    s!"署名生成　{rate x.signers n}　検証成功　{rate w.verifiers.card n}　方針が混在するID　{ids w.mixed}",
    s!"対象受信者のうち全接続で必須　{rate (r ∩ w.required).card r.card}　未達ID　{ids (r \ w.required)}",
    s!"全接続でPQC単独を許す対象受信者　{rate (r ∩ w.acceptsPQAlone).card r.card}　両署名をなお要求する必須ID　{ids ((r ∩ w.required) \ w.acceptsPQAlone)}",
    s!"検証成功の記録がある対象受信者　{rate (r ∩ w.verifiers).card r.card}　未確認ID　{ids (r \ w.verifiers)}",
    s!"署名生成と検証成功を兼ねるID　{(w.signers ∩ w.verifiers).card}　対象受信者のうち両方を行ったID　{ids (r ∩ w.signers ∩ w.verifiers)}",
    "候補はPQC必須を想定し事前に検査したものです。方針や方式を変えた場合は候補も再検査してください。",
    s!"最大{t} IDの署名停止後にも全対象に署名者がそろう候補がある　{flag robust}",
    s!"必須方針と署名者の両条件　{flag (assess w r t ds)}",
    s!"両条件に加えて全対象受信者に検証成功の記録がある　{flag (assess w r t ds && decide (r ⊆ w.verifiers))}",
    s!"両条件を満たす対象受信者　{rate covered.card r.card}　未達ID　{ids (r \ covered)}",
    s!"実装済みの受信{eligible.card} ID内で必須化の場所だけ変えた場合　対象{r.card} ID中{lo}〜{hi} IDが両条件を満たします。",
    s!"署名ログに欠落の可能性がある場合の経路条件　{rangeText (assessRange w.signers z.pool t ds)}"]
  for d in z.demands do
    let available := coveredPaths w.signers d.paths
    lines := lines ++ [s!"受信ID {d.receiver}　{d.name}　署名者がそろう候補　{available.length}/{d.paths.length}件"]
  if plan then
    let k := fastMinimumCut n ds
    let candidates := joint t (ds.map family)
    let feasible := decide (Feasible x r (ds.map family) t)
    let fixedV := decide (WithVerifiers x w.verifiers.card r (ds.map family) t)
    let guaranteed := x.required == n && decide (n - (x.signers - t) < k)
    let limit := if k > n then 0 else n + 1 - k + t
    let minimum := if limit > n then "達成不能" else rate limit n
    let costs := (candidates.filter (fun p => p.card ≤ x.signers)).image (fun p => (p ∪ r).card)
    let minUse := if h : costs.Nonempty then rate (costs.min' h) n else "達成不能"
    let costs3 := candidates.image (fun p => (p ∪ r).card)
    let best3 := if h : costs3.Nonempty then rate (costs3.min' h) n else "達成不能"
    lines := lines ++ [
      "以下は母集団全体で配置を選び直す場合です。現在の署名者や候補IDへの制限は引き継ぎません。",
      "配置を選べる場合は、全対象受信者に検証実績も求めます。",
      s!"実装・使用・署名・必須の4数を固定し、検証者数は自由　{flag feasible}",
      s!"検証者数も含む5数を固定　{flag fixedV}",
      s!"今の署名者数を上限とする計画で署名者と対象受信者を合わせた最小ID数　{minUse}",
      s!"署名者の台数も選べる場合の最低使用数（対象受信者の検証実績を含む）　{best3}",
      s!"受信時の安全性だけを対象指定で保証する最低必須数　{rate r.card n}",
      s!"対象が必須化済みで、実装・使用の台数を固定せず母集団全体で配置を問わず保証する最低署名者数　{minimum}",
      s!"必須化の場所も署名者の場所も問わず両条件を保証　{flag guaranteed}"]
  return String.intercalate "\n" lines

/-- Bound the optional search over sets of extra signers. This size
estimate controls when to skip the search. It is not a runtime guarantee. -/
def smallChoice (I S : Finset Nat) (ds : List (List (List Nat))) : Bool := Id.run do
  let r := (KnownSigners.relevant I S ds).card
  if r > 10 || ds.any (fun ps => ps.length > 18) then return false
  let mut work := S.card + 1
  for ps in ds do
    let longest := ps.foldl (fun n p => max n p.length) 1
    work := work + longest * 2 ^ ps.length
  return decide (work * 2 ^ r ≤ 262144)

/-- The two minima concern signing roles only. Existing signers stay in
place and only installed ASes may be added. The endpoint cases follow
from KnownSigners.zero_iff, none_iff and their targeted counterparts. -/
def additions (I S : Finset Nat) (verdict : Verdict) (t : Nat) (ds : List (List (List Nat))) :
    Option Nat × Option Nat × String :=
  match verdict with
  | .guaranteed => (some 0, some 0, "exact")
  | .impossible => (none, none, "impossible")
  | .undetermined =>
    let arbitrary := KnownSigners.minimumExtra I S t ds
    if smallChoice I S ds then
      (arbitrary, KnownSigners.minimumChosen I S t ds, "exact")
    else (arbitrary, none, "skipped")

/-- The goal counts the fraction of size-m placements that meet every
demand under the outage bound. Endpoints are available even when the
optional placement enumeration would exceed its work budget. -/
def goalResult (z : Scenario) (signers : Finset Nat) (ds : List (List (List Nat)))
    (extra : Option Nat) (choiceStatus : String) : Json :=
  match z.goalBasisPoints? with
  | none => Json.null
  | some a =>
    let (q,state) : Option Nat × String :=
      if a = 0 ∨ extra = some 0 then (some 0,"exact")
      else if extra.isNone then (none,"impossible")
      else if a = 10000 then (extra,"exact")
      else if choiceStatus == "skipped" then (none,"skipped")
      else (KnownSigners.minimumForShare z.pool signers z.losses ds a 10000,"exact")
    Json.mkObj [("basisPoints",toJson a), ("minimum",toJson q), ("status",toJson state)]

/-- Machine-readable results for the same surveys as the text report.
The cut on the full path family answers a placement-independent question.
The cut on available paths asks about the recorded signers at this site.
An empty path is a permanently provisioned alternative, with sentinel n+1.
Computing exact cuts can be exponential in the number of overlapping paths. -/
def summary (z : Scenario) : Except String Json := do
  let w ← readSurvey z
  let n := w.population.card
  let x := w.counts
  let requests := z.demands.map fun d => (d.receiver,d.paths.map List.eraseDups)
  let r := Coverage.targets requests
  let ds := requests.map Prod.snd
  let t := z.losses
  let sort := fun a : Finset Nat => toJson (a.sort (· ≤ ·))
  let cuts := ds.map (fastSearch (V := Nat) n)
  let k := cuts.foldl min (n+1)
  let minimum := if k > n then 0 else n + 1 - k + t
  let eligible := Coverage.eligible w
  let reachable := Coverage.reachable w.signers t requests
  let avail := (reachable ∩ eligible).card
  let pool := z.pool
  let verdict := assessRange w.signers pool t ds
  let range := match verdict with
    | .guaranteed => "observed"
    | .undetermined => "uncertain"
    | .impossible => "impossible"
  let (extra,choice,status) := additions pool w.signers verdict t ds
  let room := pool.card - w.signers.card
  let m := z.testAdditional?.getD (min 1 room)
  let total := KnownSigners.ways room m
  -- Exact decimal strings preserve integers beyond a JSON reader's numeric precision.
  let passing := match extra with
    | none => toJson "0"
    | some bound =>
      if m ≥ bound then toJson (toString total)
      else if m = 0 then toJson "0"
      else if status == "skipped" then Json.null
      else toJson (toString (KnownSigners.countPassing pool w.signers t ds m))
  let tally := Json.mkObj [("extra",toJson m), ("total",toJson (toString total)), ("passing",passing)]
  let details := (requests.zip cuts).map fun ((receiver,ps),cut) =>
    let active := coveredPaths w.signers ps
    Json.mkObj [
      ("receiver",toJson receiver), ("listed",toJson ps.length), ("active",toJson active.length),
      ("cut",toJson cut), ("activeCut",toJson (fastSearch n active)),
      ("survives",toJson (survives w.signers t ps))]
  return Json.mkObj [
    ("population",toJson n), ("installed",toJson x.installed), ("used",toJson x.users),
    ("signers",toJson x.signers), ("verifiers",toJson w.verifiers.card),
    ("required",toJson x.required), ("losses",toJson t),
    ("targets",sort r), ("policyGaps",sort (r \ w.required)), ("mixed",sort w.mixed),
    ("withoutVerification",sort (r \ w.verifiers)),
    ("needsClassical",sort (r \ w.acceptsPQAlone)),
    ("served",sort (reachable ∩ w.required)), ("ready",toJson (assess w r t ds)),
    ("robust",toJson (meetsAll w.signers t ds)), ("logRange",toJson range),
    ("minServed",toJson (x.required + avail - eligible.card)),
    ("maxServed",toJson (min x.required avail)), ("cut",toJson k),
    ("signersForAnyPlacement",if minimum > n then Json.null else toJson minimum),
    ("anyPlacement",toJson (x.required == n && decide (n - (x.signers-t) < k))),
    ("eligibleSigners",toJson pool.card), ("completions",tally),
    ("shareGoal", goalResult z w.signers ds extra status),
    ("additionalAny",toJson extra), ("additionalChosen",toJson choice),
    ("choiceStatus",toJson status), ("demands",Json.arr details.toArray)]

def num (arg : String) : Except String Nat :=
  match arg.toNat? with
  | some n => .ok n
  | none => .error s!"非負整数が必要です（{arg}）。"

def sample (n i a s e p r overlap : Nat) : Except String String := do
  let x : Counts := ⟨i,a,s,e⟩
  unless n > 0 ∧ x.Possible n do throw "N > 0、S ≤ A ≤ I ≤ N、E ≤ I が必要です。"
  unless overlap ≤ min p r ∧ p+r-overlap ≤ n do throw "対象のID数と重複数が矛盾しています。"
  let hit := Sampling.hits n p r (p+r-overlap) x
  let all := Sampling.total n x
  let g := hit.gcd all
  return s!"実装・使用・署名・必須の集合を条件付きで一様に選ぶ場合、指定の役割がそろう配置は{rate hit all}。既約分数は{hit/g}/{all/g}です。"

def votes (n i s e q f : Nat) : Except String String := do
  unless 0 < q ∧ q ≤ n ∧ s ≤ i ∧ e ≤ i ∧ i ≤ n do
    throw "1 ≤ Q ≤ N、S ≤ I ≤ N、E ≤ I が必要です。"
  let safe := 2*(n-q)+1+f
  let live := q+f
  return String.intercalate "\n" [
    s!"固定メンバー{n} ID中、矛盾防止に必要なPQC必須数　{safe}",
    s!"誠実な必須票だけで定足数を満たすために必要な重なり　{live}",
    s!"署名者と必須IDの重なりは{s+e-i}〜{min s e} ID",
    s!"両条件を満たす配置が存在　{flag (decide (safe ≤ e ∧ live ≤ min s e))}",
    s!"どの配置でも両条件を保証　{flag (decide (safe ≤ e ∧ i+live ≤ s+e))}"]

/-- Compact truth table embedded in the offline five-AS demonstration.
Each row fixes a loss budget. Each character uses a five-bit signer mask
in increasing AS order, including the receiver's unrelated signing activity. -/
def labTable : String :=
  let asns := [64496,64497,64498,64499,64500]
  let first := [64496,64497]
  let families := [[first],[first,[64496,64499]],[first,[64500,64499]]]
  let rows := families.map fun ps =>
    let bits := (List.range 3).map fun t =>
      String.ofList ((List.range 32).map fun m =>
        let signers := (asns.filter fun a => m.testBit (a-64496)).toFinset
        if survives signers t ps then '1' else '0')
    (ps,bits)
  (toJson rows).compress

def run (args : List String) : IO (Except String String) := do
  match args with
  | ["json",file] | ["report",file] | ["plan",file] =>
    let input ← try
        if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
      catch err => return .error s!"入力ファイルを読めません。{err}"
    return do
      let cases ← parse input
      if args.head? == some "json" then
        let rows ← cases.mapM summary
        return (Json.arr rows.toArray).compress
      let rows ← cases.mapM fun z => report z (args.head? == some "plan")
      return String.intercalate "\n\n" rows
  | ["sample",n,i,a,s,e,p,r,c] => return do
    sample (← num n) (← num i) (← num a) (← num s) (← num e) (← num p) (← num r) (← num c)
  | ["votes",n,i,s,e,q,f] => return do
    votes (← num n) (← num i) (← num s) (← num e) (← num q) (← num f)
  | ["--lab"] => return .ok labTable
  | [] | ["help"] | ["--help"] => return .ok help
  | _ => return .error help

def ensure (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError s!"Check failed: {label}")

def get {α : Type} (r : Except String α) : IO α := do
  match r with
  | .ok a => return a
  | .error x => throw (IO.userError x)

def selfTest : IO Unit := do
  for (n,d,text) in [(0,1,"0.00%"),(1,1,"100.00%"),(1,50000,"0.002%"),
      (49999,50000,"99.998%"),(1,1000000,"<0.001%"),(999999,1000000,">99.999%")] do
    ensure ((rate n d).contains text) s!"Display boundary {n}/{d}"
  let lab ← IO.FS.readFile "docs/adoption-lab.html"
  ensure (lab.contains ("<script id=\"decisions\" type=\"application/json\">" ++ labTable ++ "</script>"))
    "Offline example table differs from the Lean calculation"
  let [one,two,three] ← get (parse (← IO.FS.readFile "examples/adoption.json"))
    | throw (IO.userError "Expected three scenarios")
  let sampleRuns := [(one,true,true),(two,false,true),(three,true,false)]
  for (z,pathOK,policyOK) in sampleRuns do
    let w ← get (readSurvey z)
    ensure (decide (w.counts = ⟨4,3,2,1⟩)) z.name
    let ds := z.demands.map Request.paths
    ensure (meetsAll w.signers 0 ds == pathOK) z.name
    ensure (decide (64498 ∈ w.required) == policyOK) z.name
    ensure (assess w {64498} 0 ds == (pathOK && policyOK)) z.name
    let fields ← get (summary z)
    ensure ((fields.getObjValAs? Bool "ready").toOption == some (pathOK && policyOK)) z.name
    ensure ((fields.getObjValAs? Nat "signersForAnyPlacement").toOption == some 5) z.name
    ensure ((fields.getObjValAs? Nat "cut").toOption == some 1) z.name
    let output ← get (report z true)
    ensure (output.contains "80.00%" && output.contains "60.00%" &&
      output.contains "20.00%" && output.contains "5/5（100.00%）") z.name
  let [ka,kb] ← get (parse (← IO.FS.readFile "examples/known-signers.json"))
    | throw (IO.userError "Expected two known-signer cases")
  for (z,n,expected) in [(ka,3,"5"),(kb,4,"3")] do
    let fields ← get (summary z)
    ensure ((fields.getObjValAs? Nat "additionalAny").toOption == some n) z.name
    ensure ((fields.getObjValAs? Nat "additionalChosen").toOption == some 1) z.name
    let tally ← get (fields.getObjVal? "completions")
    ensure ((tally.getObjValAs? String "passing").toOption == some expected) z.name
    ensure ((tally.getObjValAs? String "total").toOption == some "6") z.name
  for (z,goal,expected) in [(ka,0,0),(ka,7500,2),(kb,7500,3),(ka,8333,2),
      (ka,8334,3),(kb,7501,4),(ka,10000,3),(kb,10000,4)] do
    let info ← get (summary {z with goalBasisPoints? := some goal})
    let result ← get (info.getObjVal? "shareGoal")
    ensure ((result.getObjValAs? Nat "minimum").toOption == some expected) s!"{z.name} at {goal}"
  let multiple := {one with demands := [
    ⟨64498,"A",[[64496,64497]]⟩,⟨64498,"B",[[64496]]⟩,⟨64497,"C",[[64496]]⟩]}
  let mult ← get (report multiple false)
  ensure (mult.contains "両条件を満たす対象受信者　1/2") "receiver deduplication"
  let loss ← get (report {multiple with demands := ⟨64498,"D",[]⟩ :: multiple.demands} false)
  ensure (loss.contains "両条件を満たす対象受信者　0/2") "all prefixes required"
  let dual ← get (report {one with policies := [(64498,"dual")]} false)
  ensure (dual.contains "全接続で必須　1/1" && dual.contains "単独を許す対象受信者　0/1" &&
    dual.contains "両署名をなお要求する必須ID　64498") "dual still needs classical"
  let nv ← get (report {one with verified := [], signed := [64496,64497,64498]} true)
  ensure (nv.contains "検証成功の記録がある対象受信者　0/1" && nv.contains "検証者数は自由　成立" &&
    nv.contains "5数を固定　不成立") "zero verifiers vs unconstrained verifier count"
  let both : Scenario := ⟨"overlap",[1,2,3,4],[1,2,3,4],[1,2],[3,4],[(2,"pqOnly"),(3,"pqOnly")],
    0,[⟨2,"A",[[1]]⟩,⟨3,"B",[[2]]⟩],none,none,none⟩
  let noCommon ← get (report both true)
  let common ← get (report {both with verified := [2,3,4]} true)
  ensure (noCommon.contains "検証者数は自由　成立" && noCommon.contains "5数を固定　不成立" &&
    common.contains "5数を固定　成立") "forced signer and verifier overlap"
  let invalid := [
    {one with eligibleSigners? := some [64497]}, {one with eligibleSigners? := some one.population},
    {one with goalBasisPoints? := some 10001}, {one with testAdditional? := some 3}, {one with population := []}, {one with installed := []}, {one with signed := [64500]},
    {one with policies := [(64498,"unknown")]}, {one with policies := []},
    {one with installed := [64496,64497], verified := []},
    {one with policies := [(64498,"pqOnly"), (99999,"legacy")]},
    {one with demands := []}, {one with demands := [⟨64498,"unknown",[[99999]]⟩]},
    {one with demands := [⟨64498,"loop",[[64498]]⟩]}]
  for z in invalid do
    if let .ok _ := readSurvey z then throw (IO.userError "Invalid input accepted")
  for raw in ["[]","{}","not json","[{}]"] do
    if let .ok _ := parse raw then throw (IO.userError "Invalid JSON schema accepted")
  let good := (← get (report {one with losses := 1} true))
  ensure (good.contains "署名可能な全員が署名しても不成立" && good.contains "達成不能") "losses"
  let fixed := (← get (report {one with losses := 12, demands := [⟨64498,"fixed",[[]]⟩]} true))
  ensure (fixed.contains "最低署名者数　0/5") "fixed path"
  let empty := (← get (report {one with demands := [⟨64498,"none",[]⟩]} true))
  ensure (empty.contains "署名可能な全員が署名しても不成立") "empty family"
  let args := [
    (["sample","5","4","3","2","1","2","1","0"],"1/60"),
    (["sample","5","4","3","2","1","2","1","1"],"1/40"),
    (["sample","5","5","5","0","5","2","1","0"],"0/1"),
    (["sample","5","5","5","5","5","2","1","0"],"1/1"),
    (["votes","100","90","80","80","67","5"],"重なりは70〜80"),
    (["votes","100","90","80","80","67","5"],"保証　不成立"),
    (["votes","100","90","82","80","67","5"],"保証　成立"),
    (["votes","100","90","71","80","67","5"],"存在　不成立")]
  for (xs,expected) in args do
    ensure ((← get (← run xs)).contains expected) expected
  for xs in [["votes","0","0","0","0","0","0"],["sample","5","4","3","4","1","1","1","0"],
      ["sample","5","4","3","2","1","4","3","0"],["sample","5","4","3","2","1","1","1","2"],
      ["sample","5","4","3","2","1","1","1","x"],["unknown"]] do
    if let .ok _ ← run xs then throw (IO.userError "Invalid arguments accepted")
  -- Compare direct finite sums to the formula over all possible size
  -- combinations for five identities. Include overlapping role sets.
  let u := Finset.range 5
  let mut cases := 0
  for i in [:6] do
    for a in [:i+1] do
      for s in [:a+1] do
        for e in [:i+1] do
          let x : Counts := ⟨i,a,s,e⟩
          ensure (Sampling.tally u ∅ ∅ x == Sampling.total 5 x) "total"
          ensure (Sampling.tally u {0,1} {2} x == Sampling.hits 5 2 1 3 x) "coverage"
          ensure (Sampling.tally u {0,1} {1} x == Sampling.hits 5 2 1 2 x) "overlap"
          cases := cases + 1
  IO.println s!"Adoption CLI checks passed. Enumerated {cases} count profiles for 5 IDs."

end Report

def main (args : List String) : IO UInt32 := do
  if args == ["--test"] then
    Report.selfTest
    return 0
  match ← Report.run args with
  | .ok result => IO.println result; return 0
  | .error msg => IO.eprintln msg; return 1
