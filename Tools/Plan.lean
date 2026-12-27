import NetworkPQC.Threshold.Counting
import NetworkPQC.Threshold.Reserves
import NetworkPQC.Threshold.Window
import NetworkPQC.BGP.Profiles
import NetworkPQC.PQC.Signature

/-! Read-only planning calculator. Usage: lake env lean --run Tools/Plan.lean help -/

open NetworkPQC NetworkPQC.BGP NetworkPQC.Threshold NetworkPQC.Threshold.Topology
namespace Plan

def help := String.intercalate "\n" [
  "lake env lean --run Tools/Plan.lean <モード> ...",
  "  quorum N Q F M   全N票中Q票が必要、PQC必須M台のうち最大F台が不正",
  "  routes N P...    N台から選ぶ。各候補の必要IDを 1,2 3,4 のように指定",
  "  network N G...   各宛先に1経路ずつ必要。候補を | で区切り、宛先ごとに引用符で囲む",
  "  reserve N T G... 任意のT台が止まっても全宛先を守る最小配置。宛先の指定はnetworkと同じ",
  "  window N T ALG H B D K R E G...   予備と仮定した確率予算が両立する台数。ALGは署名方式名",
  "    H観測数、B許容総量、D残余、K固定鍵数、R追加1台の鍵数、Eは1位置の上界。B、D、Eは同じ単位",
  "  losses N T P...  任意のT台が抜けても少なくとも1候補が残るか判定",
  "  separate N K H T 対象ASの重複がないK経路に各H台が必要。T台離脱を許す計画",
  "  uniform N M H    N台中M台を一様に選ぶとき指定のH台をすべて含む確率",
  "  bgp SLH-DSA-SHA2-128s pq 4 24 8 0   署名方式名、pq/dual、IPv4/6、長さ、区間数、追加バイト",
  "  ML-DSAの略記は44/65/87。方式名一覧は Tools/Waves.lean --catalog で確認できます。",
  "  queue B C D W    1期間の処理量B、終了時上限C、前期残D、1件の作業量W",
  "経路は全区間の検証と長さ検査に通る候補に限定。固定済みのIDは除外し、空集合は - で指定。"]

def num (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"非負の整数が必要です（入力 {s}）"

def quorum (n q f m : Nat) : Except String String := do
  unless 0 < q ∧ q ≤ n ∧ m ≤ n do throw "1 ≤ Q ≤ N、M ≤ N が必要です。"
  let need := minPQ n q f
  let joint := 2 * (n-q) + 1 + f
  let margin := if need > n then "全台を更新しても、この条件は達成できません。"
    else if m < need then s!"両条件の保証にはあと{need-m}台必要です。"
    else s!"両条件を保って同時にPQC必須から外せる上限は{m-need}台です。"
  return String.intercalate "\n" [
    s!"全{n}台中{q}票、PQC必須は{m}台、うち最大{f}台が不正。各IDは1票です。",
    s!"各承認に誠実なPQC票を含める最低台数　{n-q+f+1}",
    s!"矛盾する2件の承認を防ぐ最低台数　{joint}",
    s!"誠実なPQC票だけで定足数に達する最低台数　{q+f}",
    s!"矛盾防止と定足数確保の両条件　{need}台", margin,
    s!"方針の切替前後で矛盾を防ぐための共通PQC必須台数　{joint}",
    s!"同数の任意の配置間で上記の重なりを保証する各期の最低台数　{(n+joint+1)/2}",
    "台数が母集団を超える項目は達成不能です。BGPsecにはこの投票規則を使いません。"]

def parsePath (s : String) : Except String (List Nat) :=
  if s = "-" then .ok [] else (s.splitOn ",").mapM num

def routes (n : Nat) (tokens : List String) (bound : Option Nat) : Except String String := do
  let ps ← tokens.mapM parsePath
  let ps := ps.map List.eraseDups
  let required := ps.flatten.eraseDups.length
  if required > n then throw "候補に含まれる異なるID数がNを超えています。"
  if let some t := bound then
    if t > n then throw "T ≤ N が必要です。"
    return if !tolerates t ps then s!"{t}台以内の同時離脱で全候補を失う配置があります。"
      else s!"任意の{t}台まで同時に離脱しても候補が残ります。"
  let k := fastSearch n ps
  if k = 0 then return "利用できる候補がありません。全台更新しても経路は確保できません。"
  let best := ps.foldl (fun cost p => min cost p.length) n
  return String.intercalate "\n" [
    s!"候補{ps.length}件、対象{n}台。少なくとも1経路を確保する条件です。",
    s!"配置を選べる場合の最低台数　{best}",
    s!"配置によらず保証する最低台数　{n+1-k}",
    s!"任意の同時離脱を許せる上限　{k-1}",
    s!"全候補を維持するために必要な指定ID数　{required}"]

def parseDemand (s : String) : Except String (List (List Nat)) := do
  if s = "none" then return []
  return (← (s.splitOn "|").mapM parsePath).map List.eraseDups

def network (n : Nat) (tokens : List String) : Except String String := do
  if tokens.isEmpty then throw "1件以上の宛先が必要です。"
  let ds ← tokens.mapM parseDemand
  if ds.flatten.flatten.eraseDups.length > n then throw "異なるID数がNを超えています。"
  let k := fastMinimumCut n ds
  if k = 0 then return "候補のない宛先があり、全台更新しても全宛先を保護できません。"
  let cost := least n (plans (ds.map family))
  return String.intercalate "\n" [
    s!"宛先{ds.length}件、対象{n}台。全宛先で1経路以上を確保する条件です。",
    s!"配置を選べる場合の最低台数　{cost}",
    s!"配置によらず保証する最低台数　{n+1-k}",
    s!"任意の同時離脱を許せる上限　{k-1}"]

def reserve (n t : Nat) (tokens : List String) : Except String (String × Option Nat) := do
  if tokens.isEmpty then throw "1件以上の宛先が必要です。"
  if t > n then throw "T ≤ N が必要です。"
  let ds ← tokens.mapM parseDemand
  if ds.flatten.flatten.eraseDups.length > n then throw "異なるID数がNを超えています。"
  let fail := s!"全台を更新しても任意の{t}台の同時離脱には耐えられません。"
  if ds.any (fun ps => !tolerates t ps) then return (fail, none)
  let some D := recommend (joint t (ds.map family)) | return (fail, none)
  let ids := String.intercalate "," ((D.sort (· ≤ ·)).map toString)
  let showIds := if ids.isEmpty then "なし" else ids
  let result := String.intercalate "\n" [
    s!"宛先{ds.length}件、対象{n}台。任意の{t}台の同時離脱後に全宛先で1経路以上を確保します。",
    s!"更新先を選べる場合の最低台数　{D.card}",
    s!"最小配置の一例（対象ID）　{showIds}"]
  return (result, some D.card)

def separate (n k h t : Nat) : Except String String := do
  unless h > 0 ∧ k*h ≤ n ∧ t ≤ n do throw "H > 0、K × H ≤ N、T ≤ N が必要です。"
  if t ≥ k then return s!"{k}経路では全台更新しても任意の{t}台の離脱に耐えられません。"
  return String.intercalate "\n" [
    s!"対象{n}台、重複なしの{k}経路に各{h}台が必要です。",
    s!"任意の{t}台の離脱に耐える最少の経路数　{t+1}",
    s!"更新先を選べる場合の最低台数　{(t+1)*h}",
    s!"配置を問わず離脱前に必要な最低台数　{n+1-k+t}"]

def uniform (n m h : Nat) : Except String String := do
  unless h ≤ n ∧ m ≤ n do throw "H ≤ N、M ≤ N が必要です。"
  let a := m.choose h
  let b := n.choose h
  let g := a.gcd b
  return s!"一様・非復元の抽出で指定した{h}台をすべて含む確率　{a/g}/{b/g}"

def suite : String → Except String PQC.Sig
  | "44" => .ok .ml44
  | "65" => .ok .ml65
  | "87" => .ok .ml87
  | a => match PQC.Sig.parse a with
    | some s => .ok s
    | none => .error "署名方式名が不明です。Tools/Waves.lean --catalog で確認できます。"

def label (s : PQC.Sig) := s.name ++ (if s.draft then "（草案の固定長）" else "")

def window (n t : Nat) (a : String) (obs : Nat) (b : Budget) (tokens : List String) :
    Except String String := do
  let s ← suite a
  let L := capacity true 44 [s.bytes]
  let (report, cost) ← reserve n t tokens
  let some low := cost | return report
  let summary := match b.maximum n obs L with
    | none => "導入数が0でも確率予算を超えます。"
    | some hi =>
      if hi < low then s!"予算上限は{hi}台。経路の条件を同時に満たす配置はありません。"
      else s!"両条件を満たす配置が存在する範囲　{low}〜{hi}台"
  return String.intercalate "\n" [report,
    s!"{label s}の署名長を仮定。{obs}観測、検証位置の上限{L}。確率上界は指定単位で{b.base obs L}＋{b.slope obs L}×台数。",
    summary, "方式から得るのは長さのみです。確率の上界は外部入力で、超過だけで実際の危険は判定できません。"]

def bgp (a mode ip : String) (bits hops extra : Nat) : Except String String := do
  let s ← suite a
  let w := s.bytes
  let some afi := (match ip with
    | "4" => some AFI.ipv4 | "6" => some AFI.ipv6 | _ => none)
    | throw "IPの種類は4か6で指定してください。"
  unless mode = "pq" ∨ mode = "dual" do throw "署名の構成はpqまたはdualです。"
  unless bits ≤ afi.width ∧ hops > 0 do throw "プレフィックス長か区間数が範囲外です。"
  let base := overhead ⟨afi, List.replicate bits false⟩ extra
  let widths := Profiles.widths (mode == "dual") w
  let size := forecast base widths hops
  let row (ext : Bool) :=
    let ok := if size ≤ limit ext then "収容可" else "上限超過"
    s!"上限{limit ext}バイト　{ok}（最大{capacity ext base widths}区間）"
  return String.intercalate "\n" [
    s!"{label s}、IPv{ip} /{bits}、{hops}区間で{size}バイト。dualの従来署名は72バイトで試算。",
    row false, row true, "単一のUPDATEの試算です。各リンクで受信上限と署名方式を確認してください。"]

def run (args : List String) : Except String String := do
  match args with
  | [] | ["help"] | ["--help"] => return help
  | ["quorum", n, q, f, m] => quorum (← num n) (← num q) (← num f) (← num m)
  | "routes" :: n :: ps => routes (← num n) ps none
  | "network" :: n :: ds => network (← num n) ds
  | "reserve" :: n :: t :: ds => return (← reserve (← num n) (← num t) ds).1
  | "window" :: n :: t :: ml :: h :: b :: d :: k :: r :: e :: ds =>
    window (← num n) (← num t) ml (← num h)
      ⟨← num b, ← num d, ← num k, ← num r, ← num e⟩ ds
  | "losses" :: n :: t :: ps => routes (← num n) ps (some (← num t))
  | ["separate", n, k, h, t] => separate (← num n) (← num k) (← num h) (← num t)
  | ["uniform", n, m, h] => uniform (← num n) (← num m) (← num h)
  | ["bgp", a, mode, ip, bits, hops, extra] => bgp a mode ip (← num bits) (← num hops) (← num extra)
  | ["queue", b, c, d, w] =>
    let budget := (← num b) + (← num c)
    let past ← num d
    let work ← num w
    if work = 0 then throw "作業量は正の整数で指定してください。"
    if past > budget then return "追加が0件でも終了時の上限を超えます。"
    return s!"当期に受け付けられる同一作業量の上限　{(budget-past)/work}件"
  | _ => throw help

/-- Executable smoke tests for argument parsing, edge cases and display. -/
def selfTest : IO Unit := do
  let cases : List (List String × String) := [
    (["quorum", "100", "67", "5", "80"], "上限は8台"),
    (["quorum", "100", "67", "5", "71"], "あと1台"),
    (["quorum", "10", "5", "0", "10"], "達成できません"),
    (["routes", "4", "1,2", "3,4"], "配置によらず保証する最低台数　3"),
    (["routes", "1000000", "1,2", "1,3"], "配置によらず保証する最低台数　1000000"),
    (["routes", "4", "1,1,1", "1,1,1"], "配置を選べる場合の最低台数　1"),
    (["routes", "4", "-"], "配置によらず保証する最低台数　0"),
    (["routes", "4"], "利用できる候補がありません"),
    (["losses", "4", "1", "1,2", "3,4"], "候補が残ります"),
    (["losses", "4", "1", "1,2", "1,3"], "全候補を失う"),
    (["network","4","1,2|3,4","1,3|2,4"], "配置を選べる場合の最低台数　3"),
    (["network","100","-|1,2","3,4|2,4"], "任意の同時離脱を許せる上限　0"),
    (["network","4","1,2","none"], "候補のない宛先"),
    (["reserve","3","1","1,2|1,3|2,3"], "対象ID）　1,2,3"),
    (["reserve","3","1","1,2|1,3"], "耐えられません"),
    (["reserve","5","1","1|2|3","2|3|4"], "対象ID）　2,3"),
    (["reserve","5","2","1|2|3","2|3|4"], "対象ID）　1,2,3,4"),
    (["reserve","4","0","1,2|3,4","1,3|2,4"], "対象ID）　1,2,3"),
    (["reserve","4","1","1,2|3,4","1,3|2,4"], "最低台数　4"),
    (["reserve","0","0","-"], "対象ID）　なし"),
    (["reserve","4","4","-|2,3","-"], "最低台数　0"),
    (["reserve","1000000","1","8,8|12|12"], "対象ID）　8,12"),
    (["reserve","4","0","-","none"], "耐えられません"),
    (["window","5","1","44","2","620","100","2","2","1","1|2|3","2|3|4"], "2〜4台"),
    (["window","5","1","44","2","411","100","2","2","1","1|2|3","2|3|4"], "予算上限は1台"),
    (["window","5","1","44","2","203","100","2","2","1","1|2|3","2|3|4"], "0でも確率予算"),
    (["window","5","1","87","2","100","100","2","2","0","1|2|3","2|3|4"], "2〜5台"),
    (["window","5","1","65","2","100","100","2","2","0","1"], "耐えられません"),
    (["separate","1000000","50000","3","5"], "選べる場合の最低台数　18"),
    (["separate","4","2","2","2"], "耐えられません"),
    (["uniform", "10", "7", "3"], "7/24"),
    (["uniform", "10", "1", "3"], "0/1"),
    (["uniform", "0", "0", "0"], "1/1"),
    (["bgp", "SLH-DSA-SHA2-128s", "pq", "4", "24", "8", "2000"], "65124バイト"),
    (["bgp", "SLH-DSA-SHAKE-128s", "dual", "4", "24", "8", "2000"], "65879バイト"),
    (["bgp", "FN-DSA-512", "pq", "4", "24", "94", "0"], "最大94区間"),
    (["bgp", "ML-DSA-65", "pq", "4", "24", "2", "0"], "6726バイト"),
    (["window","5","1","SLH-DSA-SHAKE-192s","2","620","100","2","2","1","1|2|3","2|3|4"], "検証位置の上限4"),
    (["bgp", "44", "dual", "4", "24", "26", "0"], "66147バイト"),
    (["bgp", "87", "pq", "6", "128", "1", "0"], "最大0区間"),
    (["queue", "2000000", "500000", "0", "796068"], "3件"),
    (["queue", "5", "2", "8", "1"], "追加が0件でも")]
  for (args, expected) in cases do
    let .ok out := run args | throw (IO.userError s!"Rejected test {args}")
    unless out.contains expected do throw (IO.userError s!"Wrong output for {args} — {out}")
  let invalid := [["quorum","4","0","1","4"], ["quorum","4","5","0","4"],
    ["quorum","4","2","1","5"], ["routes","2","1,2,3"], ["routes","2","1,"],
    ["separate","4","3","2","0"], ["separate","4","2","0","1"],
    ["window","5","1","71","2","620","100","2","2","1","1|2|3"],
    ["reserve","4","5","1|2"], ["reserve","4","1"], ["reserve","2","1","1,2|3"],
    ["network","4"], ["network","4","1,2|"], ["losses","2","3"], ["uniform","10","11","3"], ["queue","1","-1","0","0"],
    ["bgp","SLH-DSA-128s","pq","4","24","1","0"], ["bgp","ML-DSA-512","pq","6","64","1","0"],
    ["queue","1","1","0","0"], ["bgp","44","dual","4","33","2","0"]]
  for args in invalid do
    if let .ok _ := run args then throw (IO.userError s!"Accepted invalid request {args}")
  IO.println s!"Planning calculator passed {cases.length + invalid.length} tests."

end Plan

def main (args : List String) : IO UInt32 := do
  if args == ["--test"] then
    Plan.selfTest
    return 0
  match Plan.run args with
  | .ok result => IO.println result; return 0
  | .error error => IO.eprintln error; return 2
