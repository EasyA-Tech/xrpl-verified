import PayPath
import PayCache

/-! The same checked transaction and child sequence with the two account
    keys and base reads materialized once at the invariant boundary. -/
namespace XRPL.PaySignedFast
open SHAMap
open TreeUpdate (sameKey sameKey_iff)
open PayInput (Case)
open LedgerPayment (Config auth)
open PayPath (System State Child Input)
open SHAHalf (hash)

structure Reads where
  a : Option Accounting.Entry
  b : Option Accounting.Entry

def read (z : Case) : Reads := ⟨z.base z.src,z.base z.dst⟩

def atKey (z : Case) (r : Reads) (k : Key) : Option Accounting.Entry :=
  if sameKey k z.src then r.a else if sameKey k z.dst then r.b else z.base k

def cache (z : Case) : Case := {z with base := atKey z (read z)}

theorem atKey_eq (z : Case) : atKey z (read z) = z.base := by
  funext k
  simp only [atKey,read,sameKey_iff]
  split
  · rename_i h; rw [(sameKey_iff ..).mp h]
  split
  · rename_i h; rw [(sameKey_iff ..).mp h]
  rfl

theorem cache_eq (z : Case) : cache z = z := by rw [cache,atKey_eq]

def route (cfg : Config) (par : Finality.Header) (t : Tree)
    (p : PaymentPacket.Packet) (x y : RootCodec.Row) :=
  let e := PayCache.crypto (PayCache.pair p.src p.dst) (auth cfg)
  PayExecute.route (cache (PaySchedule.input cfg.rules e par t p x y))

theorem route_eq (cfg : Config) (par : Finality.Header) (t : Tree)
    (p : PaymentPacket.Packet) (x y : RootCodec.Row) :
    route cfg par t p x y = PayExecute.route (PaySchedule.input cfg.rules (auth cfg) par t p x y) := by
  simp only [route,cache_eq,PayCache.same _ _ (LedgerPayment.account_index cfg)]

def post (cfg : Config) (par : Finality.Header) (clock : Seal.Timing) (t : Tree)
    (old hist : Option SkipEntry.Row) (p : PaymentPacket.Packet) (x y : RootCodec.Row) := do
  let a ← route cfg par t p x y
  SkipClose.build par clock t [PayExecute.choose p a] (fun _ => a.code.toNat) old hist

def check (network : Nat) (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (old,hist) ← HistoryPayment.load hash t par.seq.val
  let (_,p,x,y) ← Validation.select (ValidatedClose.profile network) cfg par t bs
  post cfg par clock t old hist p x y

theorem check_eq (network : Nat) (cfg : Config) (par : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) :
    check network cfg par clock t bs = PaySigned.check network cfg par clock t bs := by
  simp only [check,PaySigned.check,post,route_eq]

def next (sys : System) (s : State) (i : Input) : Option Child := do
  let p ← LocalPayment.checked i.bytes
  let fees ← Validation.fees (PayPath.cfg sys s i) s.tree
  let (ms,b) ← check sys.network (PayPath.cfg sys s i) s.header i.timing s.tree i.bytes
  some ⟨p,fees,ms,b⟩

def run (sys : System) (s : State) : List Input → Option (List Child × State)
  | [] => some ([],s)
  | i::is => do
    let d ← next sys s i
    let (ds,v) ← run sys (PayPath.after d) is
    some (d::ds,v)

theorem next_eq (sys : System) (s : State) (i : Input) :
    next sys s i = PayPath.next sys s i := by simp only [next,PayPath.next,check_eq]

theorem run_eq (sys : System) (s : State) (is : List Input) :
    run sys s is = PayPath.run sys s is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [run,PayPath.run,next_eq,ih]

theorem run_iff {sys : System} {s v : State} {is : List Input} {ds : List Child}
    (sep : PayPath.Separate) (canon : Mutation.canonical s.tree) :
    run sys s is = some (ds,v) ↔ PayPath.Trace sys s is ds v := by
  rw [run_eq,PayPath.run_iff sep canon]

end XRPL.PaySignedFast
