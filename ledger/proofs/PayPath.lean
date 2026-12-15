import PaySigned

/-! Execute a finite history with one direct payment per child. Carry
    the actual tree, previous header and inherited fee schedule forward. -/
namespace XRPL.PayPath
open SHAMap
open SignedClose (Primitives config)
open LedgerPayment (Config auth)
open SHAHalf (hash accountKey)
open PaymentPacket (Packet)
open HistoryPayment (Loaded Apart)
open ValidatedClose (Eligible)

structure System where
  network : Nat
  crypto : Primitives

structure State where
  header : Finality.Header
  tree : Tree
  prior : FeeSettings.Schedule

structure Input where
  rules : Activation.Rules
  timing : Seal.Timing
  bytes : List Nat

structure Child where
  packet : Packet
  schedule : FeeSettings.Schedule
  marks : List Record.Mark
  block : Seal.Block

def after (d : Child) : State := ⟨d.block.header,d.block.state.tree,d.schedule⟩
def cfg (sys : System) (s : State) (i : Input) := config sys.crypto s.prior i.rules

def next (sys : System) (s : State) (i : Input) : Option Child := do
  let p ← LocalPayment.checked i.bytes
  let fees ← Validation.fees (cfg sys s i) s.tree
  let (ms,b) ← PaySigned.check sys.network (cfg sys s i) s.header i.timing s.tree i.bytes
  some ⟨p,fees,ms,b⟩

def run (sys : System) (s : State) : List Input → Option (List Child × State)
  | [] => some ([],s)
  | i::is => do
    let d ← next sys s i
    let (ds,v) ← run sys (after d) is
    some (d::ds,v)

def Separate := ∀ n, n < 2^32 → Apart hash accountKey n

def Admission (sys : System) (s : State) (i : Input) (d : Child) : Prop :=
  let c := cfg sys s i
  ∃ old hist f x y, Loaded hash s.tree s.header.seq.val old hist ∧
    LedgerPayment.Ready c s.header s.tree i.bytes f d.packet x y ∧
    FeeSettings.policyFees d.schedule = some f ∧
    PayBlock.Result c.rules (auth c) f s.header i.timing s.tree i.bytes d.packet x y
      (SkipClose.plan hash s.header old hist) d.marks d.block

structure Step (sys : System) (s : State) (i : Input) (d : Child) : Prop where
  read : Admission sys s i d
  fees : Validation.fees (cfg sys s i) s.tree = some d.schedule
  eligible : Eligible sys.network (cfg sys s i) d.packet
  certified : PayBlock.Certified (cfg sys s i) s.header i.timing s.tree i.bytes d.marks d.block

inductive Trace (sys : System) : State → List Input → List Child → State → Prop where
  | nil (s) : Trace sys s [] [] s
  | cons {s i d is ds v} :
      Step sys s i d → Trace sys (after d) is ds v → Trace sys s (i::is) (d::ds) v

variable {sys : System} {s u v : State} {i : Input} {d : Child}
  {is js : List Input} {ds es : List Child}

theorem step_iff (sep : Separate) (canon : Mutation.canonical s.tree) :
    next sys s i = some d ↔ Step sys s i d := by
  have apart := sep s.header.seq.val s.header.seq.isLt
  cases d with
  | mk p sch ms b =>
    constructor
    · intro hit
      simp only [next,Option.bind_eq_bind,Option.bind_eq_some] at hit
      obtain ⟨_,decode,_,fee,⟨marks,block⟩,go,endEq⟩ := hit
      cases Option.some.inj endEq
      obtain ⟨cert,extra⟩ := (PaySigned.check_iff canon apart).mp go
      obtain ⟨old,hist,f,q,x,y,loaded,ok,result,_⟩ := cert
      cases Option.some.inj (decode.symm.trans (PaySigned.decoded ok))
      obtain ⟨r,rd,pol⟩ := Validation.fee_iff.mp ok.fee
      cases Option.some.inj (rd.symm.trans fee)
      exact ⟨⟨old,hist,f,x,y,loaded,ok,pol,result⟩,fee,PaySigned.eligible ok extra,
        ((PaySigned.check_iff canon apart).mp go).1⟩
    intro h
    obtain ⟨_,_,_,_,_,_,ok,_⟩ := h.read
    have go := (PaySigned.check_iff canon apart).mpr
      ⟨h.certified,p,ok.packet.valid,ok.packet.wire,h.eligible⟩
    rw [next,PaySigned.decoded ok,h.fees,go]
    rfl

theorem header (h : Step sys s i d) : PayBlock.Header d.packet s.header d.block := by
  obtain ⟨_,_,_,_,_,_,_,_,res⟩ := h.read
  exact res.header

theorem sequence (h : Step sys s i d) : (after d).header.seq.val = s.header.seq.val + 1 :=
  (header h).linked.2.1

theorem canonical (h : Step sys s i d) : Mutation.canonical (after d).tree :=
  (header h).reproduced.ok

theorem signed (h : Step sys s i d) :
    PaymentPacket.Valid d.packet ∧ i.bytes = PaymentPacket.encode d.packet ∧
    d.packet.src = sys.crypto.account d.packet.key ∧ SignedClose.Signed sys.crypto d.packet := by
  obtain ⟨_,_,_,_,_,_,ok,_⟩ := h.read
  have a := ok.packet.admitted
  exact ⟨ok.packet.valid,ok.packet.wire,a.2.2.1,(SignedClose.encoding ok.packet.valid).mp a.1⟩

theorem run_iff (sep : Separate) (canon : Mutation.canonical s.tree) :
    run sys s is = some (ds,v) ↔ Trace sys s is ds v := by
  induction is generalizing s ds with
  | nil =>
    constructor
    · intro runEq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj runEq)
      exact .nil _
    intro tr
    cases tr; rfl
  | cons i is ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some]
    constructor
    · rintro ⟨first,a,⟨more,endState⟩,b,eq⟩
      cases Option.some.inj eq
      have h := (step_iff sep canon).mp a
      exact .cons h ((ih (canonical h)).mp b)
    intro tr
    cases tr with
    | cons h tail =>
      exact ⟨_,(step_iff sep canon).mpr h,_,(ih (canonical h)).mpr tail,rfl⟩

theorem unique (sep : Separate) (canon : Mutation.canonical s.tree)
    (a : Trace sys s is ds u) (b : Trace sys s is es v) :
    ds = es ∧ u = v :=
  Prod.mk.inj (Option.some.inj (((run_iff sep canon).mpr a).symm.trans
    ((run_iff sep canon).mpr b)))

theorem append (a : Trace sys s is ds u) (b : Trace sys u js es v) :
    Trace sys s (is ++ js) (ds ++ es) v := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem split (tr : Trace sys s (is ++ js) ds v) :
    ∃ pre post u, ds = pre ++ post ∧ Trace sys s is pre u ∧ Trace sys u js post v := by
  induction is generalizing s ds with
  | nil => exact ⟨[],_,_,rfl,.nil _,tr⟩
  | cons i is ih =>
    cases tr with
    | cons h tail =>
      obtain ⟨a,b,u,rfl,front,back⟩ := ih tail
      exact ⟨_::a,b,u,rfl,.cons h front,back⟩

theorem wires (tr : Trace sys s is ds v) :
    is.map Input.bytes = ds.map (fun d => PaymentPacket.encode d.packet) := by
  induction tr with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,(signed h).2.1,ih]

theorem height (tr : Trace sys s is ds v) :
    ds.length = is.length ∧ v.header.seq.val = s.header.seq.val + is.length ∧
    s.header.seq.val + is.length < 2^32 := by
  have fit : v.header.seq.val < 2^32 := v.header.seq.isLt
  induction tr with
  | nil => exact ⟨rfl,rfl,fit⟩
  | cons h _ ih =>
    have := sequence h
    obtain ⟨len,num,_⟩ := ih fit
    simp only [List.length_cons]; omega

theorem supply (tr : Trace sys s is ds v) :
    (v.header.drops.val : Int) + (ds.map fun d => d.packet.fee).sum = s.header.drops.val := by
  induction tr with
  | nil => simp
  | @cons s i d is ds v h _ ih =>
    have burn : ((after d).header.drops.val : Int) + d.packet.fee = s.header.drops.val :=
      (header h).burn
    simp only [List.map_cons,List.sum_cons]
    omega

end XRPL.PayPath
