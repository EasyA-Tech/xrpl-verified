import AccountJournal
import PaymentPacket
import Authorization
import Accounting

/- Composition of canonical payment decoding, key policy, fee and reserve,
   sequence, two account writes, state root and the closed-ledger supply.
   Successful single-signature payments between existing accounts only. -/
namespace XRPL.Pipeline
open PaymentPacket AccountJournal SHAMap
open scoped Classical
noncomputable section

structure Policy where
  key : Nat → Key
  pack : Encoder
  unpack : Key → Blob → Option Account
  signer : List Nat → Nat
  verify : List Nat → List Nat → List Nat → Bool
  root : Tree → Nat → Authorization.Root
  reserve : Tree → Nat → Int
  base : Tree → Int
  needsTag : Tree → Nat → Bool
  pseudo : Tree → Nat → Bool
  restricted : Tree → Nat → Bool
  approved : Tree → Nat → Nat → Bool

/-- The typed account projection can be recovered exactly at its own key. -/
structure CodecOK (e : Policy) : Prop where
  inverse : ∀ k a, e.unpack k (e.pack k a) = some a
  canonical : ∀ k bs a, e.unpack k bs = some a → e.pack k a = bs

structure State where
  tree : Tree
  supply : Int

def readAt (e : Policy) (s : State) (k : Key) : Option Account :=
  (lookup k 0 s.tree).bind (e.unpack k)

theorem read_iff {e : Policy} (codec : CodecOK e) (s : State) (k : Key) (a : Account) :
    readAt e s k = some a ↔ lookup k 0 s.tree = some (e.pack k a) := by
  refine ⟨?_,fun h => by simp [readAt,h,codec.inverse]⟩
  intro read
  unfold readAt at read
  cases h : lookup k 0 s.tree with
  | none => simp [h] at read
  | some bs =>
    simp only [h,Option.bind_some] at read
    rw [codec.canonical _ _ _ read]

def allowed (e : Policy) (s : State) (p : Packet) (b : Account) : Bool :=
  if p.amount > e.base s.tree ∨ b.balance > e.base s.tree then
    !e.restricted s.tree p.dst || e.approved s.tree p.src p.dst
  else true

theorem allowed_iff (e : Policy) (s : State) (p : Packet) (b : Account) :
    allowed e s p b = true ↔
      (p.amount ≤ e.base s.tree ∧ b.balance ≤ e.base s.tree) ∨
      e.restricted s.tree p.dst = false ∨ e.approved s.tree p.src p.dst = true := by
  unfold allowed
  split
  · rename_i h
    have hn : ¬(p.amount ≤ e.base s.tree ∧ b.balance ≤ e.base s.tree) := by omega
    simp [hn]
  · exact iff_of_true rfl (Or.inl (by omega))

def srcAfter (a : Account) (p : Packet) : Account :=
  {a with balance := a.balance - p.fee - p.amount, sequence := (p.seq+1) % 2^32}

def dstAfter (b : Account) (p : Packet) : Account :=
  {b with balance := b.balance + p.amount, passwordSpent := false}

def journal (e : Policy) (p : Packet) (a b : Account) :=
  updates e.pack (e.key p.src) (e.key p.dst) (srcAfter a p) (dstAfter b p)

/-- Checks local to this projection, including the bounds on the state
    and distinct keys required to interpret it. -/
def gate (e : Policy) (s : State) (p : Packet) (a b : Account) : Prop :=
  e.key p.src ≠ e.key p.dst ∧
  e.verify p.key p.sig (signingBytes p) = true ∧
  Authorization.single p.src (e.signer p.key) (e.root s.tree p.src) = true ∧
  p.seq = a.sequence ∧ p.seq+1 < 2^32 ∧
  e.needsTag s.tree p.dst = false ∧ e.pseudo s.tree p.dst = false ∧
  allowed e s p b = true ∧
  p.amount + max (e.reserve s.tree p.src) p.fee ≤ a.balance ∧
  0 ≤ b.balance ∧ a.balance + b.balance ≤ s.supply ∧ s.supply ≤ Accounting.cap

def step (e : Policy) (s : State) (bs : List Nat) : Option (Packet × State) := do
  let p ← PaymentPacket.decode bs
  let a ← readAt e s (e.key p.src)
  let b ← readAt e s (e.key p.dst)
  if gate e s p a b then
    let t ← Mutation.commit s.tree (journal e p a b)
    some (p,⟨t,s.supply-p.fee⟩)
  else none

structure Applied (e : Policy) (s : State) (bs : List Nat) (p : Packet) (u : State)
    (a b : Account) : Prop where
  valid : Valid p
  wire : bs = PaymentPacket.encode p
  source : readAt e s (e.key p.src) = some a
  dest : readAt e s (e.key p.dst) = some b
  checks : gate e s p a b
  writes : Mutation.commit s.tree (journal e p a b) = some u.tree
  burn : u.supply = s.supply - p.fee

theorem step_iff (e : Policy) (s : State) (bs : List Nat) (p : Packet) (u : State) :
    step e s bs = some (p,u) ↔ ∃ a b, Applied e s bs p u a b := by
  constructor
  · intro run
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨q,hq,a,ha,b,hb,h⟩ := run
    split at h
    · rename_i pass
      simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨t,ht,rfl,rfl⟩ := h
      obtain ⟨v,wire⟩ := (decode_iff _ _).mp hq
      exact ⟨a,b,v,wire,ha,hb,pass,ht,rfl⟩
    · contradiction
  · rintro ⟨a,b,ok⟩
    have dec := (decode_iff bs p).mpr ⟨ok.valid,ok.wire⟩
    simp only [step,dec,Option.bind_eq_bind,Option.some_bind,ok.source,ok.dest,if_pos ok.checks,
      ok.writes,← ok.burn]

/-- The gate suffices to obtain a real journal result. -/
theorem can_apply {e : Policy} {s : State} {p : Packet} {a b : Account}
    (codec : CodecOK e) (ok : Mutation.canonical s.tree) (v : Valid p)
    (hs : readAt e s (e.key p.src) = some a)
    (hd : readAt e s (e.key p.dst) = some b) (pass : gate e s p a b) :
    ∃ u, step e s (PaymentPacket.encode p) = some (p,u) := by
  obtain ⟨t,done,_⟩ := payment_commit ok pass.1
    ((read_iff codec _ _ _).mp hs) ((read_iff codec _ _ _).mp hd)
    (srcAfter a p) (dstAfter b p)
  exact ⟨⟨t,s.supply-p.fee⟩,(step_iff _ _ _ _ _).mpr ⟨a,b,v,rfl,hs,hd,pass,done,rfl⟩⟩

variable {e : Policy} {s u : State} {bs : List Nat} {p : Packet} {a b : Account}

theorem effects (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : Applied e s bs p u a b) :
    Mutation.canonical u.tree ∧ readAt e u (e.key p.src) = some (srcAfter a p) ∧
    readAt e u (e.key p.dst) = some (dstAfter b p) ∧
    (∀ k, k ≠ e.key p.src → k ≠ e.key p.dst → lookup k 0 u.tree = lookup k 0 s.tree) ∧
    Mutation.commit u.tree (updates e.pack (e.key p.src) (e.key p.dst) a b) = some s.tree := by
  obtain ⟨ct,hs,hd,other⟩ := pair_effect ok run.checks.1 run.writes
  exact ⟨ct,(read_iff codec _ _ _).mpr hs,(read_iff codec _ _ _).mpr hd,other,
    payment_restore ok run.checks.1 ((read_iff codec _ _ _).mp run.source)
      ((read_iff codec _ _ _).mp run.dest) run.writes⟩

theorem balances (run : Applied e s bs p u a b) (frame : List Accounting.Entry) :
    Accounting.Commit
      ⟨.account a.balance :: .account b.balance :: frame,s.supply⟩
      ⟨.account (srcAfter a p).balance :: .account (dstAfter b p).balance :: frame,u.supply⟩
      p.fee p.fee ∧
    max 0 (e.reserve s.tree p.src - p.fee) ≤ (srcAfter a p).balance ∧
    0 ≤ u.supply ∧ u.supply ≤ s.supply := by
  obtain ⟨_,_,_,_,_,_,_,_,funds,dest,pre,cap⟩ := run.checks
  have pos : 0 < p.amount := run.valid.amount.1
  have fee : 0 ≤ p.fee := run.valid.fee.1
  have total : a.balance + b.balance ≤ Accounting.cap := by omega
  rw [run.burn]
  exact ⟨Accounting.direct_commit frame s.supply funds pos fee dest total,
    (Accounting.direct_payment funds pos fee dest total).2.1,by omega,by omega⟩

theorem receipt (run : Applied e s bs p u a b) :
    bs = PaymentPacket.encode p ∧ e.verify p.key p.sig (signingBytes p) = true ∧
    ((e.root s.tree p.src).regular = some (e.signer p.key) ∨
      ((e.root s.tree p.src).disabled = false ∧ p.src = e.signer p.key)) ∧
    (e.restricted s.tree p.dst = true → e.approved s.tree p.src p.dst = false →
      p.amount ≤ e.base s.tree ∧ b.balance ≤ e.base s.tree) ∧
    p.seq = a.sequence ∧ (srcAfter a p).sequence = a.sequence+1 ∧
    (dstAfter b p).passwordSpent = false := by
  obtain ⟨_,ver,key,n,fit,_,_,allow,_⟩ := run.checks
  refine ⟨run.wire,ver,(Authorization.single_iff _ _ _).mp key,?_,n,?_,rfl⟩
  · intro restricted denied
    have perm := (allowed_iff e s p b).mp allow
    simp [restricted,denied] at perm
    exact perm
  · change (p.seq+1) % 2^32 = a.sequence+1
    rw [Nat.mod_eq_of_lt fit,n]

def execute (e : Policy) (s : State) : List (List Nat) → Option (List Packet × State)
  | [] => some ([],s)
  | bs :: rest => do
    let (p,v) ← step e s bs
    let (ps,u) ← execute e v rest
    some (p::ps,u)

theorem monotone (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : Applied e s bs p u a b) {k : Key} {prior : Account}
    (old : readAt e s k = some prior) :
    ∃ next, readAt e u k = some next ∧ prior.sequence ≤ next.sequence := by
  obtain ⟨_,hs,hd,other,_⟩ := effects codec ok run
  by_cases src : k = e.key p.src
  · subst k
    obtain rfl := Option.some.inj (old.symm.trans run.source)
    exact ⟨_,hs,by rw [(receipt run).2.2.2.2.2.1]; omega⟩
  by_cases dst : k = e.key p.dst
  · subst k
    obtain rfl := Option.some.inj (old.symm.trans run.dest)
    exact ⟨_,hd,Nat.le_refl _⟩
  exact ⟨prior,by unfold readAt; rw [other k src dst]; exact old,Nat.le_refl _⟩

theorem execute_cons (e : Policy) (s u : State) (bs : List Nat)
    (rest : List (List Nat)) (packets : List Packet) :
    execute e s (bs :: rest) = some (packets,u) ↔
      ∃ p v ps a b, Applied e s bs p v a b ∧
        execute e v rest = some (ps,u) ∧ packets = p :: ps := by
  constructor
  · intro h
    simp only [execute,Option.bind_eq_bind,Option.bind_eq_some] at h
    obtain ⟨⟨p,v⟩,stepOK,⟨ps,w⟩,tail,eq⟩ := h
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨a,b,app⟩ := (step_iff _ _ _ _ _).mp stepOK
    exact ⟨p,v,ps,a,b,app,tail,rfl⟩
  · rintro ⟨p,v,ps,a,b,app,tail,rfl⟩
    have one := (step_iff _ _ _ _ _).mpr (show ∃ i j, Applied e s bs p v i j from ⟨a,b,app⟩)
    simp [execute,one,tail]

theorem trace {inputs : List (List Nat)} {ps : List Packet}
    (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) :
    Mutation.canonical u.tree ∧ ps.map PaymentPacket.encode = inputs ∧
    u.supply + (ps.map Packet.fee).sum = s.supply ∧
    (ps.map fun q => (q.src,q.seq)).Nodup ∧
    ∀ k prior, readAt e s k = some prior → ∃ final, readAt e u k = some final ∧
       prior.sequence ≤ final.sequence ∧
       ∀ q ∈ ps, e.key q.src = k → prior.sequence ≤ q.seq := by
  induction inputs generalizing s ps with
  | nil =>
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨ok,rfl,by simp,by simp,fun k a ha => ⟨a,ha,Nat.le_refl _,by simp⟩⟩
  | cons bs rest ih =>
    obtain ⟨p,v,qs,a,b,app,tail,rfl⟩ := (execute_cons _ _ _ _ _ _).mp run
    obtain ⟨cv,src,_,_,_⟩ := effects codec ok app
    obtain ⟨cu,wire,burn,nd,bound⟩ := ih cv tail
    obtain ⟨first,_,_,_,seq,inc,_⟩ := receipt app
    refine ⟨cu,by simp [wire,first],?_,?_,?_⟩
    · have charge := app.burn
      simp only [List.map_cons,List.sum_cons]
      omega
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,nd⟩
      intro mem
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
      obtain ⟨srcQ,seqQ⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,lower⟩ := bound _ _ src
      have after := lower q hq (congrArg e.key srcQ)
      omega
    · intro k prior old
      obtain ⟨next,hn,hstep⟩ := monotone codec ok app old
      obtain ⟨last,hf,hend,lower⟩ := bound _ _ hn
      refine ⟨last,hf,Nat.le_trans hstep hend,?_⟩
      intro q hq key
      rcases List.mem_cons.mp hq with rfl | hm
      · subst k
        obtain rfl := Option.some.inj (old.symm.trans app.source)
        exact Nat.le_of_eq seq.symm
      · exact Nat.le_trans hstep (lower q hm key)

end
end XRPL.Pipeline
