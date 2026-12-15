import SharedLedger
import ChannelDispatch

/-! A common XRP valuation for account rows, escrows and payment channels.
    State includes Check entries. Checks do not themselves hold XRP. -/
namespace XRPL.NativeMix
open SHAMap (Key Hash)
open EscrowTrace (Scheme Roster sum_edit)
open RootCodec (Row)
open SharedLedger (Ledger escrowView checksView)
open ChannelLedger (Book)
open ChannelRules (Line)

structure World where
  core : Ledger
  lines : Key → Option Line

def drops (s : World) (a : Nat) := ((s.core.accounts a).map Row.balance).getD 0
def liquid (r : Roster) (s : World) := (r.people.map (drops s)).sum
def escrowed (r : Roster) (s : World) := (r.keys.map (EscrowTrace.held (escrowView s.core))).sum
def locked (s : World) (k : Key) := ((s.lines k).map ChannelLedger.held).getD 0
def reserved (r : Roster) (s : World) := (r.keys.map (locked s)).sum
def total (r : Roster) (s : World) := liquid r s + escrowed r s + reserved r s

def localOp (p : Scheme) (s : World) (a : SharedLedger.Action) :=
  {s with core := SharedLedger.run p s.core a}

def visible (p : Scheme) (r : Roster) (s : World) : SharedLedger.Action → Prop
  | .check a => CheckTrace.contains r.people (checksView s.core) a
  | .escrow a => EscrowTrace.visible p r (escrowView s.core) a

variable {p : Scheme} {s t : World} {r : Roster} {k j : Key} {src dst : Nat}
  {a b x y : Row} {o : SharedLedger.Action}

theorem decomposition (r : Roster) (s : World) :
    total r s = EscrowTrace.supply r (escrowView s.core) + reserved r s := rfl

theorem exchange (ok : visible p r s o) : total r (localOp p s o) = total r s := by
  cases o with
  | check c =>
    have eq : liquid r (localOp p s (.check c)) = liquid r s :=
      CheckTrace.step_total p.index (checksView s.core) c _ r.distinct ok
    rw [total,eq]
    rfl
  | escrow e =>
    rw [decomposition,decomposition r s]
    have eq : escrowView (localOp p s (.escrow e)).core =
        (EscrowTrace.run p (escrowView s.core) e).state := rfl
    rw [eq,EscrowTrace.step p _ _ e ok]
    rfl

def write (s : World) (n : Nat) (row : Row) : World :=
  {s with core := {s.core with accounts := fun i => if i = n then some row else s.core.accounts i}}

theorem read_back (s : World) (n : Nat) (x : Row) : (write s n x).core.accounts n = some x := by
  simp [write]

theorem read_away (s : World) (x : Row) (ne : dst ≠ src) :
    (write s src x).core.accounts dst = s.core.accounts dst := by simp [write,ne]

theorem update (hit : s.core.accounts src = some a) (mem : src ∈ r.people) (x : Row) :
    total r (write s src x) = total r s + (x.balance - a.balance) := by
  have eq : liquid r (write s src x) = liquid r s + (x.balance - a.balance) := by
    apply sum_edit _ _ src _ _ _ _ r.distinct mem
    · simp [drops,read_back,hit]
      omega
    · intro i ne
      rw [drops,read_away s x ne]
      rfl
  rw [total,eq,total]
  change liquid r s + _ + escrowed r s + reserved r s = _
  omega

theorem pair (left : s.core.accounts src = some a) (right : s.core.accounts dst = some b)
    (ne : src ≠ dst) (ms : src ∈ r.people) (md : dst ∈ r.people) (x y : Row) :
    total r (write (write s src x) dst y) =
      total r s + (x.balance - a.balance) + (y.balance - b.balance) := by
  have atDst := (read_away s x ne.symm).trans right
  rw [update atDst md, update left ms]

def replace (s : World) (k : Key) (next : Option Line) : World :=
  {s with lines := CheckLedger.put s.lines k next}

theorem change_lock (mem : k ∈ r.keys) (s : World) (next : Option Line) :
    total r (replace s k next) = total r s + ((next.map ChannelLedger.held).getD 0 - locked s k) := by
  have eq : reserved r (replace s k next) =
      reserved r s + ((next.map ChannelLedger.held).getD 0 - locked s k) := by
    apply sum_edit _ _ k _ _ _ _ r.unique mem
    · simp [locked,replace,CheckLedger.put_same]
      omega
    · intro i ne
      simp [locked,replace,CheckLedger.put_other _ ne _]
  rw [total,eq,total]
  change liquid r s + escrowed r s + _ = _
  omega

def project (s : World) (k : Key) (a b : Row) : Book :=
  ⟨a.balance,b.balance,a.owners,s.lines k⟩

def install (s : World) (k : Key) (src dst : Nat) (a b : Row) (book : Book) : World :=
  let x := {a with balance := book.owner,owners := book.count}
  let y := {b with balance := book.dest}
  replace (write (write s src x) dst y) k book.object

structure Pair (r : Roster) (s : World) (src dst : Nat) (a b : Row) : Prop where
  source : s.core.accounts src = some a
  destination : s.core.accounts dst = some b
  names : a.address = src ∧ b.address = dst
  distinct : src ≠ dst
  watches : src ∈ r.people ∧ dst ∈ r.people

theorem reconcile (pairOK : Pair r s src dst a b) (mem : k ∈ r.keys) (after : Book) :
    total r (install s k src dst a b after) - total r s =
      ChannelLedger.total after - ChannelLedger.total (project s k a b) := by
  obtain ⟨left,right,_,ne,ms,md⟩ := pairOK
  unfold install
  rw [change_lock mem,pair left right ne ms md]
  simp only [ChannelLedger.total,locked,write,project]
  omega

def indexID (k : Key) : CredentialPolicy.Id :=
  ⟨Finality.number (List.ofFn k),by
    have bound := (ChannelHistory.decode (List.ofFn k)).1
    rw [List.length_ofFn] at bound
    exact bound⟩

def links (p : Scheme) (s : World) (k : Key) (src dst : Nat) : ChannelDispatch.Body → Prop
  | .create offer => s.lines k = none ∧ offer.src = src ∧ offer.dst = dst ∧
      k = p.index (ChannelHistory.preimage offer)
  | .fund f => f.id = indexID k ∧ ∃ l, s.lines k = some l ∧
      l.offer.src = src ∧ l.offer.dst = dst ∧ k = p.index (ChannelHistory.preimage l.offer)
  | .claim c => c.id = indexID k ∧ ∃ l, s.lines k = some l ∧
      l.offer.src = src ∧ l.offer.dst = dst ∧ k = p.index (ChannelHistory.preimage l.offer)

structure ChannelCall (p : Scheme) (r : Roster) (s : World) (k : Key) (src dst : Nat)
    (a b : Row) (e : ChannelDispatch.Env) (body : ChannelDispatch.Body) : Prop where
  both : Pair r s src dst a b
  watched : k ∈ r.keys
  lookup : links p s k src dst body
  consistent : ChannelLedger.sound (project s k a b)
  liquidAfterFee : ∀ offer, body = .create offer →
    ChannelRules.createCode (ChannelDispatch.view e) offer = 0 → (offer.amount.val : Int) ≤ a.balance

def channel (s : World) (k : Key) (src dst : Nat) (a b : Row)
    (e : ChannelDispatch.Env) (body : ChannelDispatch.Body) :=
  install s k src dst a b (ChannelDispatch.process e (project s k a b) body).2

theorem channel_total {e : ChannelDispatch.Env} {body : ChannelDispatch.Body}
    (ok : ChannelCall p r s k src dst a b e body) :
    total r (channel s k src dst a b e body) = total r s := by
  have fresh : ∀ offer, body = .create offer → (project s k a b).object = none := by
    intro offer eq
    subst body
    exact ok.lookup.1
  have keep := ChannelDispatch.state (e := e) ok.consistent fresh ok.liquidAfterFee
  have eq := reconcile ok.both ok.watched (ChannelDispatch.process e (project s k a b) body).2
  rw [keep.2.1] at eq
  unfold channel
  omega

end XRPL.NativeMix
