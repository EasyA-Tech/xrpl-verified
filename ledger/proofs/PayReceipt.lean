import PayOrderRows
import RootTotals

/-! Match a required-field SHAMap receipt to the concrete ordered
    AccountRoot command stream at the native-balance projection. -/
namespace XRPL.PayReceipt
open SHAMap (Key Hash Tree)
open Pipeline (Policy State Applied)
open Settlement (Receipt fee posting packet source)
open StateTable (Base Command Table result run order events)
open RootView (Mirror watched read)
open RootCodec (Row project)
open PaymentPacket (Packet)
open RootEffects (sent received charged)

def base (t : Tree) : Base :=
  fun k => (TreeUpdate.getRow t k).map (fun x => .account x.balance)

def prior (t : Tree) (k : Key) : Int :=
  ((TreeUpdate.getRow t k).map Row.balance).getD 0

def seqNo (t : Tree) (k : Key) : Nat :=
  ((TreeUpdate.getRow t k).map Row.sequence).getD 0

def commands (e : Policy) (t : Tree) : Receipt → List Command
  | .paid p => PayOps.pay (e.key p.src) (e.key p.dst)
      (prior t (e.key p.src)) (prior t (e.key p.dst)) p.amount p.fee
  | .charged p _ => PayOps.reset (e.key p.src) (prior t (e.key p.src)) p.fee

def table (e : Policy) (t : Tree) : Receipt → Table
  | .paid p => PayOps.payTable (e.key p.src) (e.key p.dst)
      (prior t (e.key p.src)) (prior t (e.key p.dst)) p.amount p.fee
  | .charged p _ => PayOps.resetTable (e.key p.src) (prior t (e.key p.src)) p.fee

def live (e : Policy) (t : Tree) : Receipt → Option PayRead.Receipt
  | .paid p => PayRead.pay (base t) (e.key p.src) (e.key p.dst) (BitVec.ofNat 32 p.seq)
      p.amount p.fee
  | .charged p _ => PayRead.reset (base t) (e.key p.src) (BitVec.ofNat 32 p.seq) p.fee

def posted (e : Policy) (t : Tree) (r : Receipt) := PayCharge.finish (table e t r) (fee r)
def journal (e : Policy) (t : Tree) (r : Receipt) := PayCharge.close (commands e t r) (fee r)
def changes (ks : List Key) (e : Policy) (t : Tree) (r : Receipt) :=
  events (base t) (posted e t r) (order ks)

structure Outcome (ks : List Key) (e : Policy) (t : Tree) (before : Int)
    (r : Receipt) (v : Tree) (after : Int) (cs : RootReplay.Changes) : Prop where
  input : seqNo t (source e r) = (packet r).seq
  output : seqNo v (source e r) = (packet r).seq + 1
  loaded : live e t r = some ⟨table e t r,prior t (source e r),fee r,
    (BitVec.ofNat 32 (packet r).seq)+1⟩
  replay : run (base t) (commands e t r) = some (table e t r)
  accepted : StateJournal.Accepted (order ks) (base t) before (journal e t r) (posted e t r)
    (packet r).fee
  state : result (base t) (posted e t r) = base v
  header : after = before - fee r
  callbacks : PayOrderRows.decode cs = some (changes ks e t r)

variable {k : Key} {x : Row} {e : Policy} {h : Hash} {height : Nat} {ks : List Key}
    {watch : List Receipt} {t v : Tree} {s u : State} {bs : List Nat} {r : Receipt}
    {p : Packet} {a b : AccountJournal.Account} {out : FeeOnly.Result}
    {cs : RootReplay.Changes}

theorem get (hit : read t k = some x) :
    base t k = some (.account x.balance) ∧ prior t k = x.balance ∧ seqNo t k = x.sequence := by
  simp [base,prior,seqNo,RootTotals.decoded,hit]

theorem frame (eq : SHAMap.lookup k 0 v = SHAMap.lookup k 0 t) :
    base v k = base t k := by simp only [base,RootTotals.decoded,RootView.read,eq]

theorem payment (width : height < 2^32) (m : Mirror e h height watch s t)
    (mem : Receipt.paid p ∈ watch) (app : Applied e s bs p u a b)
    (cover : Roster.covers e ks p)
    (exec : RootReplay.applyOne e h height t (.paid p) = some (v,cs)) :
    Outcome ks e t s.supply (.paid p) v u.supply cs := by
  have left : watched watch p.src := ⟨_,mem,Or.inl rfl⟩
  have right : watched watch p.dst := ⟨_,mem,Or.inr rfl⟩
  obtain ⟨x,hx,vx,nx,cx,rfl⟩ := RootView.extract m left app.source
  obtain ⟨y,hy,vy,ny,cy,rfl⟩ := RootView.extract m right app.dest
  let id := TxMap.txID h (.paid p)
  have one : RootEffects.Compatible x id height := cx _ mem
  have two : RootEffects.Compatible y id height := cy _ mem
  obtain ⟨ne,_,_,seq,_,_,_,_,funds,_,budget,cap⟩ := app.checks
  obtain ⟨vs,vd⟩ := RootEffects.payment_valid (id := id) app vx vy width
  obtain ⟨w,done,_,hs,hd,other⟩ := RootReplay.store_pair m.storedOk ne hx hy
    (sent x p id height) (received y p id height)
  have agree : RootReplay.applyOne e h height t (.paid p) =
      some (w,RootEffects.paymentChanges (e.key p.src) (e.key p.dst) x y p id height) := by
    unfold id at one two done ⊢
    simp [RootReplay.applyOne,packet,hx,nx,one,hy,ny,two,ne,done]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (exec.symm.trans agree))
  obtain ⟨sx,px,qx⟩ := get hx
  obtain ⟨dy,py,_⟩ := get hy
  obtain ⟨sender,_,qn⟩ := get (RootView.read_iff.mpr ⟨vs,hs⟩)
  obtain ⟨recipient,_,_⟩ := get (RootView.read_iff.mpr ⟨vd,hd⟩)
  have pos : 0 < p.amount := app.valid.amount.1
  have feeOK : 0 ≤ p.fee := app.valid.fee.1
  have neg := vy.balance
  simp only [project] at funds seq budget
  constructor
  · exact qx.trans seq.symm
  · exact qn
  · simp only [live,source,packet,fee,table,px,py]
    exact PayRead.pay_eq sx dy ne
  · simp only [commands,table,px,py]
    exact PayOps.pay_run sx dy ne
  · simp only [journal,commands,posted,table,px,py,packet,fee]
    exact PayCharge.pay_accepted sx dy ne cover.1 cover.2 feeOK (by omega)
      vx.balance vy.balance vs.balance vd.balance (by omega)
  · simp only [posted,table,px,py,fee]
    funext k
    change result _ (PayOps.payTable ..) k = _
    by_cases ls : k = e.key p.src
    · subst k; rw [PayOps.pay_source ne,sender]; rfl
    by_cases ld : k = e.key p.dst
    · subst k; rw [PayOps.pay_destination,recipient]; rfl
    rw [PayOps.pay_frame ls ld,frame (other k ls ld)]
  · exact app.burn
  · simp only [changes,posted,table,fee,px,py]
    exact PayOrderRows.pay sx dy ne cover.1 cover.2 vx vy vs vd

theorem charge (width : height < 2^32) (m : Mirror e h height watch s t)
    (mem : Receipt.charged out.packet out.fee ∈ watch) (app : FeeOnly.Claim e s bs out a)
    (cover : e.key out.packet.src ∈ ks)
    (exec : RootReplay.applyOne e h height t (.charged out.packet out.fee) = some (v,cs)) :
    Outcome ks e t s.supply (.charged out.packet out.fee) v out.post.supply cs := by
  have left : watched watch out.packet.src := ⟨_,mem,Or.inl rfl⟩
  obtain ⟨x,hx,vx,nx,cx,rfl⟩ := RootView.extract m left app.ready.source
  let id := TxMap.txID h (.charged out.packet out.fee)
  have one : RootEffects.Compatible x id height := cx _ mem
  have vs := RootEffects.reset_valid (id := id) app vx width
  obtain ⟨w,done,_,hs,other⟩ := RootReplay.store_one m.storedOk hx
    (charged x out.packet out.fee id height)
  have agree : RootReplay.applyOne e h height t (.charged out.packet out.fee) =
      some (w,RootEffects.resetChanges (e.key out.packet.src) x out.packet out.fee id height) := by
    unfold id at one done ⊢
    simp [RootReplay.applyOne,packet,hx,nx,one,done]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (exec.symm.trans agree))
  obtain ⟨sx,px,qx⟩ := get hx
  obtain ⟨sender,_,qn⟩ := get (RootView.read_iff.mpr ⟨vs,hs⟩)
  have cap : out.fee = min out.packet.fee x.balance := (FeeOnly.limits app).1
  have small := app.ready.checks.limit
  rw [← app.capped,cap] at small
  have funded : x.balance ≤ s.supply := app.ready.checks.covered
  constructor
  · exact qx.trans app.ready.checks.seqEq.symm
  · exact qn
  · simp only [live,source,packet,fee,table,px,cap]
    exact PayRead.reset_eq sx
  · simp only [commands,table,px]
    exact PayOps.reset_run sx
  · simp only [journal,commands,posted,table,px,packet,fee,cap]
    exact PayCharge.reset_accepted sx cover app.ready.valid.fee.1 small vx.balance (by omega)
  · simp only [posted,table,px,fee]
    funext k
    change result _ (PayOps.resetTable ..) k = _
    by_cases ls : k = e.key out.packet.src
    · subst k; rw [PayOps.reset_source,sender,cap]; rfl
    rw [PayOps.reset_frame ls,frame (other k ls)]
  · exact app.burn
  · simp only [changes,posted,table,fee,px]
    exact PayOrderRows.reset sx cover vx vs cap

theorem step (width : height < 2^32) (m : Mirror e h height watch s t)
    (mem : r ∈ watch) (app : Settlement.Commit e s bs r u)
    (cover : Roster.covers e ks (posting r))
    (exec : RootReplay.applyOne e h height t r = some (v,cs)) :
    Outcome ks e t s.supply r v u.supply cs := by
  cases app with
  | paid ap => exact payment width m mem ap cover exec
  | charged ap => exact charge width m mem ap cover.1 exec

variable {before after : Int}

theorem burn_once (ok : Outcome ks e t before r v after cs) :
    StateTable.burns (commands e t r) = 0 ∧
    StateTable.burns (journal e t r) = fee r ∧ after + fee r = before := by
  have fresh : (table e t r).destroyed = 0 := by cases r <;> rfl
  exact ⟨(StateTable.run_fee ok.replay).1.symm.trans fresh,
    (StateTable.run_fee ok.accepted.execution).1.symm,by rw [ok.header]; omega⟩

theorem sequence (ok : Outcome ks e t before r v after cs) :
    seqNo v (source e r) = seqNo t (source e r) + 1 ∧
    ((BitVec.ofNat 32 (packet r).seq)+1).toNat = seqNo v (source e r) := by
  have bound : seqNo v (source e r) < 2^32 := by
    rw [seqNo,RootTotals.decoded]
    cases eq : read v (source e r) with
    | none => exact Nat.zero_lt_succ _
    | some x => exact (RootView.read_iff.mp eq).1.sequence
  rw [ok.output] at bound
  rw [ok.input,ok.output,PayRead.sequence,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (packet r).seq < 2^32 by omega),Nat.mod_eq_of_lt bound]
  exact ⟨rfl,rfl⟩

theorem net (ok : Outcome ks e t before r v after cs) :
    Accounting.visit 0 ((changes ks e t r).map Prod.snd) = -fee r := by
  have chk := ok.accepted.checks
  have net := (Accounting.accepts_iff ..).mp chk
  rw [changes,StateTable.event_changes,Accounting.visit_difference _ _ net.2.2.2.2.2]
  have eq := net.2.2.2.1
  change _ + fee r = _ at eq
  omega

end XRPL.PayReceipt
