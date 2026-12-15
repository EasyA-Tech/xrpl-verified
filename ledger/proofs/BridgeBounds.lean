import BridgeLock
import BridgeFinalize

/-! Balance feasibility in addition to conservation. The source of a commit
    may test a larger balance than the one that will actually be debited. -/
namespace XRPL.BridgeBounds
open BridgeTransfer (Account Accounts Env Request drops total charge transfer)
open BridgeFinalize (Input)
open BridgeLock (charged)

def Nonnegative (s : Accounts) := ∀ k, 0 ≤ drops s k
def Reserve (e : Env) := ∀ a x, 0 ≤ e.reserve a x

variable {e : Env} {s : Accounts} {r : Request} {i : Input} {ks : List Nat}
  {fee : Int} {x : BridgeLock.Request} {store : BridgeSetup.Store} {a : Account}

theorem subtotal (h : Nonnegative s) (ks : List Nat) : 0 ≤ total s ks := by
  induction ks with
  | nil => exact Int.le_refl _
  | cons k ks ih => exact Int.add_nonneg (h k) ih

theorem one (h : Nonnegative s) {k : Nat} (mem : k ∈ ks) : drops s k ≤ total s ks := by
  induction ks with
  | nil => contradiction
  | cons j ks ih =>
    change drops s k ≤ drops s j + total s ks
    rcases List.mem_cons.mp mem with eq|later
    · rw [eq]
      exact Int.le_add_of_nonneg_right (subtotal h ks)
    exact Int.le_trans (ih later) (Int.le_add_of_nonneg_left (h j))

theorem transfer_iff (h : Nonnegative s) (pos : 0 ≤ r.amount) :
    Nonnegative (transfer e s r).accounts ↔
      ((transfer e s r).code = 0 → r.dst ≠ r.src → r.amount ≤ drops s r.src) := by
  constructor
  · intro good ok ne
    have enough := good r.src
    rw [BridgeTransfer.change,if_pos ok,if_neg (Ne.symm ne),if_pos rfl] at enough
    omega
  intro safe k
  have lo := h k
  rw [BridgeTransfer.change]
  by_cases ok : (transfer e s r).code = 0
  · rw [if_pos ok]
    by_cases same : r.dst = r.src
    · simp [same,lo]
    have enough := safe ok same
    by_cases eq : k = r.src
    · subst k; rw [if_neg (Ne.symm same),if_pos rfl]; omega
    rw [if_neg eq]; split <;> omega
  rw [if_neg ok,Int.add_zero]; exact lo

theorem transfer_ok (h : Nonnegative s) (reserve : Reserve e)
    (pos : 0 ≤ r.amount) (plain : r.submit = none) :
    Nonnegative (transfer e s r).accounts := by
  apply (transfer_iff h pos).mpr
  intro ok ne
  obtain ⟨_,acct,hit,enough,_⟩ := ((BridgeTransfer.accepted ..).mp ok).resolve_left ne
  have lower := reserve r.src acct
  simp [BridgeTransfer.available,plain] at enough
  simp [drops,hit]; omega

theorem reward_run (payer : Nat) {share : Int} (pos : 0 ≤ share)
    (h : Nonnegative s) (reserve : Reserve e) (as : List Nat) :
    Nonnegative (BridgeReward.run e s payer share as).accounts := by
  induction as generalizing s with
  | nil => exact h
  | cons d as ih =>
    have posted := transfer_ok (r := BridgeReward.payment payer d share) h reserve pos rfl
    rw [BridgeReward.run]
    split
    · exact posted
    exact ih posted

theorem rewards (h : Nonnegative s) (reserve : Reserve e) (positive : 0 ≤ i.amount)
    (reward : 0 ≤ i.share) :
    Nonnegative (BridgeFinalize.rewards e i (transfer e s (BridgeFinalize.mainRequest i))).accounts := by
  rw [BridgeFinalize.rewards,(BridgeReward.kept ..).1]
  exact reward_run _ reward (transfer_ok h reserve positive rfl) reserve _

theorem finalize (h : Nonnegative s) (reserve : Reserve e) (positive : 0 ≤ i.amount)
    (reward : 0 ≤ i.share) :
    Nonnegative (BridgeFinalize.run e s i).accounts := by
  unfold Nonnegative
  rw [BridgeFinalize.publication]
  split
  · exact rewards h reserve positive reward
  exact h

theorem publish (h : Nonnegative s) (reserve : Reserve e) (positive : 0 ≤ i.amount)
    (reward : 0 ≤ i.share) (code : Int) :
    Nonnegative (BridgeFinalize.publish s (BridgeFinalize.run e s i) code) := by
  unfold BridgeFinalize.publish
  split
  · exact finalize h reserve positive reward
  exact h

theorem final_range (h : Nonnegative s) (reserve : Reserve e) (positive : 0 ≤ i.amount)
    (reward : 0 ≤ i.share) (nd : ks.Nodup) (cover : BridgeFinalize.Covers ks i)
    (code : Int) {k : Nat} (mem : k ∈ ks) :
    let t := BridgeFinalize.publish s (BridgeFinalize.run e s i) code
    0 ≤ drops t k ∧ drops t k ≤ total s ks := by
  have safe := publish h reserve positive reward code
  have hi := one safe mem
  rw [BridgeFinalize.conserved e s nd cover code] at hi
  exact ⟨safe k,hi⟩

theorem fee_ok (h : Nonnegative s) (hit : s x.src = some a) (fits : fee ≤ a.balance) :
    Nonnegative (charge s x.src fee) := by
  intro k
  by_cases eq : k = x.src
  · simp [drops,charge,hit,eq,BridgeTransfer.same]; omega
  simpa [drops,charge,hit,BridgeTransfer.other _ _ eq] using h k

theorem commit_iff (h : Nonnegative s) (hit : s x.src = some a) (fits : fee ≤ a.balance) :
    Nonnegative (charged e s fee store x).accounts ↔
      ((charged e s fee store x).code = 0 → x.amount + fee ≤ a.balance) := by
  have post := fee_ok h hit fits
  constructor
  · intro good ok
    have lo := good x.src
    rw [drops,(BridgeLock.reserve hit ok).2] at lo
    simp at lo
    omega
  intro enough
  by_cases done : (charged e s fee store x).code = 0
  · have room := enough done
    obtain ⟨r,b,y,_,_,ready,_,hy,_,credit,frame⟩ := BridgeLock.effect done
    intro k
    by_cases same : k = x.src
    · subst k
      rw [drops,(BridgeLock.reserve hit done).2]
      simp; omega
    unfold charged
    have lo := post k
    by_cases dst : k = r.account
    · subst k
      rw [drops,hy] at lo
      have pos := ready.1
      rw [drops,credit]
      simp [BridgeLock.spend,pos] at lo ⊢
      omega
    rw [drops,frame k same dst]
    exact lo
  unfold charged at *
  rw [BridgeLock.rejected done]
  exact post

theorem covered (h : Nonnegative s) (hit : s x.src = some a)
    (fits : fee ≤ a.balance)
    (headroom : fee ≤ e.reserve x.src {a with balance := a.balance - fee}) :
    Nonnegative (charged e s fee store x).accounts := by
  apply (commit_iff h hit fits).mpr
  intro ok
  have enough := (BridgeLock.reserve hit ok).1
  omega

theorem lock_range (h : Nonnegative s) (hit : s x.src = some a)
    (fits : fee ≤ a.balance)
    (headroom : fee ≤ e.reserve x.src {a with balance := a.balance - fee})
    (nd : ks.Nodup) (cover : BridgeLock.Covers ks store x) {k : Nat} (mem : k ∈ ks) :
    let t := (charged e s fee store x).accounts
    0 ≤ drops t k ∧ drops t k + fee ≤ total s ks := by
  have safe := covered (store := store) h hit fits headroom
  have hi := one safe mem
  have eq := BridgeLock.charged_total e fee hit nd cover
  exact ⟨safe k,by omega⟩
end XRPL.BridgeBounds
