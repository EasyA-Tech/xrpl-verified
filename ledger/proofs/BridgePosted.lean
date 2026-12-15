import BridgeArrival

/-! Distinguish applying the transfer sandbox from publishing an outer
    account-creation claim. The ordered TER choice controls publication. -/
namespace XRPL.BridgePosted
open BridgeArrival (Request Env World vote input final attempt recipients run)
open BridgeSetup (Store Row)
open BridgeWindow (Edit)
open BridgeTransfer (Accounts total drops transfer)
open BridgeFinalize (severe ter creation mainRequest rewards)

variable {e : Env} {s u : World} {x : Request} {store : Store} {door : Nat}
  {rs ks : List Nat} {ev : Edit} {k : Nat} {i : BridgeFinalize.Input}
  {r : BridgeFinalize.Result} {bank : Accounts} {env : BridgeTransfer.Env}

theorem severity (r : BridgeFinalize.Result) : severe (ter r) = true ↔
    severe r.main = true ∨ severe (r.reward.getD 0) = true ∨ severe (r.removal.getD 0) = true := by
  unfold ter
  dsimp only
  split
  · rename_i h; simp [h]
  rename_i a
  split
  · rename_i h; simp [h]
  rename_i b
  split
  · rename_i h; simp [h]
  rename_i c
  split <;> try split
  all_goals simp [a,b,c]

theorem allowed (ok : creation r = 0) :
    severe r.main ≠ true ∧ severe (r.reward.getD 0) ≠ true ∧ severe (r.removal.getD 0) ≠ true := by
  have clean : severe (ter r) ≠ true := by
    obtain ⟨a,_,b⟩ := (BridgeFinalize.creation_iff r).mp ok
    rw [ne_eq,BridgeFinalize.severe_iff]
    exact fun h => h.elim a b
  rw [ne_eq,severity,not_or,not_or] at clean
  exact clean

theorem complete_flags (i : BridgeFinalize.Input) (code : Int) (b : BridgeReward.Result)
    (a : Accounts) (applied : Bool)
    (ok : creation (BridgeFinalize.complete i code b a applied) = 0) :
    (BridgeFinalize.complete i code b a applied).removed = i.claimPresent ∧
    (i.claimPresent = true → i.dirOK = true) := by
  have clear := (allowed ok).2.2
  cases p : i.claimPresent <;> cases q : i.dirOK <;>
    simp [BridgeFinalize.complete,p,q,severe,BridgeFinalize.tef] at clear ⊢

theorem removed (mode : i.keep = false) (ok : creation (BridgeFinalize.run env bank i) = 0) :
    (BridgeFinalize.run env bank i).removed = i.claimPresent ∧
    (i.claimPresent = true → i.dirOK = true) := by
  have clean := (allowed ok).2.1
  simp only [BridgeFinalize.run,BridgeFinalize.finish,mode,Bool.false_eq_true,and_false,
    if_false,BridgeFinalize.afterReward] at ok clean ⊢
  split at ok
  · rename_i bad
    rw [if_pos bad] at clean
    simp [severe] at clean
    exact False.elim (clean.2 (bad.2.resolve_left id))
  rename_i good
  rw [if_neg good]
  split at ok
  · rename_i a; rw [if_pos a]; exact complete_flags _ _ _ _ _ ok
  rename_i a; rw [if_neg a]; exact complete_flags _ _ _ _ _ ok

theorem deletion (ok : creation (final e s x door rs) = 0) :
    (final e s x door rs).removed = (s.window.slots x.count).isSome ∧
    ∀ row, s.window.slots x.count = some row → e.remove row.page = true := by
  have h := removed (i := input e s x door rs) rfl ok
  refine ⟨h.1,?_⟩
  intro row found
  simpa [input,found] using h.2

theorem successful (ok : ter (final e s x door rs) = 0) (k : Nat) :
    drops (final e s x door rs).accounts k =
      drops s.accounts k + ((if k = x.destination then x.amount else 0) -
        (if k = door then x.amount else 0)) +
      BridgeReward.net door (e.split x.reward rs.length) k (final e s x door rs).events :=
  BridgeFinalize.settled ok k

def Covers (keys : List Nat) (e : Env) (store : Store) (s : World) (x : Request) : Prop :=
  ∀ r rs, BridgeSetup.read store x.spec = some r → recipients e s x = some rs →
    r.account ∈ keys ∧ x.destination ∈ keys ∧ ∀ a ∈ rs, a ∈ keys

theorem conserved (nd : ks.Nodup) (cover : Covers ks e store s x) :
    total (run e store s x).2.accounts ks = total s.accounts ks := by
  cases eq : attempt e store s x with
  | error c => rw [BridgeArrival.rollback eq]
  | ok pair =>
    obtain ⟨ev,u⟩ := pair
    rw [run,eq]
    change total u.accounts ks = _
    obtain ⟨row,admission,out⟩ := BridgeArrival.certified.mp eq
    rcases BridgeArrival.post_iff.mp out with ⟨wait,h⟩|⟨rcps,pay,done⟩
    · simp only [total,(BridgeArrival.parked admission wait h).2]
    obtain ⟨_,_,rfl⟩ := BridgeArrival.complete_iff.mp done
    obtain ⟨door,dst,all⟩ := cover row rcps admission.found pay
    exact BridgeFinalize.funds e.transfer s.accounts nd
      (i := input e s x row.account rcps) ⟨door,dst,door,all⟩

theorem unfunded (bad : ter (final e s x door rs) = 104) :
    BridgeArrival.complete e s x door rs = .error 104 := by
  simp [BridgeArrival.complete,creation,bad]

theorem outer_abort (code : creation (final e s x door rs) ≠ 0)
    {row : Row} (h : BridgeArrival.Ready e store s x row) (same : door = row.account)
    (pay : recipients e s x = some rs) : run e store s x = (.skip,s) := by
  subst door
  cases eq : attempt e store s x with
  | error c => exact BridgeArrival.rollback eq
  | ok pair =>
    obtain ⟨ev,u⟩ := pair
    obtain ⟨r,ready,done⟩ := BridgeArrival.certified.mp eq
    cases Option.some.inj (ready.found.symm.trans h.found)
    rw [BridgeArrival.post,pay] at done
    exact False.elim (code (BridgeArrival.complete_iff.mp done).1)

theorem offered {r : Row} (h : BridgeArrival.Ready e store s x r)
    (pay : recipients e s x = some rs) (ok : creation (final e s x r.account rs) = 0) :
    run e store s x =
      (.consume x.count rs,⟨BridgeWindow.advance s.window x.count,(final e s x r.account rs).accounts⟩) := by
  have attemptOK := BridgeArrival.certified.mpr
    ⟨r,h,BridgeArrival.post_iff.mpr (.inr ⟨rs,pay,BridgeArrival.complete_iff.mpr
      ⟨ok,rfl,rfl⟩⟩)⟩
  rw [run,attemptOK]; rfl

theorem partially_paid (mode : i.keep = false)
    (dir : i.claimPresent = true → i.dirOK = true)
    (main : (transfer env bank (mainRequest i)).code ≠ 0)
    (normal : severe (transfer env bank (mainRequest i)).code = false)
    (funded : (transfer env bank (mainRequest i)).code ≠ 104)
    (short : (rewards env i (transfer env bank (mainRequest i))).code = 104) :
    let result := BridgeFinalize.run env bank i
    ter result = (transfer env bank (mainRequest i)).code ∧
    creation result = 0 ∧ result.applied = true ∧
    drops result.accounts = drops (rewards env i (transfer env bank (mainRequest i))).accounts := by
  have chosen : ter (BridgeFinalize.run env bank i) = (transfer env bank (mainRequest i)).code := by
    cases z : i.claimPresent
    · simp [BridgeFinalize.run,BridgeFinalize.finish,BridgeFinalize.afterReward,mode,main,short,
        BridgeFinalize.complete,z,ter,normal,show severe 104 = false by decide,
        show severe 0 = false by decide]
    simp [BridgeFinalize.run,BridgeFinalize.finish,BridgeFinalize.afterReward,mode,main,short,
      BridgeFinalize.complete,z,dir z,ter,normal,show severe 104 = false by decide,
      show severe 0 = false by decide]
  exact ⟨chosen,by simp [creation,chosen,normal,funded],BridgeFinalize.creation_partial _ _ _ mode main short⟩

theorem rollback (mode : i.keep = false)
    (dir : i.claimPresent = true → i.dirOK = true)
    (main : (transfer env bank (mainRequest i)).code = 0)
    (short : (rewards env i (transfer env bank (mainRequest i))).code = 104) :
    let result := BridgeFinalize.run env bank i
    creation result = 104 ∧ result.applied = false ∧ drops result.accounts = drops bank := by
  refine ⟨?_,BridgeFinalize.creation_rollback _ _ _ mode main short⟩
  cases z : i.claimPresent
  · simp [BridgeFinalize.run,BridgeFinalize.finish,BridgeFinalize.afterReward,mode,main,short,
      BridgeFinalize.complete,z,creation,ter,severe,BridgeFinalize.tef]
  simp [BridgeFinalize.run,BridgeFinalize.finish,BridgeFinalize.afterReward,mode,main,short,
      BridgeFinalize.complete,z,dir z,creation,ter,severe,BridgeFinalize.tef]

end XRPL.BridgePosted
