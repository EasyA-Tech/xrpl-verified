import BridgePath

/-! Carry the origin of each stored vote through replacement, cleanup,
    deferred settlement, manual redemption and slot consumption. -/
namespace XRPL.BridgeOrigin
open BridgePath (Action Command Policy ctx apply)
open BridgeSetup (Spec)
open BridgeManual (Context)
open BridgePost (Ledger Outcome)
open BridgeIDs (State Claim Valid)
open BridgeWitness (Vote Env Eligible Unique Quorum)

abbrev Evidence := Nat → Nat → Vote → Prop

def Stored (E : Evidence) (s : State) : Prop :=
  ∀ k a, s.slots k = some a → ∀ v ∈ a.votes, E k a.source v

def Provides (E : Evidence) (a : Action) : Prop :=
  match a.2 with
  | .witness x proof => BridgeAuto.flight proof x = 0 →
      E x.id x.source (BridgeAuto.vote x)
  | _ => True

def Related (E : Evidence) (k : Nat) (source : Nat) (vs : List Vote) :=
  ∀ v ∈ vs, E k source v

variable {c : Context} {s : Ledger} {a : BridgeAuto.Request} {p : BridgeAuto.Proof}
    {v : BridgeAuto.Ready} {E : Evidence} {b : Spec} {action : Action}
    {x : BridgeManual.Request}

theorem fresh (E : Evidence) : Stored E BridgeIDs.empty := by
  intro k a h; contradiction

theorem erased {k : Nat} (old : Stored E s.ids) : Stored E (BridgeIDs.update s.ids k none) := by
  intro j row h
  by_cases eq : j = k
  · subst j; rw [BridgeIDs.here] at h; contradiction
  rw [BridgeIDs.away _ _ eq] at h
  exact old j row h

theorem revised (valid : Valid s.ids) (old : Stored E s.ids)
    (added : BridgeAuto.flight p a = 0 → E a.id a.source (BridgeAuto.vote a))
    (ok : BridgeAuto.authorize c s.ids a p = .ok v) :
    Related E a.id v.row.source v.update.votes := by
  obtain ⟨flight,_,e,_,_,eligible,_,seen,src,_,upd⟩ := BridgeAuto.authorize_iff.mp ok
  intro z member
  rw [upd] at member
  have nd := (valid.2 _ _ seen).2.2
  rcases (BridgeWitness.replace (BridgeWitness.key_iff.mpr eligible) nd).mp member with
    rfl|⟨_,prev,_⟩
  · rw [← src]; exact added flight
  exact old _ _ seen _ prev

theorem retained (old : Stored E s.ids) (new : Related E a.id v.row.source v.update.votes) :
    Stored E (BridgePost.retain s a.id v).ledger.ids := by
  intro j row h
  change (BridgeIDs.update s.ids a.id _).slots j = some row at h
  by_cases eq : j = a.id
  · subst j
    rw [BridgeIDs.here] at h
    cases Option.some.inj h
    exact new
  rw [BridgeIDs.away _ _ eq] at h
  exact old _ _ h

theorem automatic (valid : Valid s.ids) (old : Stored E s.ids)
    (added : BridgeAuto.flight p a = 0 → E a.id a.source (BridgeAuto.vote a)) :
    Stored E (BridgePost.automatic c s a p).ledger.ids := by
  unfold BridgePost.automatic
  split
  · exact old
  rename_i v ok
  have next := retained old (revised valid old added ok)
  split
  · exact next
  rename_i i tried
  have flags := BridgePost.ordinary tried
  rw [BridgePost.finish_eq flags.1 flags.2.1 (BridgeAuto.accepted ok).2.2.2.1]
  split
  · exact erased old
  split
  · exact old
  exact next

theorem owner (old : Stored E s.ids) :
    Stored E (BridgePost.manual c s x).ledger.ids := by
  unfold BridgePost.manual
  split
  · exact old
  dsimp only
  split
  · exact erased old
  exact old

theorem issue {t : State} (old : Stored E s.ids)
    {id : Nat} (h : BridgeIDs.Step s.ids (.allocate id) t) : Stored E t := by
  cases h with
  | allocate a _ _ blank =>
    intro j r hit
    change (BridgeIDs.update s.ids _ _).slots j = some r at hit
    by_cases eq : j = BridgeIDs.next s.ids.cursor
    · subst j
      rw [BridgeIDs.here] at hit
      cases Option.some.inj hit
      simp [blank]
    rw [BridgeIDs.away _ _ eq] at hit
    exact old _ _ hit

theorem step (b : Spec) (valid : Valid s.ids) (old : Stored E s.ids)
    (added : Provides E action) : Stored E (apply b s action).ledger.ids := by
  rcases action with ⟨d,cmd⟩
  cases cmd with
  | owner x => exact owner old
  | witness a p => exact automatic valid old added
  | reserve x before =>
    rw [apply,BridgePath.allocate]
    split
    · exact old
    rename_i y hit
    exact issue old (BridgeAllocate.allocated hit (fun _ => BridgePath.synced)).1

end XRPL.BridgeOrigin
