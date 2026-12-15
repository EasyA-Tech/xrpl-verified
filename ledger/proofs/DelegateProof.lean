import DelegateJoint
import DelegateAccess
import DelegateOrigin
import DelegateCount

/-! A mixed history reads its grant table through SHAMap proof paths.
    Admission, placement, access decisions and origin use the same history. -/
namespace XRPL.DelegateProof
open DelegateFlow DelegateJoint

variable {H : Space} {stamp : Stamp} {xs : Batch} {s : State} {us : List Use}
  {a b id close : Nat}

theorem inputs (bd : Bounded H stamp xs) : CredBuild.Valid H.access (items xs) := by
  rintro ⟨a,m⟩ mem
  obtain ⟨u,hit,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨pre,post,eq,_⟩ := chosen.mp hit
  have sent : Action.send u ∈ xs := by rw [eq]; simp
  exact (bd _ sent).2 a m h

theorem result (bd : Bounded H stamp xs)
    (done : replay stamp initial xs = some (s,us)) :
    us = choose [] xs ∧ CredAccess.run CredAccess.initial (actions xs) = some s.data ∧
      Linked H (changes xs) s := by
  have h := match_run (first H) bd
  rw [done,Match,List.nil_append] at h
  obtain ⟨rfl,d,z⟩ := h
  exact ⟨rfl,d,z⟩

theorem stopped (bd : Bounded H stamp xs) :
    replay stamp initial xs = none ↔ CredAccess.run CredAccess.initial (actions xs) = none := by
  have h := match_run (first H) bd
  cases eq : replay stamp initial xs with
  | none => rw [eq,Match] at h; exact ⟨fun _ => h,fun _ => rfl⟩
  | some z =>
    obtain ⟨s,us⟩ := z
    rw [(result bd eq).2.1]
    simp

theorem realized (bd : Bounded H stamp xs) {d : CredAccess.State}
    (run : CredAccess.run CredAccess.initial (actions xs) = some d) :
    ∃ t, replay stamp initial xs = some (⟨d,t⟩,choose [] xs) ∧
      Linked H (changes xs) ⟨d,t⟩ := by
  cases eq : replay stamp initial xs with
  | none => rw [(stopped bd).mp eq] at run; contradiction
  | some z =>
    obtain ⟨⟨d',t⟩,us⟩ := z
    obtain ⟨rfl,same,ok⟩ := result bd eq
    rw [run] at same
    cases same
    exact ⟨t,rfl,ok⟩

theorem final_grant (bd : Bounded H stamp xs)
    (done : replay stamp initial xs = some (s,us)) {k : DelegateSet.Key}
    (mem : H.delegates k) (v : Nat) :
    v ∈ DelegateUtils.values (DelegateTree.read s.tree k) ↔
    DelegateRights.Authorization (changes xs) k v := by
  rw [((result bd done).2.2.1.2 k mem).1,DelegateRights.history_iff]
  rfl

theorem access (bd : Bounded H stamp xs)
    (done : replay stamp initial xs = some (s,us)) (now : close < 2^32)
    (ca : CredProof.Covered H.access s.data id a) :
    DomainAdmission.applyCode (CredProof.read s.tree close id) a = 0 ↔
      DelegateAccess.Qualified xs s.data close id a := by
  obtain ⟨_,run,_,old,_⟩ := result bd done
  rw [CredProof.same_code old ca]
  exact DelegateAccess.access_iff (CredBuild.ready (inputs bd)) run now

theorem combined (bd : Bounded H stamp xs)
    (done : replay stamp initial xs = some (s,us)) (now : close < 2^32)
    (ca : CredProof.Covered H.access s.data id a)
    (cb : CredProof.Covered H.access s.data id b) :
    Mutation.canonical s.tree ∧
    (∀ u, u ∈ us ↔ Prior xs u) ∧
    (∀ k, H.delegates k → DelegateTree.read s.tree k =
      DelegateBook.run DelegateBook.empty (changes xs) k) ∧
    (DomainAdmission.applyPair (CredProof.read s.tree close id) a b = 0 ↔
      DelegateAccess.Qualified xs s.data close id a ∧
      DelegateAccess.Qualified xs s.data close id b) := by
  obtain ⟨exactUs,_,z,_⟩ := result bd done
  refine ⟨z.1,fun _ => by rw [exactUs,chosen],fun k mem => (z.2 k mem).1,?_⟩
  rw [DomainAdmission.apply_pair,← DomainAdmission.exact_member,← DomainAdmission.exact_member,
    access bd done now ca,access bd done now cb]


end XRPL.DelegateProof
