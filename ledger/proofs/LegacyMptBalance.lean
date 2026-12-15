import LegacyMptSend

namespace XRPL.LegacyMptBalance
open LegacyMpt LegacyMptSend
open MptEndpoint (one ceiling ceil)
open MptEndpointLedger (modulus)

def Sound (s : Sheet) (other : Nat) :=
  ∃ k, s.maximum = some k ∧ k ≤ ceiling ∧ s.outstanding ≤ k ∧
    s.outstanding = other + s.source.getD 0 + s.destination.getD 0

variable {g : Gates} {x : Request} {f : Facts} {s : Sheet} {k n a b pay other : Nat}
  {legacy : Nat → Option Nat} {e : Edit}

theorem issue_success : (issue s n).code = 0 ↔ s.maximum.isSome ∧ s.destination.isSome := by
  change (MptEndpointLedger.send false false (side s false) n).code = 0 ↔ _
  rw [MptEndpointLedger.issue_iff]
  cases t : s.maximum <;> cases u : s.destination <;> simp [side,t,u]

theorem issue_effect (h : s.maximum = some k) (d : s.destination = some b)
    (o : s.outstanding ≤ ceiling) (p : b ≤ ceiling) (a : n ≤ ceiling) :
    issue s n = ⟨0,{s with outstanding := s.outstanding+n,destination := some (b+n)},
      some ⟨n,b,(k : Int)-s.outstanding⟩,none⟩ := by
  have l : s.outstanding+n < modulus := by unfold ceiling modulus at *; omega
  have r : b+n < modulus := by unfold ceiling modulus at *; omega
  simp [issue,MptEndpointLedger.send,side,h,d,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,
    MptEndpointLedger.available]

theorem redeem_success : (redeem s n).code = 0 ↔ s.maximum.isSome ∧
    (∃ a, s.source = some a ∧ n ≤ a) ∧ n ≤ s.outstanding :=
  MptEndpointLedger.redeem_iff (v2 := false) (s := side s true)

theorem redeem_effect (h : s.maximum = some k) (d : s.source = some a)
    (n1 : n ≤ a) (n2 : n ≤ s.outstanding) :
    redeem s n = ⟨0,{s with outstanding := s.outstanding-n,source := some (a-n)},
      some ⟨n,a,(k : Int)-s.outstanding⟩,none⟩ := by
  simp [redeem,MptEndpointLedger.send,side,h,d,Nat.not_lt.mpr n1,Nat.not_lt.mpr n2,
    MptEndpointLedger.available]

theorem transit_success (good : Sound s other) (small : n ≤ ceiling) :
    (transit s n pay).code = 0 ↔ s.destination.isSome ∧ ∃ a, s.source = some a ∧ pay ≤ a := by
  obtain ⟨k,h,maxO,head,total⟩ := good
  cases t : s.destination with
  | none =>
    have bad : (issue s n).code ≠ 0 := by simp [issue_success,t]
    simp [transit,bad,t]
  | some v =>
    rw [t,Option.getD_some] at total
    rw [transit]
    simp only [issue_effect h t (by omega) (by omega) small,ne_eq,not_true_eq_false,if_false]
    rw [redeem_success]
    cases a : s.source <;> simp [h,a] at * <;> omega

theorem transit_effect (good : Sound s other) (small : n ≤ ceiling)
    (ok : (transit s n pay).code = 0) :
    ∃ k a b, s.maximum = some k ∧ s.source = some a ∧ s.destination = some b ∧ pay ≤ a ∧
      transit s n pay = ⟨0,
        {s with outstanding := s.outstanding+n-pay,source := some (a-pay),destination := some (b+n)},
        some ⟨n,b,(k : Int)-s.outstanding⟩,some ⟨pay,a,(k : Int)-(s.outstanding+n : Nat)⟩⟩ := by
  obtain ⟨d,a,t,v⟩ := (transit_success good small).mp ok
  obtain ⟨k,h,maxO,head,total⟩ := good
  obtain ⟨b,r⟩ := Option.isSome_iff_exists.mp d
  rw [r,t,Option.getD_some,Option.getD_some] at total
  refine ⟨k,a,b,h,t,r,v,?_⟩
  simp only [transit,issue_effect h r (by omega) (by omega) small,ne_eq,not_true_eq_false,if_false]
  let q : Sheet := {s with outstanding := s.outstanding+n,destination := some (b+n)}
  rw [redeem_effect (s := q) h t v (by simp [q]; omega)]

theorem conserve_transit (good : Sound s other) (small : n ≤ ceiling)
    (fee : n ≤ pay) (ok : (transit s n pay).code = 0) :
    let z := (transit s n pay).sheet
    Sound z other ∧ z.outstanding + (pay - n) = s.outstanding ∧
      z.source.getD 0 + pay = s.source.getD 0 ∧ z.destination.getD 0 = s.destination.getD 0 + n := by
  obtain ⟨k,a,b,h,r,t,l,v⟩ := transit_effect good small ok
  obtain ⟨i,g,m,j,u⟩ := good
  rw [h] at g
  cases g
  rw [r,t,Option.getD_some,Option.getD_some] at u
  simp [v,Sound,h,r,t]
  omega

theorem conserved (good : Sound s other) (small : n ≤ ceiling) (fee : n ≤ pay)
    (p : send x s n (fun _ => some pay) = some e) (ok : e.code = 0) :
    Sound e.sheet other := by
  have copied := good
  obtain ⟨k,h,m,j,u⟩ := copied
  unfold send at p
  split at p
  · cases p; exact good
  simp only [h] at p
  split at p
  · split at p
    · cases p; simp [still] at ok
    cases p
    obtain ⟨_,r⟩ := issue_success.mp ok
    obtain ⟨b,d⟩ := Option.isSome_iff_exists.mp r
    rw [d,Option.getD_some] at u
    simp [issue_effect h d (by omega) (by omega) small,Sound,h]
    omega
  split at p
  · cases p
    obtain ⟨_,⟨a,d,v⟩,b⟩ := redeem_success.mp ok
    rw [d,Option.getD_some] at u
    simp [redeem_effect h d v b,Sound,h]
    omega
  cases p
  exact (conserve_transit good small fee ok).1

theorem exact_pay (fix : g.cleanup = true) (p : one ≤ rate x f)
    (w : 0 < x.want) (b : x.budget ≤ ceiling) (attempt : (run g x f).attempted = some n)
    (legacy : Nat → Option Nat) (s : Sheet) :
    charge g x s f legacy n = send x s n (fun _ => some (ceil n (rate x f))) := by
  by_cases own : holders x = true
  · have fee := (checked_fare fix p w b attempt own legacy).1
    simp only [charge,send,fee,rate,if_pos own]
  have own' : x.source = x.issuer ∨ x.destination = x.issuer := by
    by_cases a : x.source = x.issuer
    · exact Or.inl a
    · exact Or.inr (by simpa [holders,a] using own)
  rcases own' with a|a <;> simp [charge,send,a]

theorem fixed_conserved (good : Sound s other) (fix : g.cleanup = true) (p : one ≤ rate x f)
    (w : 0 < x.want) (b : x.budget ≤ ceiling) (legacy : Nat → Option Nat) :
    Sound (execute g x s f legacy).state other := by
  cases h : (execute g x s f legacy).result.applied with
  | false => rw [discard h]; exact good
  | true =>
    obtain ⟨n,a,k,g,ok,_,st⟩ := applied h
    have budget := (LegacyMptResult.fixed_optimal fix p b w k).2.2.1
    have fee := MptEndpointAmount.floor_le p (ceil n (rate x f))
    rw [MptEndpointAmount.replay p] at fee
    rw [st]
    rw [exact_pay fix p w b k] at g
    exact conserved good (by omega) fee g ok

theorem fixed_fee (good : Sound s other) (fix : g.cleanup = true)
    (p : one ≤ rate x f) (w : 0 < x.want) (b : x.budget ≤ ceiling)
    (hold : holders x = true) (diff : x.source ≠ x.destination)
    (ok : (execute g x s f legacy).result.applied = true) :
    ∃ n, (run g x f).attempted = some n ∧ 0 < n ∧ n ≤ x.want ∧
      let z := (execute g x s f legacy).state
      let pay := ceil n f.rate
      n ≤ pay ∧ pay ≤ x.budget ∧ z.outstanding + (pay - n) = s.outstanding ∧
        z.source.getD 0 + pay = s.source.getD 0 ∧ z.destination.getD 0 = s.destination.getD 0 + n := by
  obtain ⟨n,a,k,c,success,_,st⟩ := applied ok
  have ⟨cost,fee,budget⟩ := checked_fare fix p w b k hold legacy
  have ⟨pos,maxW,_⟩ := LegacyMptResult.fixed_optimal fix p b w k
  have keep := good
  obtain ⟨m,h,_⟩ := keep
  simp only [holders,Bool.and_eq_true,bne_iff_ne] at hold
  simp [charge,send,Nat.ne_of_gt pos,diff,h,hold.1,hold.2,cost] at c
  subst a
  refine ⟨n,k,pos,maxW,fee,budget,?_⟩
  rw [st]
  exact (conserve_transit good (by omega) fee success).2

end XRPL.LegacyMptBalance
