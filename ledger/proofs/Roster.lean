import Pipeline

/-! Finite key projections of the committed tree. See ../Roster.md. -/
namespace XRPL.Roster
open SHAMap AccountJournal PaymentPacket Pipeline
open scoped Classical
noncomputable section

variable {e : Policy} {s u : State} {bs : List Nat} {p : Packet} {ks : List Key}
  {inputs : List (List Nat)} {ps : List Packet}

/-- A key with no readable account contributes zero to this projection. -/
def balance (e : Policy) (s : State) (k : Key) : Int :=
  ((readAt e s k).map Account.balance).getD 0

def total (e : Policy) (s : State) (ks : List Key) : Int :=
  (ks.map (balance e s)).sum

def delta (e : Policy) (p : Packet) (k : Key) : Int :=
  (if k = e.key p.dst then p.amount else 0) -
  (if k = e.key p.src then p.amount + p.fee else 0)

theorem step_balance (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : step e s bs = some (p,u)) (k : Key) :
    balance e u k = balance e s k + delta e p k := by
  obtain ⟨a,b,ap⟩ := (step_iff ..).mp run
  obtain ⟨_,hs,hd,other,_⟩ := effects codec ok ap
  have diff : e.key p.src ≠ e.key p.dst := ap.checks.1
  by_cases h : k = e.key p.src
  · subst k
    simp [balance,ap.source,hs,srcAfter,delta,diff]
    omega
  by_cases j : k = e.key p.dst
  · subst k
    simp [balance,ap.dest,hd,dstAfter,delta,h]
  simp [balance,readAt,other k h j,delta,h,j]

theorem step_domain (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : step e s bs = some (p,u)) (k : Key) :
    readAt e u k = none ↔ readAt e s k = none := by
  obtain ⟨a,b,ap⟩ := (step_iff ..).mp run
  obtain ⟨_,hs,hd,other,_⟩ := effects codec ok ap
  by_cases h : k = e.key p.src
  · subst k
    simp [hs,ap.source]
  by_cases j : k = e.key p.dst
  · subst k
    simp [hd,ap.dest]
  simp [readAt,other k h j]

theorem step_nonnegative (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : step e s bs = some (p,u)) (k : Key) (before : 0 ≤ balance e s k) :
    0 ≤ balance e u k := by
  obtain ⟨a,b,ap⟩ := (step_iff ..).mp run
  obtain ⟨_,hs,_,_,_⟩ := effects codec ok ap
  by_cases h : k = e.key p.src
  · subst k
    simp [balance,hs]
    have floor := (balances ap []).2.1
    omega
  rw [step_balance codec ok run]
  have pos : 0 < p.amount := ap.valid.amount.1
  simp only [delta,if_neg h]
  split <;> omega

/-- Net movement across the selected keys, including fees. -/
def net (e : Policy) (ks : List Key) (p : Packet) : Int :=
  (if e.key p.dst ∈ ks then p.amount else 0) -
  (if e.key p.src ∈ ks then p.amount + p.fee else 0)

def covers (e : Policy) (ks : List Key) (p : Packet) : Prop :=
  e.key p.src ∈ ks ∧ e.key p.dst ∈ ks

theorem indicator_cons {k : Key} (fresh : k ∉ ks) (target : Key) (x : Int) :
    (if target ∈ k::ks then x else 0) =
      (if k = target then x else 0) + (if target ∈ ks then x else 0) := by
  by_cases h : k = target
  · subst target
    simp [fresh]
  simp [h,Ne.symm h]

theorem net_cons {k : Key} (fresh : k ∉ ks) (e : Policy) (p : Packet) :
    net e (k::ks) p = delta e p k + net e ks p := by
  unfold net delta
  rw [indicator_cons fresh,indicator_cons fresh]
  omega

theorem step_subtotal (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : step e s bs = some (p,u)) (unique : ks.Nodup) :
    total e u ks = total e s ks + net e ks p := by
  induction ks with
  | nil => simp [total,net]
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have tailSum := ih tail
    rw [net_cons fresh]
    simp only [total,List.map_cons,List.sum_cons] at tailSum ⊢
    rw [step_balance codec ok run k,tailSum]
    omega

theorem step_conserves (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : step e s bs = some (p,u)) (unique : ks.Nodup) (both : covers e ks p) :
    total e u ks + p.fee = total e s ks := by
  rw [step_subtotal codec ok run unique]
  simp only [net,if_pos both.1,if_pos both.2]
  omega

/-- Lift a step identity for any integer-valued state projection. -/
theorem accumulate (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (project : State → Int) (movement : Packet → Int)
    (law : ∀ {s u : State} {bs : List Nat} {p : Packet}, Mutation.canonical s.tree →
      step e s bs = some (p,u) → project u = project s + movement p) :
    project u = project s + (ps.map movement).sum := by
  induction inputs generalizing s ps with
  | nil =>
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    simp
  | cons bs rest ih =>
    obtain ⟨p,v,tail,a,b,ap,last,rfl⟩ := (Pipeline.execute_cons ..).mp run
    have first : step e s bs = some (p,v) := (step_iff ..).mpr ⟨a,b,ap⟩
    have next := (effects codec ok ap).1
    simp only [List.map_cons,List.sum_cons]
    rw [ih next last,law ok first]
    omega

theorem trace_balance (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (k : Key) :
    balance e u k = balance e s k + (ps.map (fun p => delta e p k)).sum :=
  accumulate codec ok run (fun s => balance e s k) (fun p => delta e p k)
    (fun valid first => step_balance codec valid first k)

theorem trace_subtotal (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (unique : ks.Nodup) :
    total e u ks = total e s ks + (ps.map (net e ks)).sum :=
  accumulate codec ok run (fun s => total e s ks) (net e ks)
    (fun valid first => step_subtotal codec valid first unique)

theorem internal_fees (all : ∀ p ∈ ps, covers e ks p) :
    (ps.map (net e ks)).sum + (ps.map Packet.fee).sum = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have both := all p (by simp)
    have rest := ih (fun q h => all q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons]
    rw [show net e ks p = -p.fee by
      simp only [net,if_pos both.1,if_pos both.2]
      omega]
    omega

theorem trace_conserves (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (unique : ks.Nodup)
    (all : ∀ p ∈ ps, covers e ks p) :
    total e u ks + (ps.map Packet.fee).sum = total e s ks := by
  rw [trace_subtotal codec ok run unique,Int.add_assoc,internal_fees all,Int.add_zero]

theorem trace_domain_and_nonnegative (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (k : Key) :
    (readAt e u k = none ↔ readAt e s k = none) ∧
    (0 ≤ balance e s k → 0 ≤ balance e u k) := by
  induction inputs generalizing s ps with
  | nil =>
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    simp
  | cons bs rest ih =>
    obtain ⟨p,v,tail,a,b,ap,last,rfl⟩ := (Pipeline.execute_cons ..).mp run
    have first : step e s bs = some (p,v) := (step_iff ..).mpr ⟨a,b,ap⟩
    obtain ⟨dom,pos⟩ := ih (effects codec ok ap).1 last
    exact ⟨dom.trans (step_domain codec ok first k),
      fun h => pos (step_nonnegative codec ok first k h)⟩

theorem trace_supply_gap (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (unique : ks.Nodup)
    (all : ∀ p ∈ ps, covers e ks p) :
    u.supply - total e u ks = s.supply - total e s ks := by
  have header := (Pipeline.trace codec ok run).2.2.1
  have accounts := trace_conserves codec ok run unique all
  omega

def includeKey (k : Key) (ks : List Key) : List Key :=
  if k ∈ ks then ks else k :: ks

theorem includeKey_nodup (k : Key) (unique : ks.Nodup) : (includeKey k ks).Nodup := by
  unfold includeKey
  split
  · exact unique
  · exact List.nodup_cons.mpr ⟨by assumption,unique⟩

theorem includeKey_mem (k q : Key) (ks : List Key) :
    q ∈ includeKey k ks ↔ q = k ∨ q ∈ ks := by
  unfold includeKey
  split
  · rename_i h
    exact ⟨Or.inr,fun hq => hq.elim (fun eq => eq.symm ▸ h) id⟩
  · exact List.mem_cons

def participants (e : Policy) : List Packet → List Key
  | [] => []
  | p :: rest => includeKey (e.key p.src) (includeKey (e.key p.dst) (participants e rest))

theorem participants_nodup (e : Policy) (ps : List Packet) :
    (participants e ps).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih => exact includeKey_nodup _ (includeKey_nodup _ ih)

theorem participants_mem (e : Policy) (ps : List Packet) (k : Key) :
    k ∈ participants e ps ↔ ∃ p ∈ ps, k = e.key p.src ∨ k = e.key p.dst := by
  induction ps with
  | nil => simp [participants]
  | cons p ps ih =>
    simp only [participants,includeKey_mem,ih,List.mem_cons]
    constructor
    · rintro (h|h|⟨q,hq,side⟩)
      · exact ⟨p,Or.inl rfl,Or.inl h⟩
      · exact ⟨p,Or.inl rfl,Or.inr h⟩
      · exact ⟨q,Or.inr hq,side⟩
    · rintro ⟨q,rfl|hq,side⟩
      · exact side.imp_right Or.inl
      · exact Or.inr (Or.inr ⟨q,hq,side⟩)

theorem participants_conserve (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) :
    total e u (participants e ps) + (ps.map Packet.fee).sum = total e s (participants e ps) := by
  apply trace_conserves codec ok run (participants_nodup e ps)
  intro p hp
  exact ⟨(participants_mem ..).mpr ⟨p,hp,Or.inl rfl⟩,
    (participants_mem ..).mpr ⟨p,hp,Or.inr rfl⟩⟩

/-- The first transfer involving a key establishes the required input bound. -/
theorem participant_before (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) (k : Key) (mem : k ∈ participants e ps) :
    readAt e s k ≠ none ∧ 0 ≤ balance e s k := by
  induction inputs generalizing s ps with
  | nil =>
    simp only [execute,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    simp [participants] at mem
  | cons bs rest ih =>
    obtain ⟨p,v,tail,a,b,ap,last,rfl⟩ := (Pipeline.execute_cons ..).mp run
    obtain ⟨next,_,_,other,_⟩ := effects codec ok ap
    obtain ⟨_,_,_,_,_,_,_,_,funds,dest,_,_⟩ := ap.checks
    by_cases hs : k = e.key p.src
    · have pos : 0 < p.amount := ap.valid.amount.1
      have fee : 0 ≤ p.fee := ap.valid.fee.1
      simp [hs,balance,ap.source]
      omega
    by_cases hd : k = e.key p.dst
    · simp [hd,balance,ap.dest,dest]
    simp only [participants,includeKey_mem,hs,hd,false_or] at mem
    have same : readAt e v k = readAt e s k := by simp [readAt,other k hs hd]
    simpa only [balance,same] using ih next last mem

theorem participant_fees_bounded (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : execute e s inputs = some (ps,u)) :
    (ps.map Packet.fee).sum ≤ total e s (participants e ps) := by
  have nonneg (ks : List Key) (sub : ks ⊆ participants e ps) : 0 ≤ total e u ks := by
    induction ks with
    | nil => simp [total]
    | cons k ks ih =>
      have first := participant_before codec ok run k (sub List.mem_cons_self)
      have last := (trace_domain_and_nonnegative codec ok run k).2 first.2
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [total,List.map_cons,List.sum_cons] at rest ⊢
      omega
  have bound := nonneg (participants e ps) (fun _ h => h)
  have identity := participants_conserve codec ok run
  omega

end
end XRPL.Roster

#print axioms XRPL.Roster.trace_balance
#print axioms XRPL.Roster.trace_conserves
#print axioms XRPL.Roster.participants_conserve
#print axioms XRPL.Roster.participant_fees_bounded
