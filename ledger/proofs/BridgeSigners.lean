import BridgeWitness
import SignerPolicy

/-! Project decoded signer-list ledger entries into the door's weight map. -/
namespace XRPL.BridgeSigners
open SignerPolicy (Input Entry Policy Good)
open BridgeWitness (Env Account Vote Eligible Bounded credit total)

abbrev Accounts := Nat → Option Account
abbrev Rows := Nat → Option Input
abbrev Weights := Nat → Option Nat

def assign (w : Weights) (x : Entry) : Weights :=
  fun i => if i = x.id then some x.weight.val else w i

def weights (xs : List Entry) := xs.foldl assign (fun _ => none)

def env (a : Accounts) (p : Policy) : Env :=
  ⟨p.quorum.toNat,weights p.entries,a⟩

def extract (a : Accounts) (r : Rows) (door : Nat) : Except Int Env :=
  if (a door).isNone then .error 144 else
  match r door with
  | none => .error 178
  | some row =>
    if !row.namesOK then .error 144 else
    match row.entries with
    | none => .error 144
    | some xs => .ok (env a ⟨row.quorum,xs⟩)

variable {a : Accounts} {r : Rows} {door k : Nat} {e : Env} {p : Policy}
    {w : Weights} {xs : List Entry} {v : Vote} {vs : List Vote}

theorem read_iff : extract a r door = .ok e ↔
    (a door).isSome = true ∧
    ∃ row xs, r door = some row ∧ row.namesOK = true ∧ row.entries = some xs ∧
      e = env a ⟨row.quorum,xs⟩ := by
  cases hd : a door <;> cases hr : r door <;> simp [extract,hd,hr]
  rename_i _ row
  cases ok : row.namesOK <;> cases entries : row.entries <;> simp [ok,entries,eq_comm]

theorem no_list : extract a r door = .error 178 ↔
    (a door).isSome = true ∧ r door = none := by
  cases hd : a door <;> cases hr : r door <;> simp [extract,hd,hr]
  rename_i _ row
  cases ok : row.namesOK <;> cases entries : row.entries <;> simp [ok,entries]

theorem untouched (w : Weights) (absent : k ∉ xs.map Entry.id) :
    xs.foldl assign w k = w k := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [List.foldl_cons,ih _ absent.2,assign,if_neg absent.1]

theorem last (pre : List Entry) (x : Entry) (absent : x.id ∉ xs.map Entry.id) :
    weights (pre ++ x :: xs) x.id = some x.weight.val := by
  rw [weights,List.foldl_append,List.foldl_cons,untouched _ absent,assign,if_pos rfl]

theorem stored {n : Nat} (hit : weights xs k = some n) :
    ∃ x ∈ xs, x.id = k ∧ x.weight.val = n := by
  have aux (ys : List Entry) (m : Weights) (h : ys.foldl assign m k = some n) :
      m k = some n ∨ ∃ x ∈ ys, x.id = k ∧ x.weight.val = n := by
    induction ys generalizing m with
    | nil => exact .inl h
    | cons y ys ih =>
      rcases ih _ h with eq|⟨x,mem,eq⟩
      · by_cases same : k = y.id
        · rw [assign,if_pos same] at eq
          exact .inr ⟨y,.head _,same.symm,Option.some.inj eq⟩
        rw [assign,if_neg same] at eq
        exact .inl eq
      exact .inr ⟨x,.tail _ mem,eq⟩
  exact (aux xs (fun _ => none) hit).resolve_left (by simp)

theorem bounded (a : Accounts) (p : Policy) : Bounded (env a p) := by
  intro _ _ hit
  obtain ⟨x,_,_,rfl⟩ := stored hit
  exact x.weight.isLt

theorem extracted (hit : extract a r door = .ok e) :
    Bounded e ∧ e.quorum < 2^32 ∧ e.account = a := by
  obtain ⟨_,row,xs,_,_,_,rfl⟩ := read_iff.mp hit
  exact ⟨bounded _ _,row.quorum.isLt,rfl⟩

theorem listed (h : Eligible (env a p) v) : v.signer ∈ p.entries.map Entry.id := by
  obtain ⟨_,hit⟩ := h.1
  obtain ⟨x,hx,eq,_⟩ := stored hit
  exact List.mem_map.mpr ⟨x,hx,eq⟩

theorem small {us vs : List Nat} (nd : us.Nodup) (sub : us ⊆ vs) :
    us.length ≤ vs.length := by
  induction us generalizing vs with
  | nil => simp
  | cons i us ih =>
    obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp (sub (List.mem_cons_self))
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    have rel : us ⊆ pre ++ tail := by
      intro j mem
      have h := sub (List.mem_cons_of_mem i mem)
      have ne : j ≠ i := by intro eq; subst j; contradiction
      simpa [ne] using h
    have prev := ih rest rel
    simp at prev ⊢
    omega

theorem unique_ids (ok : Good door p) : (p.entries.map Entry.id).Nodup := by
  apply List.pairwise_map.mpr
  exact ok.2.2.1.imp (fun lt => Nat.ne_of_lt lt)

theorem by_entry (ok : Good door p) {x : Entry} (mem : x ∈ p.entries) :
    (env a p).weight x.id = some x.weight.val := by
  obtain ⟨pre,tail,split⟩ := List.mem_iff_append.mp mem
  have nd := unique_ids ok
  change weights p.entries x.id = _
  rw [split] at nd ⊢
  rw [List.map_append,List.map_cons] at nd
  exact last _ _ (List.nodup_cons.mp (List.pairwise_append.mp nd).2.1).1

theorem clean_limit (ok : Good door p) (nd : BridgeWitness.Unique vs)
    (all : ∀ u ∈ vs, Eligible (env a p) u) : vs.length ≤ 32 := by
  have h : vs.map Vote.signer ⊆ p.entries.map Entry.id := by
    intro _ mem
    obtain ⟨u,hit,rfl⟩ := List.mem_map.mp mem
    exact listed (all u hit)
  have len := small nd h
  rw [List.length_map,List.length_map] at len
  exact Nat.le_trans len ok.2.1

theorem retained_limit (ok : Good door p) (nd : BridgeWitness.Unique vs) (v : Vote) :
    (BridgeWitness.add (env a p) vs v).votes.length ≤ 32 :=
  clean_limit (a := a) ok (BridgeWitness.add_unique _ v nd)
    (fun _ mem => BridgeWitness.add_valid mem)

def mass (e : Env) (ids : List Nat) := (ids.map (fun k => (e.weight k).getD 0)).sum

theorem mass_total (e : Env) (vs : List Vote) : mass e (vs.map Vote.signer) = total e vs := by
  rw [mass,List.map_map]; rfl

theorem all_weight (ok : Good door p) :
    mass (env a p) (p.entries.map Entry.id) = SignerPolicy.weight p.entries := by
  rw [mass,List.map_map,SignerPolicy.weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x mem
  simp [Function.comp_def,by_entry (a := a) ok mem]

theorem split (e : Env) (xs ys : List Nat) :
    mass e (xs ++ ys) = mass e xs + mass e ys := by
  induction xs with
  | nil => simp [mass]
  | cons k ks ih => simp [mass] at ih ⊢; omega

theorem mono {us vs : List Nat} (nd : us.Nodup) (sub : us ⊆ vs) (e : Env) :
    mass e us ≤ mass e vs := by
  induction us generalizing vs with
  | nil => exact Nat.zero_le _
  | cons i us ih =>
    obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    have rel : us ⊆ pre ++ tail := by
      intro j mem
      have h := sub (List.mem_cons_of_mem i mem)
      have ne : j ≠ i := by intro eq; subst j; contradiction
      simpa [ne] using h
    have prev := ih rest rel
    rw [split] at prev ⊢
    simp only [mass,List.map_cons,List.sum_cons] at prev ⊢
    omega

def overlap (vs ws : List Vote) :=
  (vs.map Vote.signer).filter (fun k => (ws.map Vote.signer).contains k)

theorem overlap_bound {ws : List Vote} (ok : Good door p)
    (lv : BridgeWitness.Unique vs) (rv : BridgeWitness.Unique ws)
    (l : ∀ x ∈ vs, Eligible (env a p) x) (r : ∀ x ∈ ws, Eligible (env a p) x) :
    total (env a p) vs + total (env a p) ws ≤
      SignerPolicy.weight p.entries + mass (env a p) (overlap vs ws) := by
  let left := vs.map Vote.signer
  let right := ws.map Vote.signer
  let rem := left.filter fun k => !(right.contains k)
  have ne : (rem ++ right).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨List.Nodup.sublist List.filter_sublist lv,rv,?_⟩
    intro i mem j mem' eq
    have h : i ∉ right := by simpa using (List.mem_filter.mp mem).2
    exact h (eq.symm ▸ mem')
  have sub : rem ++ right ⊆ p.entries.map Entry.id := by
    intro k mem
    rcases List.mem_append.mp mem with mem|mem
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
      exact listed (l v hit)
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
    exact listed (r v hit)
  have cap := mono ne sub (env a p)
  rw [split,all_weight ok] at cap
  have partition : mass (env a p) left =
      mass (env a p) (overlap vs ws) + mass (env a p) rem := by
    change mass (env a p) left = mass (env a p) (left.filter fun k => right.contains k) +
      mass (env a p) (left.filter fun k => !right.contains k)
    clear cap sub ne
    induction left with
    | nil => simp [mass]
    | cons i us ih =>
      cases hit : right.contains i <;> simp only [mass,List.filter_cons,hit,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,List.map_cons,List.sum_cons] at ih ⊢ <;> omega
  rw [← mass_total,← mass_total (env a p) ws]
  change mass (env a p) left + mass (env a p) right ≤ _
  omega

theorem shared_quorum {ws : List Vote} {ls rs : List Nat} (ok : Good door p)
    (lv : BridgeWitness.Unique vs) (rv : BridgeWitness.Unique ws)
    (l : ∀ x ∈ vs, Eligible (env a p) x) (r : ∀ x ∈ ws, Eligible (env a p) x)
    (lh : BridgeWitness.Quorum (env a p) vs ls)
    (rh : BridgeWitness.Quorum (env a p) ws rs) :
    2 * p.quorum.toNat ≤ SignerPolicy.weight p.entries + mass (env a p) (overlap vs ws) := by
  have left : p.quorum.toNat ≤ total (env a p) vs := Nat.le_trans lh.1 (Nat.mod_le _ _)
  have right : p.quorum.toNat ≤ total (env a p) ws := Nat.le_trans rh.1 (Nat.mod_le _ _)
  have joined := overlap_bound ok lv rv l r
  omega

theorem shared_signer {ws : List Vote} {ls rs bad : List Nat} (ok : Good door p)
    (lv : BridgeWitness.Unique vs) (rv : BridgeWitness.Unique ws)
    (l : ∀ x ∈ vs, Eligible (env a p) x) (r : ∀ x ∈ ws, Eligible (env a p) x)
    (lh : BridgeWitness.Quorum (env a p) vs ls)
    (rh : BridgeWitness.Quorum (env a p) ws rs)
    (margin : SignerPolicy.weight p.entries + mass (env a p) bad < 2 * p.quorum.toNat) :
    ∃ i ∈ vs.map Vote.signer, i ∈ ws.map Vote.signer ∧ i ∉ bad := by
  have joint := shared_quorum ok lv rv l r lh rh
  apply Classical.byContradiction
  intro no
  have sub : overlap vs ws ⊆ bad := by
    intro i mem
    have h := List.mem_filter.mp mem
    exact Classical.byContradiction (fun miss => no ⟨i,h.1,by simpa using h.2,miss⟩)
  have lim : mass (env a p) (overlap vs ws) ≤ mass (env a p) bad :=
    mono (List.Nodup.sublist List.filter_sublist lv) sub (env a p)
  omega

end XRPL.BridgeSigners
