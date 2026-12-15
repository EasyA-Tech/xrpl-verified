import CommonStages

/-! SignerListSet validation on decoded fields and use by checkMultiSign. -/
namespace XRPL.SignerPolicy
open CommonStages (Early)
open Authorization (Roots Signer)

structure Entry where
  id : Nat
  weight : Fin 65536
  wallet : Option SHAMap.Digest := none

def project (x : Entry) : Authorization.Entry := ⟨x.id,x.weight⟩

structure Policy where
  quorum : BitVec 32
  entries : List Entry

structure Input where
  quorum : BitVec 32
  entries : Option (List Entry)
  namesOK : Bool := true

inductive Operation where
  | destroy
  | replace (p : Policy)

def order (x y : Entry) := decide (x.id ≤ y.id)
def sorted : List Entry → List Entry
  | [] => []
  | [x] => [x]
  | [x,y] => if order x y then [x,y] else [y,x]
  | xs => xs.mergeSort order

theorem sorted_eq (xs : List Entry) : sorted xs = xs.mergeSort order := by
  match xs with
  | [] | [_] => simp [sorted]
  | [x,y] =>
    rw [sorted,List.mergeSort]
    rw [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
    simp [List.merge]
  | _::_::_::_ => rfl

def uniqueAdjacent : List Entry → Bool
  | [] | [_] => true
  | x :: y :: ys => x.id != y.id && uniqueAdjacent (y :: ys)

def weight (xs : List Entry) : Nat := (xs.map fun x => x.weight.val).sum

def each (owner : Nat) : List Entry → Int
  | [] => 0
  | x :: xs =>
    if x.weight.val = 0 then -270 else if x.id = owner then -272 else each owner xs

def validate (owner : Nat) (p : Policy) : Int :=
  if p.entries.length < 1 ∨ 32 < p.entries.length then -299
  else if !uniqueAdjacent p.entries then -272
  else if each owner p.entries ≠ 0 then each owner p.entries
  else if p.quorum.toNat = 0 ∨ weight p.entries < p.quorum.toNat then -271
  else 0

def parse (owner : Nat) (i : Input) : Except Int Operation :=
  match i.entries with
  | none => if i.quorum.toNat = 0 then .ok .destroy else .error (-299)
  | some xs =>
    if i.quorum.toNat = 0 ∨ i.namesOK = false then .error (-299)
    else
      let p : Policy := ⟨i.quorum,sorted xs⟩
      let ret := validate owner p
      if ret = 0 then .ok (.replace p) else .error ret

def preflight (owner : Nat) (i : Input) : Int :=
  match parse owner i with
  | .ok _ => 0
  | .error e => e

def Good (owner : Nat) (p : Policy) : Prop :=
  1 ≤ p.entries.length ∧ p.entries.length ≤ 32 ∧
  p.entries.Pairwise (fun a b => a.id < b.id) ∧
  (∀ x ∈ p.entries, 0 < x.weight.val ∧ x.id ≠ owner) ∧
  0 < p.quorum.toNat ∧ p.quorum.toNat ≤ weight p.entries

theorem permutation (xs : List Entry) : (sorted xs).Perm xs := by rw [sorted_eq]; exact List.mergeSort_perm _ _

theorem nondecreasing (xs : List Entry) : (sorted xs).Pairwise (fun x y => x.id ≤ y.id) := by
  have trans (x y z : Entry) (a : order x y) (b : order y z) : order x z := by
    simp [order] at *
    omega
  have total (x y : Entry) : order x y || order y x := by
    simp [order]; omega
  rw [sorted_eq]
  exact List.Pairwise.imp (fun {_ _} h => of_decide_eq_true h)
    (List.sorted_mergeSort trans total xs)

theorem adjacent_iff (xs : List Entry) (ordered : xs.Pairwise (fun x y => x.id ≤ y.id)) :
    uniqueAdjacent xs = true ↔ xs.Pairwise (fun x y => x.id < y.id) := by
  induction xs with
  | nil => simp [uniqueAdjacent]
  | cons x xs ih =>
    cases xs with
    | nil => simp [uniqueAdjacent]
    | cons y ys =>
      obtain ⟨xy,rest⟩ := List.pairwise_cons.mp ordered
      rw [uniqueAdjacent,Bool.and_eq_true,bne_iff_ne,ih rest]
      conv => rhs; rw [List.pairwise_cons]
      constructor
      · rintro ⟨ne,sortedTail⟩
        have lt := Nat.lt_of_le_of_ne (xy y (.head _)) ne
        refine ⟨?_,sortedTail⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq|after
        · exact eq.symm ▸ lt
        exact Nat.lt_of_le_of_lt (Nat.le_of_lt lt) ((List.pairwise_cons.mp sortedTail).1 z after)
      · exact fun h => ⟨Nat.ne_of_lt (h.1 y (.head _)),h.2⟩

theorem each_iff (owner : Nat) (xs : List Entry) : each owner xs = 0 ↔
    ∀ x ∈ xs, 0 < x.weight.val ∧ x.id ≠ owner := by
  induction xs with
  | nil => simp [each]
  | cons x xs ih => simp [each,CommonStages.ite_eq_iff,ih,Nat.pos_iff_ne_zero,and_assoc]

theorem validate_iff {owner : Nat} {p : Policy}
    (ordered : p.entries.Pairwise (fun x y => x.id ≤ y.id)) :
    validate owner p = 0 ↔ Good owner p := by
  have ne : p.entries ≠ [] ↔ 1 ≤ p.entries.length := by cases p.entries <;> simp
  simp [validate,CommonStages.ite_eq_iff,Good,adjacent_iff _ ordered,ne,and_assoc]
  rw [each_iff]
  simp [Nat.pos_iff_ne_zero]


variable {owner : Nat} {i : Input} {p : Policy}

theorem destroy_iff : parse owner i = .ok .destroy ↔ i.quorum.toNat = 0 ∧ i.entries = none := by
  cases h : i.entries <;> simp [parse,h,CommonStages.ite_eq_iff]

theorem replace_iff : parse owner i = .ok (.replace p) ↔
    (∃ xs, i.entries = some xs ∧ p = ⟨i.quorum,sorted xs⟩) ∧
    i.namesOK = true ∧ Good owner p := by
  cases h : i.entries with
  | none => simp [parse,h,CommonStages.ite_eq_iff]
  | some xs =>
    have v := validate_iff (owner := owner) (p := ⟨i.quorum,sorted xs⟩) (nondecreasing xs)
    simp [parse,h,CommonStages.ite_eq_iff,v]
    constructor
    · rintro ⟨⟨_,ok⟩,good,eq⟩
      subst p
      exact ⟨rfl,ok,good⟩
    · rintro ⟨rfl,ok,good⟩
      exact ⟨⟨Nat.ne_of_gt good.2.2.2.2.1,ok⟩,good,rfl⟩

theorem parsed : preflight owner i = 0 ↔ ∃ op, parse owner i = .ok op := by
  cases h : parse owner i with
  | ok op => simp [preflight,h]
  | error e =>
    have ne : e ≠ 0 := by
      cases hv : i.entries <;> simp [parse,hv,CommonStages.ite_eq_iff] at h
      all_goals omega
    simp [preflight,h,ne]

theorem perm_weight {xs ys : List Entry} (h : xs.Perm ys) : weight xs = weight ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa [weight] using ih
  | swap => simp [weight]; omega
  | trans _ _ a b => exact a.trans b

theorem preserved (ok : parse owner i = .ok (.replace p)) :
    ∃ xs, i.entries = some xs ∧ p.entries.Perm xs ∧
      (p.entries.map Entry.id).Nodup ∧ weight p.entries = weight xs := by
  obtain ⟨⟨xs,hx,rfl⟩,_,good⟩ := replace_iff.mp ok
  have perm := permutation xs
  exact ⟨xs,hx,perm,List.pairwise_map.mpr
    (List.Pairwise.imp (fun {_ _} lt => Nat.ne_of_lt lt) good.2.2.1),
    perm_weight perm⟩

theorem weight_bound (xs : List Entry) : weight xs ≤ xs.length * 65535 := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have h := x.weight.isLt
    simp [weight] at ih ⊢
    omega

theorem sum_exact (good : Good owner p) : weight p.entries ≤ 2097120 ∧
    (BitVec.ofNat 64 (weight p.entries)).toNat = weight p.entries := by
  have hi := weight_bound p.entries
  have len := good.2.1
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,rfl⟩

theorem strict (good : Good owner p) :
    Authorization.Sorted (p.entries.map project) := List.pairwise_map.mpr good.2.2.1

/-- A failed walk distinguishes a disabled master at the first matched
    invalid signer from absent entries and wrong regular keys. -/
def disabledFirst (roots : Roots) (entries : List Authorization.Entry) : List Signer → Bool
  | [] => false
  | s :: rest =>
    if (Authorization.lookup s.id entries).isNone then false
    else if !Authorization.keyOK roots s then s.key == s.id
    else disabledFirst roots entries rest

def checkMulti (roots : Roots) (list : Option Policy) (ss : List Signer) : Early :=
  match list with
  | none => .notMultiSigning
  | some cfg =>
    match Authorization.walk32 roots (cfg.entries.map project) 0 ss with
    | none => if disabledFirst roots (cfg.entries.map project) ss then .masterDisabled else .badSignature
    | some w => if w.toNat < cfg.quorum.toNat then .badQuorum else .success

/-- Shape and verified signer order are established before ledger checks. -/
def Verified (owner : Nat) (ss : List Signer) : Prop :=
  1 ≤ ss.length ∧ ss.length ≤ 32 ∧ Authorization.checkOrder owner 0 ss = true

theorem authorize_iff (roots : Roots) (ss : List Signer) (shape : Verified owner ss) :
    checkMulti roots (some p) ss = .success ↔
      Authorization.approve32 owner p.quorum roots (p.entries.map project) ss = true := by
  unfold Verified at shape
  unfold Authorization.approve32
  rw [if_pos shape]
  simp only [checkMulti]
  cases Authorization.walk32 roots (p.entries.map project) 0 ss <;>
    simp [CommonStages.ite_eq_iff]



theorem use_installed (ok : parse owner i = .ok (.replace p)) (roots : Roots)
    (ss : List Signer) (shape : Verified owner ss) :
    checkMulti roots (some p) ss = .success ↔
      (∀ s ∈ ss, Authorization.Valid roots (p.entries.map project) s) ∧
      p.quorum.toNat ≤ Authorization.total (p.entries.map project) ss := by
  have ordered := strict (replace_iff.mp ok).2.2
  obtain ⟨ord,all⟩ := (Authorization.order_iff ..).mp shape.2.2
  rw [authorize_iff roots ss shape,Authorization.approve32_iff _ _ _ _ _ ordered]
  simp only [shape.1,shape.2.1,ord,true_and]
  exact ⟨fun h => h.2, fun h => ⟨all,h⟩⟩

def ownKey (x : Entry) : Signer := ⟨x.id,x.id,true⟩

theorem full_weight {xs : List Entry} (ord : xs.Pairwise (fun x y => x.id < y.id)) :
    Authorization.walk (fun _ => none) (xs.map project) (xs.map ownKey) = some (weight xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp ord
    have drop :
        Authorization.walk (fun _ => none) (project a :: xs.map project) (xs.map ownKey) =
        Authorization.walk (fun _ => none) (xs.map project) (xs.map ownKey) := by
      cases xs with
      | nil => rfl
      | cons b rest =>
        have head : (project a).id < (ownKey b).id := lt b (.head _)
        rw [List.map_cons,List.map_cons,Authorization.walk]
        conv => rhs; rw [Authorization.walk]
        simp [Authorization.seek,head]
    rw [List.map_cons,List.map_cons,Authorization.walk]
    have self : Authorization.seek (ownKey a).id (project a :: xs.map project) =
        project a :: xs.map project := by simp [Authorization.seek,ownKey,project]
    have auth : Authorization.keyOK (fun _ => none) (ownKey a) = true := by
      simp [Authorization.keyOK,ownKey]
    rw [self]
    simp only [auth,drop,ih ord]
    simp [weight,ownKey,project]

/-- The numeric quorum of a new list is reachable in an idealized model
    with every signer ID positive and every signer a verified phantom. -/
theorem full_approval (ok : parse owner i = .ok (.replace p))
    (positive : ∀ e ∈ p.entries, 0 < e.id) :
    Authorization.approve32 owner p.quorum (fun _ => none)
      (p.entries.map project) (p.entries.map ownKey) = true := by
  have good := (replace_iff.mp ok).2.2
  have shape : Verified owner (p.entries.map ownKey) := by
    refine ⟨by simpa using good.1,by simpa using good.2.1,?_⟩
    apply (Authorization.order_iff ..).mpr
    refine ⟨List.pairwise_map.mpr good.2.2.1,?_⟩
    intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    exact ⟨(good.2.2.2.1 x hx).2,positive x hx,rfl⟩
  unfold Verified at shape
  rw [Authorization.approve32_eq,Authorization.approve,if_pos shape,full_weight good.2.2.1]
  exact decide_eq_true good.2.2.2.2.2

#print axioms replace_iff
#print axioms preserved
#print axioms use_installed
#print axioms full_approval


end XRPL.SignerPolicy
