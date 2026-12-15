import Std

/-! Bridge signer authorization and the two attestation modes.
    The signer account identifies a slot. A reward account need not be unique.
    Keys are represented by their derived account, amounts by equality-preserving
    projections. Ledger rows have no sending account or claim number. -/
namespace XRPL.BridgeWitness

structure Account where
  disabled : Bool
  regular : Option Nat
  deriving DecidableEq, Repr

structure Env where
  quorum : Nat
  weight : Nat → Option Nat
  account : Nat → Option Account

structure Fields where
  amount : Int
  locking : Bool
  dst : Option Nat
  createReward : Option Int := none
  asset : Nat := 0
  rewardAsset : Nat := 0
  deriving DecidableEq, Repr

structure Vote where
  signer : Nat
  key : Nat
  reward : Nat
  fields : Fields
  deriving DecidableEq, Repr

structure Result where
  votes : List Vote
  rewards : Option (List Nat)
  changed : Bool
  deriving DecidableEq, Repr

def keyOK (account : Option Account) (signer key : Nat) : Bool :=
  match account with
  | none => key == signer
  | some r => if key = signer then !r.disabled else r.regular == some key

def keyCode (e : Env) (a : Vote) : Int :=
  if (e.weight a.signer).isNone then 139
  else if keyOK (e.account a.signer) a.signer a.key then 0 else 185

def allowed (e : Env) (a : Vote) : Bool := keyCode e a == 0

def clean (e : Env) (xs : List Vote) := xs.filter (allowed e)

inductive Match where
  | mismatch | exceptDst | exactMatch
  deriving DecidableEq, Repr

def pool (a : Fields) : Option (Int × Nat) :=
  a.createReward.map fun amount => (amount,a.rewardAsset)

def compareFields (a b : Fields) : Match :=
  if a.amount ≠ b.amount ∨ a.asset ≠ b.asset ∨ pool a ≠ pool b ∨ a.locking ≠ b.locking then
    .mismatch
  else if a.dst ≠ b.dst then .exceptDst else .exactMatch

def matchesFields (strict : Bool) (target : Fields) (a : Vote) : Bool :=
  match compareFields a.fields target with
  | .mismatch => false
  | .exceptDst => !strict
  | .exactMatch => true

def selected (strict : Bool) (target : Fields) (xs : List Vote) :=
  xs.filter (matchesFields strict target)

def credit (e : Env) (a : Vote) : Nat := (e.weight a.signer).getD 0

def total (e : Env) (xs : List Vote) := (xs.map (credit e)).sum

def payout (e : Env) (xs : List Vote) : Option (List Nat) :=
  if e.quorum ≤ total e xs % 2^32 then some (xs.map Vote.reward) else none

def put (a : Vote) : List Vote → List Vote
  | [] => [a]
  | x :: xs => if x.signer = a.signer then a :: xs else x :: put a xs

def insert (e : Env) (xs : List Vote) (a : Vote) :=
  if allowed e a then put a xs else xs

def reconcile (e : Env) (xs : List Vote) (first : Vote) (rest : List Vote) : Result :=
  let ys := clean e ((first :: rest).foldl (insert e) xs)
  ⟨ys,payout e (selected true first.fields ys),(first :: rest).any (allowed e)⟩

def add (e : Env) (xs : List Vote) (a : Vote) : Result := reconcile e xs a []

def manual (amount : Int) (locking : Bool) (asset : Nat := 0) : Fields :=
  {amount,locking,dst := none,asset}

def claim (e : Env) (xs : List Vote) (amount : Int) (locking : Bool)
    (asset : Nat := 0) : Option (List Nat) :=
  payout e (selected false (manual amount locking asset) (clean e xs))

def Unique (xs : List Vote) := (xs.map Vote.signer).Nodup

def Bounded (e : Env) := ∀ s w, e.weight s = some w → w < 2^16

def Eligible (e : Env) (a : Vote) : Prop :=
  (∃ w, e.weight a.signer = some w) ∧
    match e.account a.signer with
    | none => a.key = a.signer
    | some r => (a.key = a.signer ∧ r.disabled = false) ∨
        (a.key ≠ a.signer ∧ r.regular = some a.key)

def Quorum (e : Env) (xs : List Vote) (rs : List Nat) : Prop :=
  e.quorum ≤ total e xs % 2^32 ∧ rs = xs.map Vote.reward


variable {e : Env} {a b : Vote} {xs ys : List Vote} {rs : List Nat}
  {amount : Int} {locking : Bool} {asset : Nat}

theorem key_iff : keyCode e a = 0 ↔ Eligible e a := by
  unfold keyCode Eligible
  cases w : e.weight a.signer with
  | none => simp
  | some weight =>
    cases g : e.account a.signer with
    | none => simp [keyOK]
    | some r => by_cases h : a.key = a.signer <;> simp [keyOK,h]

theorem allowed_iff : allowed e a = true ↔ Eligible e a := by
  simp only [allowed,beq_iff_eq,key_iff]

theorem add_changed : (add e xs a).changed = true ↔ keyCode e a = 0 := by
  simp [add,reconcile,allowed]

theorem payout_iff : payout e xs = some rs ↔ Quorum e xs rs := by
  unfold payout Quorum
  split <;> rename_i h <;> simp [h,eq_comm]

theorem add_iff : (add e xs a).rewards = some rs ↔
    Quorum e (selected true a.fields (add e xs a).votes) rs :=
  payout_iff

theorem claim_iff : claim e xs amount locking asset = some rs ↔
    Quorum e (selected false (manual amount locking asset) (clean e xs)) rs :=
  payout_iff

theorem no_permission : keyCode e a = 139 ↔ e.weight a.signer = none := by
  unfold keyCode
  cases e.weight a.signer <;> simp
  split <;> decide

theorem wrong_key : keyCode e a = 185 ↔
    (∃ w, e.weight a.signer = some w) ∧ keyOK (e.account a.signer) a.signer a.key = false := by
  unfold keyCode
  cases e.weight a.signer <;> simp

theorem listed (h : Eligible e a) : ∃ w, e.weight a.signer = some w := h.1

theorem clean_mem : a ∈ clean e xs ↔ a ∈ xs ∧ Eligible e a := by
  simp [clean,allowed_iff]

theorem clean_sub (e : Env) (xs : List Vote) : (clean e xs).Sublist xs :=
  List.filter_sublist

theorem clean_twice (e : Env) (xs : List Vote) : clean e (clean e xs) = clean e xs := by
  simp [clean,List.filter_filter]

theorem put_order (a : Vote) (xs : List Vote) :
    (put a xs).map Vote.signer =
      if a.signer ∈ xs.map Vote.signer then xs.map Vote.signer else xs.map Vote.signer ++ [a.signer] := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    by_cases h : x.signer = a.signer
    · simp [put,h]
    simp [put,h,Ne.symm h,ih]
    split <;> rfl

theorem put_index (a x : Vote) (pre tail : List Vote)
    (h : a.signer ∉ pre.map Vote.signer) (eq : x.signer = a.signer) :
    put a (pre ++ x :: tail) = pre ++ a :: tail := by
  induction pre with
  | nil => simp [put,eq]
  | cons y pre ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [put,Ne.symm h.1,ih h.2]

theorem put_end (a : Vote) (absent : a.signer ∉ xs.map Vote.signer) :
    put a xs = xs ++ [a] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simp [put,Ne.symm absent.1,ih absent.2]

theorem put_unique (a : Vote) (h : Unique xs) : Unique (put a xs) := by
  unfold Unique at *
  rw [put_order]
  split
  · exact h
  rename_i abs
  exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨abs,h⟩)

theorem clean_unique (e : Env) (h : Unique xs) : Unique (clean e xs) :=
  List.Nodup.sublist ((clean_sub e xs).map Vote.signer) h

theorem fold_unique (e : Env) (news : List Vote) (h : Unique xs) :
    Unique (news.foldl (insert e) xs) := by
  induction news generalizing xs with
  | nil => exact h
  | cons a news ih =>
    apply ih
    unfold insert
    split
    · exact put_unique a h
    exact h

theorem reconciled_unique (e : Env) (a : Vote) (rest : List Vote) (h : Unique xs) :
    Unique (reconcile e xs a rest).votes :=
  clean_unique e (fold_unique e (a::rest) h)

theorem add_unique (e : Env) (a : Vote) (h : Unique xs) : Unique (add e xs a).votes :=
  reconciled_unique e a [] h

theorem put_self (a : Vote) (xs : List Vote) : a ∈ put a xs := by
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    rw [put]
    split
    · exact .head _
    exact List.mem_cons_of_mem _ ih

theorem put_other (h : b.signer ≠ a.signer) : b ∈ put a xs ↔ b ∈ xs := by
  have ne : b ≠ a := fun eq => h (congrArg Vote.signer eq)
  induction xs with
  | nil => simp [put,ne]
  | cons x xs ih =>
    rw [put]
    split
    · rename_i eq
      have nb : b ≠ x := fun g => h ((congrArg Vote.signer g).trans eq)
      simp [ne,nb]
    simp [ih]

theorem only_one (h : Unique xs) (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : a.signer = b.signer) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [Unique,List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl|ta <;> rcases List.mem_cons.mp hb with rfl|tb
    · rfl
    · exact False.elim (h.1 (eq.symm ▸ List.mem_map_of_mem tb))
    · exact False.elim (h.1 (eq ▸ List.mem_map_of_mem ta))
    exact ih h.2 ta tb

theorem add_votes (ok : keyCode e a = 0) : (add e xs a).votes = clean e (put a xs) := by
  simp [add,reconcile,insert,allowed,ok]

theorem add_skipped (bad : keyCode e a ≠ 0) :
    (add e xs a).votes = clean e xs ∧ (add e xs a).changed = false := by
  simp [add,reconcile,insert,allowed,bad]

theorem add_mem (ok : keyCode e a = 0) : a ∈ (add e xs a).votes := by
  rw [add_votes ok,clean_mem]
  exact ⟨put_self _ _,key_iff.mp ok⟩

theorem replace (ok : keyCode e a = 0) (h : Unique xs) :
    b ∈ (add e xs a).votes ↔
      b = a ∨ (b.signer ≠ a.signer ∧ b ∈ xs ∧ Eligible e b) := by
  by_cases eq : b.signer = a.signer
  · constructor
    · exact fun mem => .inl (only_one (add_unique _ _ h) mem (add_mem ok) eq)
    rintro (rfl|⟨no,_⟩)
    · exact add_mem ok
    exact False.elim (no eq)
  have ne : b ≠ a := fun g => eq (congrArg Vote.signer g)
  rw [add_votes ok,clean_mem,put_other eq]
  simp [ne,eq]

theorem put_repeat (a : Vote) (xs : List Vote) : put a (put a xs) = put a xs := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    by_cases h : x.signer = a.signer <;> simp [put,h,ih]

theorem repeat_present (h : Unique xs) (mem : a ∈ xs) : put a xs = xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|ta
    · simp [put]
    rw [Unique,List.map_cons,List.nodup_cons] at h
    have ne : x.signer ≠ a.signer := fun eq => h.1 (eq.symm ▸ List.mem_map_of_mem ta)
    simp [put,ne,ih h.2 ta]

theorem repeat_changed (ok : keyCode e a = 0) (h : Unique xs) (mem : a ∈ xs)
    (valid : ∀ x ∈ xs, Eligible e x) :
    (add e xs a).votes = xs ∧ (add e xs a).changed = true := by
  refine ⟨?_,add_changed.mpr ok⟩
  rw [add_votes ok,repeat_present h mem,clean]
  exact List.filter_eq_self.mpr fun x hx => allowed_iff.mpr (valid x hx)

variable {f : Fields} {strict : Bool}

theorem matches_iff : matchesFields strict f a = true ↔
    a.fields.amount = f.amount ∧ a.fields.asset = f.asset ∧ pool a.fields = pool f ∧
    a.fields.locking = f.locking ∧ (strict = true → a.fields.dst = f.dst) := by
  by_cases h : a.fields.amount ≠ f.amount ∨ a.fields.asset ≠ f.asset ∨
      pool a.fields ≠ pool f ∨ a.fields.locking ≠ f.locking
  · rw [matchesFields,compareFields,if_pos h]
    rcases h with h|h|h|h <;> simp [h]
  rw [matchesFields,compareFields,if_neg h]
  simp [not_or] at h
  by_cases hd : a.fields.dst = f.dst <;> cases strict <;> simp [h,hd]

theorem manual_match : matchesFields false (manual amount locking asset) a = true ↔
    a.fields.amount = amount ∧ a.fields.asset = asset ∧ a.fields.createReward = none ∧
    a.fields.locking = locking := by
  simp [matches_iff,manual,pool]

theorem strict_match : matchesFields true f a = true ↔
    a.fields.amount = f.amount ∧ a.fields.asset = f.asset ∧ pool a.fields = pool f ∧
    a.fields.locking = f.locking ∧ a.fields.dst = f.dst := by
  simp [matches_iff]

theorem selected_mem : a ∈ selected strict f xs ↔
    a ∈ xs ∧ matchesFields strict f a = true := by simp [selected]

theorem selected_sub (strict : Bool) (f : Fields) (xs : List Vote) :
    (selected strict f xs).Sublist xs := List.filter_sublist

theorem selected_unique (strict : Bool) (f : Fields) (h : Unique xs) :
    Unique (selected strict f xs) := List.Nodup.sublist ((selected_sub strict f xs).map _) h

theorem selected_add (ok : keyCode e a = 0) :
    a ∈ selected true a.fields (add e xs a).votes :=
  selected_mem.mpr ⟨add_mem ok,strict_match.mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem fresh_reward (ok : keyCode e a = 0) (pay : (add e xs a).rewards = some rs) :
    a.reward ∈ rs := by
  rw [(add_iff.mp pay).2]
  exact List.mem_map_of_mem (selected_add ok)

theorem recipients (pay : payout e (selected strict f (clean e xs)) = some rs) {r : Nat} :
    r ∈ rs ↔ ∃ a ∈ xs, Eligible e a ∧ matchesFields strict f a = true ∧ a.reward = r := by
  rw [(payout_iff.mp pay).2,List.mem_map]
  simp only [selected_mem,clean_mem,and_assoc]

theorem clean_add (e : Env) (a : Vote) (xs : List Vote) :
    clean e (add e xs a).votes = (add e xs a).votes :=
  clean_twice _ _

theorem add_valid (mem : b ∈ (add e xs a).votes) : Eligible e b :=
  (clean_mem.mp (show b ∈ clean e (add e xs a).votes by rw [clean_add]; exact mem)).2

theorem add_selected (ok : keyCode e a = 0) (h : Unique xs) :
    b ∈ selected true a.fields (add e xs a).votes ↔
      b = a ∨ (b.signer ≠ a.signer ∧ b ∈ xs ∧ Eligible e b ∧ matchesFields true a.fields b = true) := by
  rw [selected_mem,replace ok h]
  constructor
  · rintro ⟨eq|⟨ne,mem,v⟩,m⟩
    · exact .inl eq
    exact .inr ⟨ne,mem,v,m⟩
  rintro (rfl|⟨ne,mem,v,m⟩)
  · exact ⟨.inl rfl,strict_match.mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  exact ⟨.inr ⟨ne,mem,v⟩,m⟩

theorem put_length (a : Vote) (xs : List Vote) : (put a xs).length ≤ xs.length + 1 := by
  have h := congrArg List.length (put_order a xs)
  split at h <;> simp at h <;> omega

theorem add_length (e : Env) (a : Vote) (xs : List Vote) :
    (add e xs a).votes.length ≤ xs.length + 1 := by
  by_cases ok : keyCode e a = 0
  · rw [add_votes ok]
    exact Nat.le_trans (clean_sub _ _).length_le (put_length _ _)
  rw [(add_skipped ok).1]
  exact Nat.le.step (clean_sub _ _).length_le

theorem credit_bound (h : Bounded e) (a : Vote) : credit e a < 2^16 := by
  unfold credit
  cases eq : e.weight a.signer with
  | none => decide
  | some w => exact h _ _ eq

theorem total_bound (h : Bounded e) (xs : List Vote) : total e xs ≤ xs.length * 65535 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have hb := credit_bound h a
    rw [show total e (a::xs) = credit e a + total e xs from rfl,List.length_cons]
    omega

theorem width (h : Bounded e) (len : xs.length ≤ 257) : total e xs < 2^32 := by
  have hb := total_bound h xs
  omega

/-- Per-iteration uint32 arithmetic agrees with final modular reduction. -/
def tally32 (e : Env) (xs : List Vote) (start : Nat) :=
  xs.foldl (fun n a => (n + credit e a) % 2^32) start

theorem tally32_eq (e : Env) (xs : List Vote) (start : Nat) (h : start < 2^32) :
    tally32 e xs start = (start + total e xs) % 2^32 := by
  induction xs generalizing start with
  | nil => simp [tally32,total,Nat.mod_eq_of_lt h]
  | cons a xs ih =>
    change tally32 e xs ((start + credit e a) % 2^32) = _
    rw [ih _ (Nat.mod_lt _ (by decide)),Nat.mod_add_mod,
      show total e (a::xs) = credit e a + total e xs from rfl,Nat.add_assoc]

theorem payout_machine (e : Env) (xs : List Vote) :
    payout e xs = if e.quorum ≤ tally32 e xs 0 then some (xs.map Vote.reward) else none := by
  simp [payout,tally32_eq _ _ 0 (by decide)]

theorem quorum_exact (h : Bounded e) (len : xs.length ≤ 257) :
    Quorum e xs rs ↔ e.quorum ≤ total e xs ∧ rs = xs.map Vote.reward := by
  simp [Quorum,Nat.mod_eq_of_lt (width h len)]

theorem add_exact (h : Bounded e) (len : xs.length ≤ 256) :
    let voters := selected true a.fields (add e xs a).votes
    (add e xs a).rewards = some rs ↔ e.quorum ≤ total e voters ∧ rs = voters.map Vote.reward := by
  refine add_iff.trans (quorum_exact h ?_)
  exact Nat.le_trans (selected_sub _ _ _).length_le (Nat.le_trans (add_length _ _ _) (Nat.succ_le_succ len))

theorem claim_exact (h : Bounded e) (len : xs.length ≤ 256) :
    let voters := selected false (manual amount locking asset) (clean e xs)
    claim e xs amount locking asset = some rs ↔
      e.quorum ≤ total e voters ∧ rs = voters.map Vote.reward := by
  refine claim_iff.trans (quorum_exact h ?_)
  exact Nat.le_trans (selected_sub _ _ _).length_le (Nat.le_trans (clean_sub _ _).length_le (Nat.le.step len))

theorem payout_none : payout e xs = none ↔ total e xs % 2^32 < e.quorum := by
  simp [payout]

theorem total_monotone (e : Env) (sub : xs.Sublist ys) : total e xs ≤ total e ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    rw [show ∀ us, total e (a::us) = credit e a + total e us from fun _ => rfl]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons₂ a _ ih => exact Nat.add_le_add_left ih (credit e a)

theorem strict_manual (ordinary : f.createReward = none) (h : matchesFields true f a = true) :
    matchesFields false (manual f.amount f.locking f.asset) a = true := by
  obtain ⟨amountEq,assetEq,rewardEq,directionEq,_⟩ := strict_match.mp h
  simp [pool,ordinary] at rewardEq
  exact manual_match.mpr ⟨amountEq,assetEq,rewardEq,directionEq⟩

theorem manual_superset (ordinary : f.createReward = none) (xs : List Vote) :
    (selected true f xs).Sublist
      (selected false (manual f.amount f.locking f.asset) xs) := by
  unfold selected
  have h := (selected_sub true f xs).filter
    (matchesFields false (manual f.amount f.locking f.asset))
  have eq : (fun a => matchesFields false (manual f.amount f.locking f.asset) a &&
      matchesFields true f a) = matchesFields true f := by
    funext a
    cases g : matchesFields true f a with
    | false => simp
    | true => simp [strict_manual ordinary g]
  unfold selected at h
  rwa [List.filter_filter,eq] at h

/-- Compare the two helper decisions on one snapshot, before any claim deletion. -/
theorem auto_manual (ordinary : a.fields.createReward = none) (h : Bounded e)
    (len : xs.length ≤ 256) (pay : (add e xs a).rewards = some rs) :
    ∃ rs', claim e (add e xs a).votes a.fields.amount a.fields.locking a.fields.asset =
      some rs' ∧ rs.Sublist rs' := by
  obtain ⟨threshold,rfl⟩ := (add_exact h len).mp pay
  let voters := selected false (manual a.fields.amount a.fields.locking a.fields.asset)
    (add e xs a).votes
  have sub := manual_superset ordinary (add e xs a).votes
  refine ⟨voters.map Vote.reward,?_,sub.map _⟩
  rw [claim,clean_add,payout_iff,quorum_exact h]
  · exact ⟨Nat.le_trans threshold (total_monotone e sub),rfl⟩
  exact Nat.le_trans (selected_sub _ _ _).length_le
    (Nat.le_trans (add_length _ _ _) (Nat.succ_le_succ len))

theorem reward_position (pay : payout e xs = some rs) (i : Nat) :
    rs[i]? = xs[i]?.map Vote.reward := by
  rw [(payout_iff.mp pay).2,List.getElem?_map]

theorem reward_count (pay : payout e xs = some rs) (r : Nat) :
    rs.count r = (xs.filter fun a => a.reward == r).length := by
  rw [(payout_iff.mp pay).2]
  clear pay
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a.reward = r <;> simp [List.count_cons,eq,ih]

end XRPL.BridgeWitness
