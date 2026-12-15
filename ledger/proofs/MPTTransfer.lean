import MPTHolders

/-! The 16-bit holder counts, per-issuance conditions and global rule gate. -/
namespace XRPL.MPTTransfer
open MPTIndex
open MPTHolders
open FreezeLines (ID)

abbrev Count := BitVec 16
def count (f : ID → Bool) (xs : List ID) :=
  xs.foldl (fun (k : Count) a => if f a then k + 1 else k) 0

theorem running (f : ID → Bool) (xs : List ID) (k : Count) :
    xs.foldl (fun (n : Count) a => if f a then n + 1 else n) k =
      k + BitVec.ofNat 16 (xs.filter f).length := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases h : f x <;> simp [h,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm]

def Seen (f : ID → Bool) (xs : List ID) := (xs.filter f).length % 65536 ≠ 0

theorem count_iff (f : ID → Bool) (xs : List ID) : (count f xs != 0) = true ↔ Seen f xs := by
  rw [count,running]
  have same (x : Count) : x = 0#16 ↔ x.toNat = 0 := ⟨fun e => by rw [e]; rfl,fun h => by apply BitVec.eq_of_toNat_eq; exact h⟩
  simp [Seen,same]

theorem seen_iff {f : ID → Bool} {xs : List ID} (bound : xs.length < 65536) :
    Seen f xs ↔ ∃ a ∈ xs, f a = true := by
  have h := Nat.lt_of_le_of_lt (List.length_filter_le f xs) bound
  rw [Seen,Nat.mod_eq_of_lt h]
  simp [List.filter_eq_nil_iff]

def riseAt (c : Context) (j : Issue) (a : ID) := gets (amounts c.rows (j,a))
def fallAt (c : Context) (j : Issue) (a : ID) := sends (amounts c.rows (j,a))
def moved (c : Context) (j : Issue) (a : ID) := changed (amounts c.rows (j,a))
def invalid (c : Context) (j : Issue) (s : Issuance) (a : ID) :=
  moved c j a && !safe c j a s

def trading (c : Context) (j : Issue) (s : Issuance) (xs : List ID) :=
  let out := count (fallAt c j) xs != 0
  let inc := count (riseAt c j) xs != 0
  let bad := xs.any (invalid c j s) || !(s.canTransfer || waives c j) || (dex c && !s.canTrade)
  !(bad && out && inc) && !(fixed c && c.rc != 0 && (out || inc))

def Conditions (c : Context) (j : Issue) (s : Issuance) (xs : List ID) :=
  (Seen (fallAt c j) xs → Seen (riseAt c j) xs →
    (s.canTransfer = true ∨ waives c j = true) ∧ (dex c = true → s.canTrade = true) ∧
      ∀ a ∈ xs, moved c j a = true →
        (exempt c j a = true ∨ c.env.frozen j a = false) ∧ Allowed c j a s.requireAuth) ∧
  (fixed c = true → c.rc ≠ 0 → ¬Seen (fallAt c j) xs ∧ ¬Seen (riseAt c j) xs)

variable {c : Context} {j : Issue} {s : Issuance} {xs : List ID}

theorem trade_iff : trading c j s xs = true ↔ Conditions c j s xs := by
  have logic (err can free dex' trade out inc fix fail : Bool) :
      (( !((err || !(can || free) || (dex' && !trade)) && out && inc) &&
        !(fix && fail && (out || inc))) = true) ↔
      (out = true → inc = true → (can = true ∨ free = true) ∧
        (dex' = true → trade = true) ∧ err = false) ∧
      (fix = true → fail = true → ¬out = true ∧ ¬inc = true) := by
    cases out <;> cases inc <;> cases dex' <;> cases fix <;>
      simp [and_assoc,and_left_comm,and_comm]
  have no : xs.any (invalid c j s) = false ↔ ∀ a ∈ xs, moved c j a = true →
        (exempt c j a = true ∨ c.env.frozen j a = false) ∧ Allowed c j a s.requireAuth := by
    rw [List.any_eq_false]
    simp [invalid,safe_iff]
  unfold trading Conditions
  simp only [logic,count_iff,no]
  simp only [bne_iff_ne]

def one (c : Context) (j : Issue) (xs : List ID) :=
  match c.env.lookup j with
  | none => !(xs.any (moved c j))
  | some s => trading c j s xs

def Good (c : Context) (j : Issue) (xs : List ID) :=
  match c.env.lookup j with
  | none => ∀ a ∈ xs, moved c j a = false
  | some s => Conditions c j s xs

theorem one_iff : one c j xs = true ↔ Good c j xs := by
  cases h : c.env.lookup j <;> simp [one,Good,h,List.any_eq_false,trade_iff]

def check (c : Context) : Bool :=
  if c.tx == 31 then true
  else if fixed c && c.rc != 0 && c.rows.any removed then !enforce c
  else ((issues c.rows).all fun k => one c k (accounts c.rows k)) || !enforce c

def Valid (c : Context) :=
  c.tx ≠ 31 → enforce c = true →
    (fixed c = true → c.rc ≠ 0 → ∀ k, last (deleted k) c.rows = none) ∧
    ∀ k ∈ issues c.rows, Good c k (accounts c.rows k)

theorem check_iff : check c = true ↔ Valid c := by
  unfold check Valid
  rw [← empty_deleted]
  by_cases t : c.tx = 31
  · simp [t]
  cases h : enforce c <;> cases e : fixed c <;> by_cases z : c.rc = 0 <;>
    cases l : c.rows.any removed <;> simp [t,h,e,z,l,List.all_eq_true,one_iff]

theorem count_perm {ys : List ID} (p : xs.Perm ys) (f : ID → Bool) :
    count f xs = count f ys := by
  rw [count,count,running,running,(p.filter f).length_eq]

theorem order {ys : List ID} (p : xs.Perm ys) : one c j xs = one c j ys := by
  have any (f : ID → Bool) : xs.any f = ys.any f := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,p.mem_iff]
  cases eq : c.env.lookup j <;>
    simp only [one,eq,trading,any,count_perm p]

theorem existing (ok : check c = true) (tx : c.tx ≠ 31) (on : enforce c = true)
    {a : ID} (mem : a ∈ accounts c.rows j) (movement : moved c j a = true) :
    ∃ z, c.env.lookup j = some z ∧ Conditions c j z (accounts c.rows j) := by
  have h := (check_iff.mp ok tx on).2 j (included.mpr ⟨a,mem⟩)
  cases e : c.env.lookup j with
  | none =>
    simp only [Good,e] at h
    exact (Bool.noConfusion ((h a mem).symm.trans movement))
  | some z => exact ⟨z,rfl,by simpa only [Good,e] using h⟩

theorem no_movement (ok : check c = true) (tx : c.tx ≠ 31) (fix : fixed c = true)
    (fail : c.rc ≠ 0) (width : (accounts c.rows j).length < 65536)
    {a : ID} (mem : a ∈ accounts c.rows j) : moved c j a = false := by
  have on : enforce c = true := by simp [enforce,fix]
  cases m : moved c j a
  · rfl
  obtain ⟨_,_,_,limited⟩ := existing ok tx on mem m
  have h := limited fix fail
  rcases (changed_iff _).mp m with down|up
  · exact (h.1 ((seen_iff width).mpr ⟨a,mem,down⟩)).elim
  exact (h.2 ((seen_iff width).mpr ⟨a,mem,up⟩)).elim

theorem bilateral (ok : check c = true) (tx : c.tx ≠ 31) (on : enforce c = true)
    (width : (accounts c.rows j).length < 65536)
    (sender : ∃ a ∈ accounts c.rows j, fallAt c j a = true)
    (receiver : ∃ a ∈ accounts c.rows j, riseAt c j a = true) :
    ∃ z, c.env.lookup j = some z ∧ (z.canTransfer = true ∨ waives c j = true) ∧
      (dex c = true → z.canTrade = true) ∧
      ∀ a ∈ accounts c.rows j, moved c j a = true → safe c j a z = true := by
  obtain ⟨b,hb,m⟩ := sender
  obtain ⟨z,hit,good⟩ := existing ok tx on hb ((changed_iff _).mpr (.inl m))
  obtain ⟨a,b,d⟩ := good.1 ((seen_iff width).mpr ⟨b,hb,m⟩) ((seen_iff width).mpr receiver)
  exact ⟨z,hit,a,b,fun k mem mv => safe_iff.mpr (d k mem mv)⟩

end XRPL.MPTTransfer
