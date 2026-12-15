import Std

/-! AccountSet flag words, XRPLF/rippled 3.5.0. Bit positions are numbered
    from the least significant bit. The transaction and ledger words differ. -/
namespace XRPL.AccountFlags

abbrev Word := BitVec 32

structure Change where
  flags : Word := 0
  setFlag : Word := 0
  clearFlag : Word := 0
  deriving Repr, DecidableEq

def mask : Word :=
  ~~~((0xc0000000 : Word) ||| 0x10000 ||| 0x20000 ||| 0x40000 ||| 0x80000 |||
    0x100000 ||| 0x200000)

def permitted (x : Change) : Bool := x.flags &&& mask == 0

def legacy (id : Word) (f : Word) (set : Bool) : Bool :=
  if id == 1 then f.getLsbD (if set then 16 else 17)
  else if id == 2 then f.getLsbD (if set then 18 else 19)
  else if id == 3 then f.getLsbD (if set then 20 else 21)
  else false

def on_ (x : Change) (id : Word) := legacy id x.flags true || x.setFlag == id
def off (x : Change) (id : Word) := legacy id x.flags false || x.clearFlag == id

def clash (x : Change) (id : Word) := on_ x id && off x id

def conflict (x : Change) :=
  (x.setFlag != 0 && x.setFlag == x.clearFlag) || clash x 2 || clash x 1 || clash x 3

def blocker (x : Change) : Bool :=
  (x.flags &&& 0x000c0000 != 0) || [2,4,5].contains x.setFlag || [2,4,5].contains x.clearFlag

theorem mask_value : mask = 0x3fc0ffff := by decide

theorem mask_position (i : Nat) (h : i < 32) :
    mask.getLsbD i = true ↔ (i < 16 ∨ (22 ≤ i ∧ i < 30)) := by
  have checked : (List.range 32).all (fun j =>
      mask.getLsbD j == decide (j < 16 ∨ (22 ≤ j ∧ j < 30))) = true := by decide
  have eq := beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_range.mpr h))
  rw [eq,decide_eq_true_eq]

theorem permitted_iff (x : Change) :
    permitted x = true ↔ ∀ i, i < 32 → x.flags.getLsbD i = true →
      (16 ≤ i ∧ i ≤ 21) ∨ 30 ≤ i := by
  rw [permitted,beq_iff_eq]
  constructor
  · intro eq i hi onBit
    have z := congrArg (fun f : Word => f.getLsbD i) eq
    simp [onBit] at z
    have nz : ¬(i < 16 ∨ 22 ≤ i ∧ i < 30) := by
      rw [← mask_position i hi,z]
      decide
    omega
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,show (0 : Word).getLsbD i = false by simp]
    cases b : x.flags.getLsbD i
    · rfl
    have good := all i hi b
    have z : mask.getLsbD i = false := by
      rw [Bool.eq_false_iff,Ne,mask_position i hi]
      omega
    simp [z]

theorem permitted_nat (x : Change) :
    permitted x = true ↔ x.flags.toNat &&& 0x3fc0ffff = 0 := by
  rw [permitted,beq_iff_eq,BitVec.toNat_eq,BitVec.toNat_and,mask_value]
  rfl

theorem compatible (x : Change) :
    conflict x = false ↔ ∀ id : Word, id ≠ 0 → ¬(on_ x id = true ∧ off x id = true) := by
  have eq : conflict x = false ↔
      (x.setFlag ≠ 0 → x.setFlag ≠ x.clearFlag) ∧
      (¬(on_ x 2 = true ∧ off x 2 = true)) ∧
      (¬(on_ x 1 = true ∧ off x 1 = true)) ∧
      (¬(on_ x 3 = true ∧ off x 3 = true)) := by
    simp only [conflict,Bool.or_eq_false_iff,and_assoc]
    simp only [clash,Bool.eq_false_iff,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Ne]
    simp only [not_and]
  rw [eq]
  constructor
  · rintro ⟨same,two,one,three⟩ id h
    by_cases a : id = 1
    · exact a.symm ▸ one
    by_cases b : id = 2
    · exact b.symm ▸ two
    by_cases c : id = 3
    · exact c.symm ▸ three
    simp only [on_,off,legacy,beq_iff_eq,if_neg a,if_neg b,if_neg c,Bool.false_or]
    rintro ⟨p,q⟩
    exact same (p.symm ▸ h) (p.trans q.symm)
  · intro all
    refine ⟨?_,all 2 (by decide),all 1 (by decide),all 3 (by decide)⟩
    intro h e
    exact all x.setFlag h (by simp [on_,off,e])

theorem auth_word (f : Word) :
    (f &&& 0x000c0000 = 0) ↔ f.getLsbD 18 = false ∧ f.getLsbD 19 = false := by
  have bits : (List.range 32).all (fun i =>
      (0xc0000 : Word).getLsbD i == decide (i = 18 ∨ i = 19)) = true := by decide
  constructor
  · intro eq
    have a := congrArg (fun x : Word => x.getLsbD 18) eq
    have b := congrArg (fun x : Word => x.getLsbD 19) eq
    simpa [show (0xc0000 : Word).getLsbD 18 = true by decide,
      show (0xc0000 : Word).getLsbD 19 = true by decide] using And.intro a b
  · rintro ⟨a,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [BitVec.getLsbD_and,show (0 : Word).getLsbD i = false by simp,
      beq_iff_eq.mp (List.all_eq_true.mp bits i (List.mem_range.mpr h))]
    by_cases hi : i = 18 ∨ i = 19
    · rcases hi with rfl|rfl
      · rw [a]; rfl
      · rw [b]; rfl
    · simp [hi]

theorem blocker_iff (x : Change) : blocker x = true ↔
    on_ x 2 = true ∨ off x 2 = true ∨
    x.setFlag = 4 ∨ x.setFlag = 5 ∨ x.clearFlag = 4 ∨ x.clearFlag = 5 := by
  simp only [blocker,Bool.or_eq_true,bne_iff_ne,Ne,auth_word,List.contains_iff_mem]
  have deM (a b : Bool) : (¬(a = false ∧ b = false)) ↔ a = true ∨ b = true := by
    cases a <;> cases b <;> decide
  rw [deM]
  simp [on_,off,legacy,or_assoc,or_left_comm,or_comm]

def write (w : Word) (i : Nat) (b : Bool) : Word :=
  let single := BitVec.ofNat 32 (2^i)
  if b then w ||| single else w &&& ~~~single

theorem read_write (w : Word) (i j : Nat) (b : Bool) (h : j < 32) :
    (write w i b).getLsbD j = if j = i then b else w.getLsbD j := by
  have m : (BitVec.ofNat 32 (2^i)).getLsbD j = decide (j = i) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [h,eq_comm]
  unfold write
  cases b
  · rw [if_neg (by decide), BitVec.getLsbD_and, BitVec.getLsbD_not, m]
    by_cases eq : j = i <;> simp [h,eq]
  · rw [if_pos rfl,BitVec.getLsbD_or,m]
    by_cases eq : j = i <;> simp [h,eq]

/-- Two separate tests against the input SLE. -/
def guarded (x : Change) (id : Word) (initial : Bool) :=
  if off x id && initial then false
  else if on_ x id && !initial then true
  else initial

/-- A set branch followed by else-if clear. -/
def ordinary (x : Change) (id : Word) (initial : Bool) :=
  if x.setFlag == id then true else if x.clearFlag == id then false else initial

theorem guarded_iff (x : Change) (id : Word) (nz : id ≠ 0) (good : conflict x = false)
    (initial : Bool) :
    guarded x id initial = (on_ x id || (initial && !off x id)) := by
  have h := (compatible x).mp good id nz
  cases a : on_ x id <;> cases b : off x id <;> cases initial <;>
    simp_all [guarded]

def nextNoFreeze (x : Change) (w : Word) := w.getLsbD 21 || x.setFlag == 6

def nextFreeze (x : Change) (w : Word) :=
  if x.setFlag == 7 then true
  else if x.clearFlag == 7 && !nextNoFreeze x w then false
  else w.getLsbD 22

def nextLock (x : Change) (tokenEscrow : Bool) (w : Word) :=
  if tokenEscrow then ordinary x 17 (w.getLsbD 30) else w.getLsbD 30

/-- Release write order. Clearing global freeze consults the already updated
    NoFreeze value. The other guards use the original account flags. -/
def output (x : Change) (tokenEscrow : Bool) (w : Word) : Word :=
  let v := write w 18 (guarded x 2 (w.getLsbD 18))
  let v := write v 17 (guarded x 1 (w.getLsbD 17))
  let v := write v 19 (guarded x 3 (w.getLsbD 19))
  let v := write v 20 (guarded x 4 (w.getLsbD 20))
  let v := write v 23 (ordinary x 8 (w.getLsbD 23))
  let v := write v 21 (nextNoFreeze x w)
  let frozen := if x.setFlag == 7 then true
    else if x.clearFlag == 7 && !v.getLsbD 21 then false else w.getLsbD 22
  let v := write v 22 frozen
  let v := write v 24 (ordinary x 9 (w.getLsbD 24))
  let v := write v 26 (ordinary x 12 (w.getLsbD 26))
  let v := write v 27 (ordinary x 13 (w.getLsbD 27))
  let v := write v 28 (ordinary x 14 (w.getLsbD 28))
  let v := write v 29 (ordinary x 15 (w.getLsbD 29))
  let v := write v 30 (nextLock x tokenEscrow w)
  write v 31 (w.getLsbD 31 || x.setFlag == 16)

def atBit (x : Change) (tokenEscrow : Bool) (w : Word) (i : Nat) : Bool :=
  if i = 31 then w.getLsbD 31 || x.setFlag == 16
  else if i = 30 then nextLock x tokenEscrow w
  else if i = 29 then ordinary x 15 (w.getLsbD 29)
  else if i = 28 then ordinary x 14 (w.getLsbD 28)
  else if i = 27 then ordinary x 13 (w.getLsbD 27)
  else if i = 26 then ordinary x 12 (w.getLsbD 26)
  else if i = 24 then ordinary x 9 (w.getLsbD 24)
  else if i = 22 then nextFreeze x w
  else if i = 21 then nextNoFreeze x w
  else if i = 23 then ordinary x 8 (w.getLsbD 23)
  else if i = 20 then guarded x 4 (w.getLsbD 20)
  else if i = 19 then guarded x 3 (w.getLsbD 19)
  else if i = 17 then guarded x 1 (w.getLsbD 17)
  else if i = 18 then guarded x 2 (w.getLsbD 18)
  else w.getLsbD i

theorem output_bit (x : Change) (escrow : Bool) (w : Word) (i : Nat) (h : i < 32) :
    (output x escrow w).getLsbD i = atBit x escrow w i := by
  dsimp only [output]
  have f : ∀ (w : Word) (n : Nat) (b : Bool),
      (write w n b).getLsbD i = if i = n then b else w.getLsbD i :=
    fun w n b => read_write w n i b h
  simp only [f,atBit,nextFreeze]
  rw [read_write _ 21 21 _ (by decide), if_pos rfl]

theorem unchanged (x : Change) (escrow : Bool) (w : Word) (i : Nat)
    (h : i < 17 ∨ i = 25) : (output x escrow w).getLsbD i = w.getLsbD i := by
  rw [output_bit _ _ _ _ (by omega)]
  simp (disch := omega) only [atBit,if_neg]

theorem locking_gate (x : Change) (w : Word) :
    (output x false w).getLsbD 30 = w.getLsbD 30 ∧
    (output x true w).getLsbD 30 = ordinary x 17 (w.getLsbD 30) := by
  rw [output_bit _ _ _ _ (by decide),output_bit _ _ _ _ (by decide)]
  exact ⟨rfl,rfl⟩

theorem no_freeze (x : Change) (escrow : Bool) (w : Word) :
    (output x escrow w).getLsbD 21 = (w.getLsbD 21 || x.setFlag == 6) := by
  rw [output_bit _ _ _ _ (by decide)]
  rfl

theorem clawback (x : Change) (escrow : Bool) (w : Word) :
    (output x escrow w).getLsbD 31 = (w.getLsbD 31 || x.setFlag == 16) := by
  rw [output_bit _ _ _ _ (by decide)]
  rfl

theorem global (x : Change) (escrow : Bool) (w : Word) :
    (output x escrow w).getLsbD 22 = nextFreeze x w := by
  rw [output_bit _ _ _ _ (by decide)]
  rfl

theorem cannot_thaw (x : Change) (escrow : Bool) (w : Word)
    (frozen : w.getLsbD 22 = true)
    (lock : (output x escrow w).getLsbD 21 = true) :
    (output x escrow w).getLsbD 22 = true := by
  rw [global]
  rw [no_freeze] at lock
  simp only [nextFreeze,nextNoFreeze,lock,frozen]
  simp

theorem guarded_repeat (x : Change) (good : conflict x = false)
    (id : Word) (nz : id ≠ 0) (v : Bool) :
    guarded x id (guarded x id v) = guarded x id v := by
  rw [guarded_iff x id nz good,guarded_iff x id nz good]
  cases on_ x id <;> cases off x id <;> cases v <;> decide

theorem ordinary_repeat (x : Change) (id : Word) (v : Bool) :
    ordinary x id (ordinary x id v) = ordinary x id v := by
  unfold ordinary
  split <;> simp_all

theorem freeze_repeat (x : Change) (e : Bool) (w : Word) :
    nextFreeze x (output x e w) = nextFreeze x w := by
  simp only [nextFreeze,nextNoFreeze,no_freeze,global]
  simp only [Bool.or_assoc,Bool.or_self]
  repeat' first | rfl | split | contradiction

theorem lock_repeat (x : Change) (e : Bool) (w : Word) :
    nextLock x e (output x e w) = nextLock x e w := by
  cases e
  · simp only [nextLock,Bool.false_eq_true,if_false,(locking_gate x w).1]
  · simp only [nextLock,if_true,(locking_gate x w).2,ordinary_repeat]

theorem repeated (x : Change) (e : Bool) (w : Word) (good : conflict x = false) :
    output x e (output x e w) = output x e w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases outside : i < 17 ∨ i = 25
  · exact unchanged _ _ _ _ outside
  have choices : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rw [output_bit _ _ _ i bound,output_bit _ _ _ i bound]
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change guarded x 1 ((output x e w).getLsbD 17) = guarded x 1 _
    rw [output_bit _ _ _ _ (by decide)]
    exact guarded_repeat x good 1 (by decide) _
  · change guarded x 2 ((output x e w).getLsbD 18) = guarded x 2 _
    rw [output_bit _ _ _ _ (by decide)]
    exact guarded_repeat x good 2 (by decide) _
  · change guarded x 3 ((output x e w).getLsbD 19) = guarded x 3 _
    rw [output_bit _ _ _ _ (by decide)]
    exact guarded_repeat x good 3 (by decide) _
  · change guarded x 4 ((output x e w).getLsbD 20) = guarded x 4 _
    rw [output_bit _ _ _ _ (by decide)]
    exact guarded_repeat x good 4 (by decide) _
  · change nextNoFreeze x (output x e w) = nextNoFreeze x w
    simp only [nextNoFreeze,no_freeze,Bool.or_assoc,Bool.or_self]
  · exact freeze_repeat _ _ _
  · change ordinary x 8 ((output x e w).getLsbD 23) = ordinary x 8 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 8 _
  · change ordinary x 9 ((output x e w).getLsbD 24) = ordinary x 9 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 9 _
  · change ordinary x 12 ((output x e w).getLsbD 26) = ordinary x 12 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 12 _
  · change ordinary x 13 ((output x e w).getLsbD 27) = ordinary x 13 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 13 _
  · change ordinary x 14 ((output x e w).getLsbD 28) = ordinary x 14 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 14 _
  · change ordinary x 15 ((output x e w).getLsbD 29) = ordinary x 15 _
    rw [output_bit _ _ _ _ (by decide)]
    exact ordinary_repeat x 15 _
  · exact lock_repeat _ _ _
  · change ((output x e w).getLsbD 31 || x.setFlag == 16) = (w.getLsbD 31 || x.setFlag == 16)
    simp only [clawback,Bool.or_assoc,Bool.or_self]

theorem bit_test (w : Word) (i : Nat) (h : i < 32) :
    w &&& BitVec.ofNat 32 (2^i) = BitVec.ofNat 32 (2^i) ↔ w.getLsbD i = true := by
  constructor
  · intro eq
    have a := congrArg (fun v : Word => v.getLsbD i) eq
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,h,
      decide_true,Bool.and_true] at a
    simpa using a
  · intro set
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and,BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
    by_cases a : i = j
    · subst j; simp only [set,Bool.true_and]
    · simp [a]

theorem locking_frame (x : Change) (w : Word) (i : Nat) (h : i < 32) (other : i ≠ 30) :
    (output x true w).getLsbD i = (output x false w).getLsbD i := by
  rw [output_bit _ _ _ _ h,output_bit _ _ _ _ h]
  simp only [atBit,if_neg other]

theorem locking_change (x : Change) (w : Word) :
    output x true w ≠ output x false w ↔
    (x.setFlag = 17 ∧ w.getLsbD 30 = false) ∨
    (x.setFlag ≠ 17 ∧ x.clearFlag = 17 ∧ w.getLsbD 30 = true) := by
  have eq : output x true w = output x false w ↔ ordinary x 17 (w.getLsbD 30) = w.getLsbD 30 := by
    constructor
    · intro same
      rw [← (locking_gate x w).2,same,(locking_gate x w).1]
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases j : i = 30
      · subst i
        rw [(locking_gate x w).2,(locking_gate x w).1,h]
      · exact locking_frame x w i hi j
  rw [Ne,eq]
  simp only [ordinary,beq_iff_eq]
  by_cases s : x.setFlag = 17 <;> by_cases c : x.clearFlag = 17 <;>
    cases w.getLsbD 30 <;> simp only [Ne,s,c] <;> decide

end XRPL.AccountFlags
