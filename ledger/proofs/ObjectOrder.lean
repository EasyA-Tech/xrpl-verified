import FormatCheck

/-! Single STObject token stream after classification and value decoding.
    The structural scan and the sorted duplicate pass are distinct.
    The input suffix after a nested end marker is left unexamined. -/
namespace XRPL.ObjectOrder

open Template (Field Slot)

inductive Token where
  | field (f : Field)
  | endObject
  | endArray
  | unknown
  deriving Repr, DecidableEq, BEq

inductive Failure where
  | topMarker
  | arrayMarker
  | unknown
  | nonCanonical
  | missingMarker
  | duplicate
  deriving Repr, DecidableEq, BEq

abbrev Parsed := List Field × List Token

def follows (strict : Bool) (prev : Option Nat) (k : Nat) : Bool :=
  match prev with
  | none => true
  | some j => !strict || decide (j < k)

def prepend (f : Field) : Except Failure Parsed → Except Failure Parsed
  | .ok (fs,ts) => .ok (f::fs,ts)
  | .error e => .error e

/-- At this level an ordinary field includes its complete decoded payload. -/
def walk (nested strict : Bool) (prev : Option Nat) : List Token → Except Failure Parsed
  | [] => if nested then .error .missingMarker else .ok ([],[])
  | .endObject::ts => if nested then .ok ([],ts) else .error .topMarker
  | .endArray::_ => .error .arrayMarker
  | .unknown::_ => .error .unknown
  | .field f::ts =>
    if follows strict prev f.code then
      prepend f (walk nested strict (some f.code) ts)
    else .error .nonCanonical

def included (xs : List Field) : List Nat :=
  (xs.map Field.code).filter (fun k => decide (k % 65536 < 256))

def adjacent : List Nat → Bool
  | [] => false
  | [_] => false
  | a::b::ks => (a == b) || adjacent (b::ks)

def asc (a b : Nat) : Bool := decide (a ≤ b)

def duplicates (xs : List Field) : Bool :=
  adjacent ((included xs).mergeSort asc)

def parse (nested strict : Bool) (ts : List Token) : Except Failure Parsed :=
  match walk nested strict none ts with
  | .error e => .error e
  | .ok p => if duplicates p.1 then .error .duplicate else .ok p

/-- Entire stream for a top-level object, or up to and including the first
    end marker for a nested object. The latter leaves the given suffix. -/
def Frame (nested : Bool) (ts : List Token) (xs : List Field) (rest : List Token) : Prop :=
  if nested then ts = xs.map Token.field ++ .endObject::rest
  else ts = xs.map Token.field ∧ rest = []

def Ordered (strict : Bool) (prev : Option Nat) (xs : List Field) : Prop :=
  strict = true → (prev.toList ++ xs.map Field.code).Pairwise (· < ·)

def previous (prev : Option Nat) : List Field → Option Nat
  | [] => prev
  | f::fs => previous (some f.code) fs

def headFault (nested strict : Bool) (prev : Option Nat) : List Token → Option Failure
  | [] => if nested then some .missingMarker else none
  | .endObject::_ => if nested then none else some .topMarker
  | .endArray::_ => some .arrayMarker
  | .unknown::_ => some .unknown
  | .field f::_ => if follows strict prev f.code then none else some .nonCanonical

/-- The prefix consists entirely of ordinary fields and passes all required
    order comparisons. The very next token or EOF accounts for the error. -/
def ScanFault (nested strict : Bool) (prev : Option Nat) (ts : List Token) (e : Failure) : Prop :=
  ∃ xs more, ts = xs.map Token.field ++ more ∧ Ordered strict prev xs ∧
    headFault nested strict (previous prev xs) more = some e

def Accepted (nested strict : Bool) (ts : List Token) (xs : List Field) (rest : List Token) : Prop :=
  Frame nested ts xs rest ∧ Ordered strict none xs ∧ (included xs).Nodup

variable {nested strict : Bool} {prev : Option Nat} {ts rest : List Token}
  {xs : List Field} {e : Failure}

theorem sorted (ks : List Nat) : (ks.mergeSort asc).Pairwise (· ≤ ·) := by
  have t : ∀ a b c, asc a b = true → asc b c = true → asc a c = true := by
    simp only [asc,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have u : ∀ a b, (asc a b || asc b a) = true := by
    simp only [asc,Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total
  simpa only [asc,decide_eq_true_eq] using List.sorted_mergeSort t u ks

theorem adjacent_iff {ks : List Nat} (order : ks.Pairwise (· ≤ ·)) :
    adjacent ks = false ↔ ks.Nodup := by
  induction ks with
  | nil => simp [adjacent]
  | cons a ks ih =>
    cases ks with
    | nil => simp [adjacent]
    | cons b bs =>
      obtain ⟨ab,bsort⟩ := List.pairwise_cons.mp order
      have first := ab b List.mem_cons_self
      have other := (List.pairwise_cons.mp bsort).1
      have mem : a ∈ b::bs ↔ a = b := by
        constructor
        · intro h
          rcases List.mem_cons.mp h with h|h
          · exact h
          · exact Nat.le_antisymm first (other _ h)
        · intro h
          exact List.mem_cons.mpr (Or.inl h)
      rw [List.nodup_cons,mem,adjacent,Bool.or_eq_false_iff,ih bsort]
      simp

theorem duplicates_iff (xs : List Field) : duplicates xs = false ↔ (included xs).Nodup := by
  rw [duplicates,adjacent_iff (sorted _)]
  exact (List.mergeSort_perm _ _).nodup_iff

theorem included_binary (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    included xs = xs.map Field.code := by
  apply List.filter_eq_self.mpr
  intro k hk
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hk
  exact decide_eq_true (binary f hf)

theorem ordered_nil (strict : Bool) (prev : Option Nat) : Ordered strict prev [] := by
  cases prev <;> simp [Ordered]

theorem ordered_cons (strict : Bool) (prev : Option Nat) (f : Field) (fs : List Field) :
    Ordered strict prev (f::fs) ↔
      follows strict prev f.code = true ∧ Ordered strict (some f.code) fs := by
  cases strict with
  | false => cases prev <;> simp [Ordered,follows]
  | true =>
    cases prev with
    | none => simp [Ordered,follows]
    | some j =>
      simp only [Ordered,follows,Option.toList_some,List.cons_append,List.nil_append,
        List.map_cons,Bool.not_true,Bool.false_or,decide_eq_true_eq,true_implies,
        List.pairwise_cons,List.forall_mem_cons]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · rintro ⟨lt,h⟩
        exact ⟨⟨lt,fun k hk => Nat.lt_trans lt (h.1 _ hk)⟩, h⟩

def extend (xs : List Field) : Except Failure Parsed → Except Failure Parsed
  | .ok (fs,ts) => .ok (xs ++ fs,ts)
  | .error e => .error e

theorem walk_prefix (ord : Ordered strict prev xs) (nested : Bool) (more : List Token) :
    walk nested strict prev (xs.map Token.field ++ more) =
      extend xs (walk nested strict (previous prev xs) more) := by
  induction xs generalizing prev with
  | nil =>
    rw [previous,List.map_nil,List.nil_append]
    cases walk nested strict prev more <;> rfl
  | cons f fs ih =>
    obtain ⟨step,ord'⟩ := (ordered_cons ..).mp ord
    rw [List.map_cons,List.cons_append,walk,if_pos step,ih ord',previous]
    cases walk nested strict (previous (some f.code) fs) more <;> rfl

theorem walk_of_frame (frame : Frame nested ts xs rest) (ord : Ordered strict prev xs) :
    walk nested strict prev ts = .ok (xs,rest) := by
  cases nested with
  | false =>
    obtain ⟨rfl,rfl⟩ := (show ts = xs.map Token.field ∧ rest = [] from frame)
    have eq := walk_prefix ord false []
    simpa [walk,extend] using eq
  | true =>
    rw [show ts = xs.map Token.field ++ Token.endObject::rest from frame,walk_prefix ord]
    simp [walk,extend]

theorem walk_ok (h : walk nested strict prev ts = .ok (xs,rest)) :
    Frame nested ts xs rest ∧ Ordered strict prev xs := by
  induction ts generalizing prev xs with
  | nil =>
    cases nested <;> simp [walk] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨by simp [Frame],ordered_nil _ _⟩
  | cons a ts ih =>
    cases a with
    | endObject =>
      cases nested <;> simp [walk] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by simp [Frame],ordered_nil _ _⟩
    | endArray | unknown => contradiction
    | field f =>
      rw [walk] at h
      split at h
      next step =>
        cases hw : walk nested strict (some f.code) ts with
        | error e => simp [hw,prepend] at h
        | ok pair =>
          obtain ⟨fs,rs⟩ := pair
          simp [hw,prepend] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨tail,ord⟩ := ih hw
          refine ⟨?_,(ordered_cons ..).mpr ⟨step,ord⟩⟩
          cases nested <;> simp [Frame] at tail ⊢ <;> exact tail
      next => contradiction

theorem walk_iff :
    walk nested strict prev ts = .ok (xs,rest) ↔
      Frame nested ts xs rest ∧ Ordered strict prev xs :=
  ⟨walk_ok,fun h => walk_of_frame h.1 h.2⟩

theorem head_error (h : headFault nested strict prev ts = some e) :
    walk nested strict prev ts = .error e := by
  cases ts with
  | nil =>
    cases nested <;> simp [headFault] at h
    exact h ▸ rfl
  | cons a ts =>
    cases a with
    | endObject =>
      cases nested <;> simp [headFault] at h
      exact h ▸ rfl
    | endArray | unknown =>
      simp [headFault] at h
      exact h ▸ rfl
    | field f =>
      cases step : follows strict prev f.code <;> simp [headFault,step] at h
      rw [walk,step]
      simp [h]

theorem walk_bad (h : walk nested strict prev ts = .error e) :
    ScanFault nested strict prev ts e := by
  have now {ts : List Token} {prev : Option Nat} (fail : headFault nested strict prev ts = some e) :
      ScanFault nested strict prev ts e :=
    ⟨[],ts,rfl,ordered_nil _ _,fail⟩
  induction ts generalizing prev with
  | nil =>
    apply now
    cases nested <;> simp [walk] at h
    simp [headFault,h]
  | cons a ts ih =>
    cases a with
    | endObject =>
      apply now
      cases nested <;> simp [walk] at h
      simp [headFault,h]
    | endArray | unknown =>
      apply now
      simpa [headFault] using (show _ from (by simpa [walk] using h))
    | field f =>
      cases step : follows strict prev f.code with
      | false =>
        apply now
        simp [walk,step] at h
        simp [headFault,step,h]
      | true =>
        cases hw : walk nested strict (some f.code) ts with
        | ok pair => simp [walk,step,hw,prepend] at h
        | error err =>
          simp [walk,step,hw,prepend] at h
          subst err
          obtain ⟨fs,more,eq,ord,fault⟩ := ih hw
          exact ⟨f::fs,more,by rw [eq]; rfl,(ordered_cons ..).mpr ⟨step,ord⟩,fault⟩

theorem walk_error_iff :
    walk nested strict prev ts = .error e ↔ ScanFault nested strict prev ts e := by
  refine ⟨walk_bad,?_⟩
  rintro ⟨fs,more,rfl,ord,fault⟩
  rw [walk_prefix ord,head_error fault]
  rfl

theorem parse_ok_iff :
    parse nested strict ts = .ok (xs,rest) ↔ Accepted nested strict ts xs rest := by
  constructor
  · intro ok
    unfold parse at ok
    cases hw : walk nested strict none ts with
    | error e => simp [hw] at ok
    | ok pair =>
      obtain ⟨fs,rs⟩ := pair
      cases dup : duplicates fs with
      | true => simp [hw,dup] at ok
      | false =>
        simp [hw,dup] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨(walk_ok hw).1,(walk_ok hw).2,(duplicates_iff _).mp dup⟩
  · rintro ⟨frame,ord,nd⟩
    simp [parse,walk_of_frame frame ord,(duplicates_iff _).mpr nd]

theorem parse_error_iff :
    parse nested strict ts = .error e ↔
      ScanFault nested strict none ts e ∨
      (e = .duplicate ∧ ∃ fs rs, Frame nested ts fs rs ∧ Ordered strict none fs ∧
        ¬ (included fs).Nodup) := by
  constructor
  · intro bad
    unfold parse at bad
    cases hw : walk nested strict none ts with
    | error err =>
      simp [hw] at bad
      subst err
      exact Or.inl (walk_bad hw)
    | ok pair =>
      obtain ⟨fs,rs⟩ := pair
      cases dup : duplicates fs with
      | false => simp [hw,dup] at bad
      | true =>
        simp [hw,dup] at bad
        refine Or.inr ⟨bad.symm,fs,rs,(walk_ok hw).1,(walk_ok hw).2,?_⟩
        rw [← duplicates_iff,dup]
        decide
  · rintro (fault | ⟨rfl,fs,rs,frame,ord,dup⟩)
    · rw [parse,walk_error_iff.mpr fault]
    · rw [← duplicates_iff] at dup
      simpa [parse,walk_of_frame frame ord] using dup

theorem head_no_duplicate (nested strict : Bool) (prev : Option Nat) (ts : List Token) :
    headFault nested strict prev ts ≠ some .duplicate := by
  cases ts with
  | nil => cases nested <;> simp [headFault]
  | cons a ts =>
    cases a with
    | field f =>
      cases follows' : follows strict prev f.code <;> simp [headFault,follows']
    | _ => cases nested <;> simp [headFault]

theorem duplicate_iff :
    parse nested strict ts = .error .duplicate ↔
      ∃ fs rs, Frame nested ts fs rs ∧ Ordered strict none fs ∧ ¬ (included fs).Nodup := by
  rw [parse_error_iff]
  constructor
  · rintro (⟨fs,rs,_,_,bad⟩ | ⟨_,h⟩)
    · exact (head_no_duplicate _ _ _ _ bad).elim
    · exact h
  · exact fun h => Or.inr ⟨rfl,h⟩

theorem strict_distinct (ord : Ordered true none xs) :
    (xs.map Field.code).Nodup ∧ (included xs).Nodup := by
  have h : (xs.map Field.code).Pairwise (· < ·) := ord rfl
  have nd : (xs.map Field.code).Nodup := h.imp Nat.ne_of_lt
  exact ⟨nd,List.Pairwise.filter _ nd⟩

theorem strict_no_duplicate (nested : Bool) (ts : List Token) :
    parse nested true ts ≠ .error .duplicate := by
  intro bad
  obtain ⟨_,_,_,ord,dup⟩ := duplicate_iff.mp bad
  exact dup (strict_distinct ord).2

theorem strict_iff :
    parse nested true ts = .ok (xs,rest) ↔
      Frame nested ts xs rest ∧ (xs.map Field.code).Pairwise (· < ·) := by
  rw [parse_ok_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.1 rfl⟩
  · rintro ⟨frame,lt⟩
    have ord : Ordered true none xs := fun _ => lt
    exact ⟨frame,ord,(strict_distinct ord).2⟩

theorem relaxed_iff :
    parse nested false ts = .ok (xs,rest) ↔ Frame nested ts xs rest ∧ (included xs).Nodup := by
  simp [parse_ok_iff,Accepted,Ordered]

theorem binary_iff (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    parse nested strict ts = .ok (xs,rest) ↔ Frame nested ts xs rest ∧
      (strict = true → (xs.map Field.code).Pairwise (· < ·)) ∧ (xs.map Field.code).Nodup := by
  simp [parse_ok_iff,Accepted,Ordered,included_binary binary]

theorem top_iff :
    parse false strict ts = .ok (xs,rest) ↔ ts = xs.map Token.field ∧ rest = [] ∧
      Ordered strict none xs ∧ (included xs).Nodup := by
  simp [parse_ok_iff,Accepted,Frame,and_assoc]

theorem nested_iff :
    parse true strict ts = .ok (xs,rest) ↔ ts = xs.map Token.field ++ .endObject::rest ∧
      Ordered strict none xs ∧ (included xs).Nodup := by
  simp [parse_ok_iff,Accepted,Frame]

theorem nested_suffix (ok : parse true strict ts = .ok (xs,rest)) (more : List Token) :
    parse true strict (ts ++ more) = .ok (xs,rest ++ more) := by
  obtain ⟨rfl,h⟩ := nested_iff.mp ok
  exact nested_iff.mpr ⟨by simp,h⟩

inductive CheckError where
  | scan (reason : Failure)
  | unknownType
  | template (reason : Template.Failure)
  deriving Repr, DecidableEq, BEq

/-- The caller supplies the kind selected by the type field. -/
def check (tx : Bool) (kind : Nat) (nested strict : Bool) (ts : List Token) :
    Except CheckError (List Slot × List Token) :=
  match parse nested strict ts with
  | .error e => .error (.scan e)
  | .ok (fs,rs) =>
    match FormatCheck.check tx kind fs with
    | none => .error .unknownType
    | some (.error e) => .error (.template e)
    | some (.ok slots) => .ok (slots,rs)

variable {tx : Bool} {kind : Nat} {out : List Slot} {err : Template.Failure}

theorem check_parse_iff :
    check tx kind nested strict ts = .ok (out,rest) ↔
      ∃ fs, parse nested strict ts = .ok (fs,rest) ∧
        FormatCheck.check tx kind fs = some (.ok out) := by
  constructor
  · intro ok
    cases h : parse nested strict ts with
    | error e => simp [check,h] at ok
    | ok pair =>
      obtain ⟨fs,rs⟩ := pair
      cases hc : FormatCheck.check tx kind fs with
      | none => simp [check,h,hc] at ok
      | some r =>
        cases r with
        | error e => simp [check,h,hc] at ok
        | ok slots =>
          simp [check,h,hc] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact ⟨fs,rfl,hc⟩
  · rintro ⟨fs,h,hc⟩
    simp [check,h,hc]

theorem check_scan_iff :
    check tx kind nested strict ts = .error (.scan e) ↔ parse nested strict ts = .error e := by
  cases h : parse nested strict ts with
  | error e => simp [check,h]
  | ok pair =>
    obtain ⟨fs,rs⟩ := pair
    cases hc : FormatCheck.check tx kind fs with
    | none => simp [check,h,hc]
    | some r => cases r <;> simp [check,h,hc]

theorem check_unknown_iff :
    check tx kind nested strict ts = .error .unknownType ↔
      (∃ fs rs, Accepted nested strict ts fs rs) ∧ kind ∉ FormatCheck.codes tx := by
  simp only [← parse_ok_iff]
  cases h : parse nested strict ts with
  | error e => simp [check,h]
  | ok pair =>
    obtain ⟨fs,rs⟩ := pair
    rw [← FormatCheck.unknown_iff (xs := fs)]
    cases hc : FormatCheck.check tx kind fs with
    | none => simp [check,h,hc]
    | some r => cases r <;> simp [check,h,hc]

theorem check_template_iff :
    check tx kind nested strict ts = .error (.template err) ↔
      ∃ fs rs, Accepted nested strict ts fs rs ∧
        ∃ f ∈ FormatCheck.table tx, f.kind = kind ∧ Template.verdict f.fields fs = some err := by
  simp only [← parse_ok_iff,← FormatCheck.failure]
  cases h : parse nested strict ts with
  | error e => simp [check,h]
  | ok pair =>
    obtain ⟨fs,rs⟩ := pair
    simp only [Except.ok.injEq,Prod.mk.injEq]
    cases hc : FormatCheck.check tx kind fs with
    | none => simp [check,h,hc]
    | some r => cases r <;> simp [check,h,hc]

theorem included_nodup (bound : ∀ k, Template.discardable k = false →
    (Template.rows xs k).length ≤ 1) : (included xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons f fs ih =>
    have tail : (included fs).Nodup := by
      apply ih
      intro k hk
      have up := bound k hk
      rw [Template.rows_cons] at up
      split at up
      · simp only [List.length_cons] at up
        omega
      · exact up
    by_cases binary : f.code % 65536 < 256
    · have nd : Template.discardable f.code = false := by
        simp [Template.discardable]
        omega
      have absent := bound f.code nd
      simp [Template.rows_cons] at absent
      have miss : f.code ∉ included fs := by
        intro mem
        obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
        have present : x ∈ Template.rows fs f.code := List.mem_filter.mpr ⟨hx,by simp [eq]⟩
        simp [absent] at present
      simpa [included,binary] using (List.nodup_cons.mpr ⟨miss,tail⟩)
    · simpa [included,binary] using tail

theorem format_nodup (ok : FormatCheck.check tx kind xs = some (.ok out)) :
    (included xs).Nodup := by
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once ok
  exact included_nodup bound

/-- A successful format check already enforces the binary duplicate bound.
    The implementation still checks duplicates first when reporting errors. -/
theorem check_iff :
    check tx kind nested strict ts = .ok (out,rest) ↔
      ∃ fs, Frame nested ts fs rest ∧ Ordered strict none fs ∧
        ∃ f ∈ FormatCheck.table tx, f.kind = kind ∧
          Template.Accepts f.fields fs ∧ out = Template.layout f.fields fs := by
  rw [check_parse_iff]
  constructor
  · rintro ⟨fs,h,hc⟩
    obtain ⟨frame,ord,_⟩ := parse_ok_iff.mp h
    exact ⟨fs,frame,ord,FormatCheck.accepts_iff.mp hc⟩
  · rintro ⟨fs,frame,ord,good⟩
    have ok := FormatCheck.accepts_iff.mpr good
    exact ⟨fs,parse_ok_iff.mpr ⟨frame,ord,format_nodup ok⟩,ok⟩

def fieldLe (x y : Field) : Bool := decide (x.code ≤ y.code)

def canonical (xs : List Field) : List Field := xs.mergeSort fieldLe

theorem canonical_perm (xs : List Field) : (canonical xs).Perm xs :=
  List.mergeSort_perm _ _

theorem canonical_order (nd : (xs.map Field.code).Nodup) :
    ((canonical xs).map Field.code).Pairwise (· < ·) := by
  have t : ∀ a b c, fieldLe a b = true → fieldLe b c = true → fieldLe a c = true := by
    simp only [fieldLe,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have u : ∀ a b, (fieldLe a b || fieldLe b a) = true := by
    simp only [fieldLe,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  have le : ((canonical xs).map Field.code).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    simpa only [fieldLe,canonical,decide_eq_true_eq] using List.sorted_mergeSort t u xs
  have distinct := ((canonical_perm xs).map Field.code).nodup_iff.mpr nd
  exact (le.and distinct).imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)

theorem unique_order {ys : List Field}
    (lt₁ : (xs.map Field.code).Pairwise (· < ·))
    (lt₂ : (ys.map Field.code).Pairwise (· < ·))
    (perm : xs.Perm ys) : xs = ys := by
  rw [List.pairwise_map] at lt₁ lt₂
  exact List.Perm.eq_of_sorted (fun _ _ _ _ h k => (Nat.lt_asymm h k).elim) lt₁ lt₂ perm

/-- Sort present fields of the validated slots, then restore the terminator
    and suffix appropriate to the current depth. No byte encoding is done. -/
def rebuild (nested : Bool) (out : List Slot) (rest : List Token) : List Token :=
  let body := (canonical (out.filterMap Slot.field)).map Token.field
  if nested then body ++ Token.endObject::rest else body

theorem rebuild_frame (frame : Frame nested ts xs rest) (out : List Slot) :
    Frame nested (rebuild nested out rest) (canonical (out.filterMap Slot.field)) rest := by
  cases nested <;> simp [Frame,rebuild] at frame ⊢
  exact frame.2

theorem canonical_slots (good : FormatCheck.check tx kind xs = some (.ok out))
    (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    (canonical (out.filterMap Slot.field)).Perm xs ∧
      ((canonical (out.filterMap Slot.field)).map Field.code).Pairwise (· < ·) := by
  have perm := FormatCheck.retained good binary
  have nd := format_nodup good
  rw [included_binary binary] at nd
  exact ⟨(canonical_perm _).trans perm,canonical_order ((perm.map _).nodup_iff.mpr nd)⟩

theorem rebuild_strict
    (parsed : parse nested strict ts = .ok (xs,rest))
    (good : FormatCheck.check tx kind xs = some (.ok out))
    (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    check tx kind nested true (rebuild nested out rest) = .ok (out,rest) := by
  obtain ⟨perm,ord⟩ := canonical_slots good binary
  have frame := (parse_ok_iff.mp parsed).1
  exact check_parse_iff.mpr ⟨_,strict_iff.mpr ⟨rebuild_frame frame out,ord⟩,
    FormatCheck.permute good perm.symm⟩

theorem strict_recovery
    (parsed : parse nested true ts = .ok (xs,rest))
    (good : FormatCheck.check tx kind xs = some (.ok out))
    (binary : ∀ f ∈ xs, f.code % 65536 < 256) :
    rebuild nested out rest = ts := by
  obtain ⟨perm,ord⟩ := canonical_slots good binary
  obtain ⟨frame,original⟩ := strict_iff.mp parsed
  have eq := unique_order ord original perm
  cases nested <;> simp [Frame,rebuild,eq] at frame ⊢
  · exact frame.1.symm
  · exact frame.symm

#print axioms duplicates_iff
#print axioms parse_ok_iff
#print axioms parse_error_iff
#print axioms strict_iff
#print axioms strict_no_duplicate
#print axioms check_iff
#print axioms check_template_iff
#print axioms rebuild_strict
#print axioms strict_recovery

end XRPL.ObjectOrder
