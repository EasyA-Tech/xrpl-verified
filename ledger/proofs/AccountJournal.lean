import Mutation

/-! A two-record projection of a successful direct native payment.
The caller supplies both the new account values and the account encoder.
Other ledger objects are unchanged in this model. See AccountJournal.md. -/
namespace XRPL.AccountJournal

open SHAMap Mutation
open scoped Classical
noncomputable section

structure Account where
  balance : Int
  sequence : Nat
  passwordSpent : Bool
  deriving DecidableEq, Repr

abbrev Encoder := Key → Account → Blob

/-- Injectivity within a ledger key. No relation between the encodings
    of two different keys is required. -/
def Binding (enc : Encoder) : Prop := ∀ k a b, enc k a = enc k b → a = b

def updates (enc : Encoder) (src dst : Key) (a b : Account) : List Edit :=
  [.update src (enc src a), .update dst (enc dst b)]

theorem records_unique {enc : Encoder} {s : Tree} {k : Key} {a b : Account}
    (bind : Binding enc) (first : lookup k 0 s = some (enc k a))
    (second : lookup k 0 s = some (enc k b)) : a = b :=
  bind k a b (Option.some.inj (first.symm.trans second))

theorem pair_ready {s : Tree} {enc : Encoder} {src dst : Key} {a b : Account}
    (ne : src ≠ dst) (hs : lookup src 0 s = some (enc src a))
    (hd : lookup dst 0 s = some (enc dst b)) (a' b' : Account) :
    ready s (updates enc src dst a' b') := by
  constructor
  · simp [updates, Edit.key, ne]
  · intro e he
    simp only [updates, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Edit.enabled, Edit.key, hs, hd]

theorem pair_effect {s t : Tree} {enc : Encoder} {src dst : Key} {a' b' : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (done : commit s (updates enc src dst a' b') = some t) :
    canonical t ∧
    lookup src 0 t = some (enc src a') ∧ lookup dst 0 t = some (enc dst b') ∧
    ∀ q, q ≠ src → q ≠ dst → lookup q 0 t = lookup q 0 s := by
  have nd : ((updates enc src dst a' b').map Edit.key).Nodup := by
    simp [updates, Edit.key, ne]
  refine ⟨commit_canonical ok done, ?_, ?_, fun q n₁ n₂ => ?_⟩
  · exact committed_value (e := .update src (enc src a')) ok.1 nd done (.head _)
  · exact committed_value (e := .update dst (enc dst b')) ok.1 nd done (.tail _ (.head _))
  · apply untouched ok.1 done
    intro e he
    simp only [updates, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Ne.symm n₁
    · exact Ne.symm n₂

theorem payment_restore {s t : Tree} {enc : Encoder} {src dst : Key} {a b a' b' : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (done : commit s (updates enc src dst a' b') = some t) :
    commit t (updates enc src dst a b) = some s := by
  obtain ⟨ct,ns,nd,other⟩ := pair_effect ok ne done
  have h := pair_ready ne ns nd a b
  obtain ⟨u,back⟩ := (ready_iff ct.1 h.1).mp h
  obtain ⟨cu,asrc,adst,rest⟩ := pair_effect ct ne back
  have eu : u = s := by
    apply canonical_unique cu ok
    intro q
    by_cases h₁ : q = src
    · subst q
      exact asrc.trans hs.symm
    by_cases h₂ : q = dst
    · subst q
      exact adst.trans hd.symm
    exact (rest q h₁ h₂).trans (other q h₁ h₂)
  rw [back,eu]

/-- Arbitrary new projected records. This theorem requires neither a
    hash assumption nor encoder binding. It states equality of stored bytes. -/
theorem payment_commit {s : Tree} {enc : Encoder} {src dst : Key} {a b : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (a' b' : Account) :
    ∃ t, commit s (updates enc src dst a' b') = some t ∧ canonical t ∧
      lookup src 0 t = some (enc src a') ∧ lookup dst 0 t = some (enc dst b') ∧
      (∀ q, q ≠ src → q ≠ dst → lookup q 0 t = lookup q 0 s) ∧
      commit t (updates enc src dst a b) = some s := by
  have hr := pair_ready ne hs hd a' b'
  obtain ⟨t,done⟩ := (ready_iff ok.1 hr.1).mp hr
  obtain ⟨ct,ns,nd,other⟩ := pair_effect ok ne done
  exact ⟨t,done,ct,ns,nd,other,payment_restore ok ne hs hd done⟩


/-- Decoder as a partial inverse. Under Binding, the witness is unique.
    This is a mathematical relation, not a concrete payload parser. -/
def recordAt (enc : Encoder) (t : Tree) (k : Key) : Option Account :=
  if h : ∃ a, lookup k 0 t = some (enc k a) then some h.choose else none

theorem record_iff {enc : Encoder} (bind : Binding enc) (t : Tree) (k : Key) (a : Account) :
    recordAt enc t k = some a ↔ lookup k 0 t = some (enc k a) := by
  unfold recordAt
  split
  · rename_i h
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · intro he
      exact congrArg some (records_unique bind h.choose_spec he)
  · rename_i h
    exact ⟨fun he => by contradiction, fun he => False.elim (h ⟨a,he⟩)⟩

theorem payment_records {s t : Tree} {enc : Encoder} {src dst : Key} {a' b' : Account}
    (bind : Binding enc) (ok : canonical s) (ne : src ≠ dst)
    (done : commit s (updates enc src dst a' b') = some t) :
    recordAt enc t src = some a' ∧ recordAt enc t dst = some b' ∧
    ∀ q, q ≠ src → q ≠ dst → recordAt enc t q = recordAt enc s q := by
  obtain ⟨_,hs,hd,other⟩ := pair_effect ok ne done
  refine ⟨(record_iff bind ..).mpr hs, (record_iff bind ..).mpr hd, fun q h₁ h₂ => ?_⟩
  cases ht : recordAt enc t q with
  | none =>
    cases h : recordAt enc s q with
    | none => rfl
    | some b =>
      have eq := (record_iff bind s q b).mp h
      rw [← other q h₁ h₂] at eq
      exact ht.symm.trans ((record_iff bind t q b).mpr eq)
  | some b =>
    apply Eq.symm
    rw [record_iff bind, ← other q h₁ h₂, ← record_iff bind]
    exact ht

def proofFor (h : Hash) (t : Tree) (k : Key) := (walk h k 0 t).reverse

theorem payment_proofs {s t : Tree} {enc : Encoder} {src dst : Key} {a' b' : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (done : commit s (updates enc src dst a' b') = some t) (h : Hash) :
    verifyProofPath h src (root h t) (proofFor h t src) = some (enc src a') ∧
    verifyProofPath h dst (root h t) (proofFor h t dst) = some (enc dst b') ∧
    ∀ q, q ≠ src → q ≠ dst →
      verifyProofPath h q (root h t) (proofFor h t q) = lookup q 0 s := by
  obtain ⟨_,hs,hd,other⟩ := pair_effect ok ne done
  simp only [proofFor, complete]
  exact ⟨hs,hd,other⟩

/-- Any accepted proof of a different projected record entails an actual
    SHA preimage collision or an occupied preimage whose hash is zero, if
    the hash used here is instantiated with the corresponding primitive. -/
theorem conflicting_proof {t : Tree} {enc : Encoder} {k : Key} {a b : Account}
    {h : Hash} {wire : List Node} (bind : Binding enc)
    (stored : lookup k 0 t = some (enc k a)) (diff : a ≠ b)
    (accepted : verifyProofPath h k (root h t) wire = some (enc k b)) :
    ∃ x ∈ walk h k 0 t, ∃ y ∈ wire, HashException h x y :=
  false_proof_reduction accepted (fun he => diff (records_unique bind stored he))

theorem restored_root {s t : Tree} {enc : Encoder} {src dst : Key} {a b a' b' : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (done : commit s (updates enc src dst a' b') = some t) (h : Hash) :
    (commit t (updates enc src dst a b)).map (root h) = some (root h s) := by
  rw [payment_restore ok ne hs hd done]
  rfl

theorem payment_root_iff {s t : Tree} {enc : Encoder} {src dst : Key} {a b a' b' : Account}
    {h : Hash} (bind : Binding enc) (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (done : commit s (updates enc src dst a' b') = some t)
    (srcNC : NoCollision h (walk h src 0 s) (walk h src 0 t))
    (dstNC : NoCollision h (walk h dst 0 s) (walk h dst 0 t)) :
    root h s = root h t ↔ a = a' ∧ b = b' := by
  obtain ⟨ct,ns,nd,other⟩ := pair_effect ok ne done
  constructor
  · intro eq
    exact ⟨records_unique bind hs ((lookup_binding srcNC eq).trans ns),
      records_unique bind hd ((lookup_binding dstNC eq).trans nd)⟩
  · rintro ⟨rfl,rfl⟩
    apply congrArg (root h)
    apply canonical_unique ok ct
    intro q
    by_cases first : q = src
    · subst q
      exact hs.trans ns.symm
    by_cases second : q = dst
    · subst q
      exact hd.trans nd.symm
    exact (other q first second).symm

theorem payment_root_exception {s t : Tree} {enc : Encoder} {src dst : Key} {a b a' b' : Account}
    {h : Hash} (bind : Binding enc) (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (done : commit s (updates enc src dst a' b') = some t)
    (changed : a ≠ a' ∨ b ≠ b') (same : root h s = root h t) :
    ∃ k, (k = src ∨ k = dst) ∧
      ∃ x ∈ walk h k 0 s, ∃ y ∈ walk h k 0 t, HashException h x y := by
  obtain ⟨_,ns,nd,_⟩ := pair_effect ok ne done
  rcases changed with diff | diff
  · exact ⟨src, .inl rfl,
      binding_reduction same (fun eq => diff (records_unique bind hs (eq.trans ns)))⟩
  · exact ⟨dst, .inr rfl,
      binding_reduction same (fun eq => diff (records_unique bind hd (eq.trans nd)))⟩

theorem reversed_updates {s t : Tree} {enc : Encoder} {src dst : Key} {a' b' : Account}
    (ok : canonical s) (ne : src ≠ dst)
    (done : commit s (updates enc src dst a' b') = some t) :
    commit s (updates enc dst src b' a') = some t := by
  have nd : ((updates enc src dst a' b').map Edit.key).Nodup := by
    simp [updates, Edit.key, ne]
  have hr := (ready_iff ok.1 nd).mpr ⟨t,done⟩
  obtain ⟨u,_,law⟩ := journal_order ok hr
  have same := Option.some.inj (done.symm.trans (law _ (.refl _)))
  rw [same]
  exact law _ (.swap ..)


/-- Specialization for distinct existing accounts, a matching ordinary
    sequence, a source-paid fee and a successful direct native transfer. -/
def debited (a : Account) (amount fee : Int) : Account :=
  ⟨a.balance - fee - amount, a.sequence + 1, a.passwordSpent⟩

def credited (b : Account) (amount : Int) : Account :=
  ⟨b.balance + amount, b.sequence, false⟩

theorem transfer_fields {a b : Account} {amount fee reserve : Int}
    (positive : 0 < amount) (feeOK : 0 ≤ fee) (funds : amount + max reserve fee ≤ a.balance)
    (seqOK : a.sequence + 1 < 2^32) (dstOK : 0 ≤ b.balance)
    (supply : a.balance + b.balance ≤ 100000000000000000) :
    let x := debited a amount fee
    let y := credited b amount
    max 0 (reserve - fee) ≤ x.balance ∧ x.balance < a.balance ∧
    b.balance < y.balance ∧ 0 < y.balance ∧ y.balance ≤ 100000000000000000 ∧
    x.balance + y.balance + fee = a.balance + b.balance ∧
    x.sequence = a.sequence + 1 ∧ x.sequence < 2^32 ∧ y.sequence = b.sequence ∧
    x.passwordSpent = a.passwordSpent ∧ y.passwordSpent = false := by
  simp [debited,credited]
  omega

theorem transfer_commit {s : Tree} {enc : Encoder} {src dst : Key} {a b : Account}
    (bind : Binding enc) (ok : canonical s) (ne : src ≠ dst)
    (hs : lookup src 0 s = some (enc src a)) (hd : lookup dst 0 s = some (enc dst b))
    (h : Hash) (amount fee : Int) (positive : 0 < amount) :
    let x := debited a amount fee
    let y := credited b amount
    ∃ t, commit s (updates enc src dst x y) = some t ∧ canonical t ∧
      recordAt enc t src = some x ∧ recordAt enc t dst = some y ∧
      (∀ q, q ≠ src → q ≠ dst → lookup q 0 t = lookup q 0 s) ∧
      verifyProofPath h src (root h t) (proofFor h t src) = some (enc src x) ∧
      verifyProofPath h dst (root h t) (proofFor h t dst) = some (enc dst y) ∧
      (NoCollision h (walk h dst 0 s) (walk h dst 0 t) → root h s ≠ root h t) ∧
      (commit t (updates enc src dst a b)).map (root h) = some (root h s) := by
  obtain ⟨t,done,ct,_,hit,frame,_⟩ :=
    payment_commit ok ne hs hd (debited a amount fee) (credited b amount)
  obtain ⟨first,second,_⟩ := payment_records bind ok ne done
  obtain ⟨p₁,p₂,_⟩ := payment_proofs ok ne done h
  refine ⟨t,done,ct,first,second,frame,p₁,p₂,?_,restored_root ok ne hs hd done h⟩
  intro safe eq
  have e := records_unique bind hd ((lookup_binding safe eq).trans hit)
  have bal := congrArg Account.balance e
  simp [credited] at bal
  omega

/-- A formal witness that Binding is satisfiable on the unbounded projection.
    This deliberately simple counting code has no wire-format significance. -/
def witness : Encoder := fun _ a =>
  (if a.passwordSpent then 4 else 3) ::
    (List.replicate a.balance.toNat 0 ++ List.replicate (-a.balance).toNat 1 ++
      List.replicate a.sequence 2)

theorem witness_binding : Binding witness := by
  intro k a b e
  obtain ⟨x,s,p⟩ := a
  obtain ⟨y,t,q⟩ := b
  simp only [witness, List.cons.injEq] at e
  obtain ⟨flags,bytes⟩ := e
  have hp := congrArg (List.count (0 : Fin 256)) bytes
  have hn := congrArg (List.count (1 : Fin 256)) bytes
  have hs := congrArg (List.count (2 : Fin 256)) bytes
  simp [List.count_append, List.count_replicate] at hp hn hs
  have eb : x = y := by omega
  have ef : p = q := by
    have ne : (3 : Fin 256) ≠ 4 := by decide
    cases p <;> cases q <;> first | rfl | simp [ne, Ne.symm ne] at flags
  rw [eb,ef,hs]

theorem existing_pair (enc : Encoder) {src dst : Key} (ne : src ≠ dst) (a b : Account) :
    ∃ s, canonical s ∧ lookup src 0 s = some (enc src a) ∧
      lookup dst 0 s = some (enc dst b) := by
  obtain ⟨t,ct,_,_,first,second⟩ := two_keys ne (enc src a) (enc dst b)
  exact ⟨t,ct,first,second⟩



/-- The account and tree premises can hold together with a positive
    payment. This uses the mathematical witness, not a network payload. -/
theorem nonvacuous (src dst : Key) (ne : src ≠ dst) (h : Hash) :
    ∃ s t, canonical s ∧ canonical t ∧
      recordAt witness s src = some ⟨10,1,false⟩ ∧
      recordAt witness s dst = some ⟨2,3,true⟩ ∧
      commit s (updates witness src dst ⟨5,2,false⟩ ⟨6,3,false⟩) = some t ∧
      recordAt witness t src = some ⟨5,2,false⟩ ∧
      recordAt witness t dst = some ⟨6,3,false⟩ ∧
      (commit t (updates witness src dst ⟨10,1,false⟩ ⟨2,3,true⟩)).map (root h) =
        some (root h s) := by
  obtain ⟨s,ok,hs,hd⟩ := existing_pair witness ne ⟨10,1,false⟩ ⟨2,3,true⟩
  obtain ⟨t,done,ct,a,b,_,_,_,_,undo⟩ :=
    transfer_commit witness_binding ok ne hs hd h 4 1 (by decide)
  exact ⟨s,t,ok,ct,(record_iff witness_binding ..).mpr hs,
    (record_iff witness_binding ..).mpr hd,done,a,b,undo⟩

end

#print axioms payment_commit
#print axioms payment_restore
#print axioms payment_records
#print axioms payment_proofs
#print axioms conflicting_proof
#print axioms restored_root
#print axioms payment_root_iff
#print axioms payment_root_exception
#print axioms reversed_updates
#print axioms transfer_fields
#print axioms transfer_commit
#print axioms witness_binding
#print axioms nonvacuous

end XRPL.AccountJournal
