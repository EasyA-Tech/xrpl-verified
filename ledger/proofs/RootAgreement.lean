import RootBuilder

/-! A common stored parent plus the same transaction commitment determines
    all actual charges in this profile. Admission policies may differ. -/
namespace XRPL.RootAgreement
open SHAMap Pipeline Settlement RootView RootReplay RootSeal Ordered TxMap
open scoped Classical
noncomputable section

variable {e g : Policy} {s u w z : State} {h : Hash} {height : Nat}
  {t v v' : Tree} {rs qs : List Receipt} {r q : Receipt} {bs cs : List Nat}
  {p p' : Finality.Header} {clock tick : Seal.Timing} {b d : Seal.Block}
  {xs ys : List Closure.Item} {edits : List Mutation.Edit} {ms ns : List Record.Mark}

theorem fee_agreement (key : e.key = g.key)
    (left : Mirror e h height rs s t) (right : Mirror g h height qs w t)
    (lh : r ∈ rs) (rh : q ∈ qs) (a : Commit e s bs r u) (c : Commit g w cs q z)
    (same : event r = event q) : r = q := by
  obtain ⟨pack,kind⟩ := Prod.mk.inj same
  have l := left.agree (packet r).src ⟨r,lh,Or.inl rfl⟩
  have j := right.agree (packet q).src ⟨q,rh,Or.inl rfl⟩
  have eq : readAt e s (e.key (packet r).src) = readAt g w (g.key (packet q).src) := by
    rw [l,j,key,pack]
  cases a with
  | @paid x _ _ _ _ =>
    cases c with
    | charged => contradiction
    | paid => exact congrArg Receipt.paid pack
  | @charged x a hx =>
    cases c with
    | paid => contradiction
    | @charged y b hy =>
      change readAt e s (e.key x.packet.src) = readAt g w (g.key y.packet.src) at eq
      rw [hx.ready.source,hy.ready.source] at eq
      obtain rfl := Option.some.inj eq
      change x.packet = y.packet at pack
      rw [(FeeOnly.limits hx).1,(FeeOnly.limits hy).1,pack]

theorem agree_chain (ea : CodecOK e) (ga : CodecOK g) (key : e.key = g.key)
    (width : height < 2^32)
    (left : Mirror e h height rs s t) (right : Mirror g h height qs w t)
    (a : Chain e s rs u) (c : Chain g w qs z)
    (same : rs.map event = qs.map event) : rs = qs := by
  induction a generalizing t w qs with
  | nil => simpa using same
  | @cons s bs r mid rs u app _ ih =>
    cases c with
    | nil => simp at same
    | @cons w cs q other qs z claim rest =>
      obtain ⟨events,more⟩ := List.cons.inj same
      obtain rfl := fee_agreement key left right List.mem_cons_self List.mem_cons_self app claim events
      obtain ⟨a,ax,first⟩ := RootReplay.step ea width left List.mem_cons_self app
      obtain ⟨b,bx,second⟩ := RootReplay.step ga width right List.mem_cons_self claim
      have matchStep := first.run
      rw [← RootMachine.effect_eq,key,RootMachine.effect_eq,second.run] at matchStep
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj matchStep)
      have next := ih (restrict first.post (fun _ mem => List.mem_cons_of_mem _ mem))
        (restrict second.post (fun _ mem => List.mem_cons_of_mem _ mem)) rest more
      rw [next]

theorem replay_agreement {leftCode rightCode : Receipt → Nat}
    (key : e.key = g.key)
    (a : replay e h height leftCode t rs = some (ms,v))
    (c : replay g h height rightCode t rs = some (ns,v')) : v = v' := by
  induction rs generalizing t ms ns v v' with
  | nil =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj a)
    exact (Prod.mk.inj (Option.some.inj c)).2
  | cons r rs ih =>
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq] at a c
    obtain ⟨⟨mid,ax⟩,run,⟨l,u⟩,ha,eq⟩ := a
    obtain ⟨⟨other,bx⟩,run',⟨n,w⟩,hc,eq'⟩ := c
    rw [← RootMachine.effect_eq,key,RootMachine.effect_eq,run'] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact (Prod.mk.inj eq).2.symm.trans ((ih ha hc).trans (Prod.mk.inj eq').2)

theorem same_marks (ea : CodecOK e) (ga : CodecOK g)
    (left : Closed e h p clock s t xs rs u edits ms b)
    (right : Closed g h p' tick w t ys rs z edits ns d)
    (meta : rs.map (Record.labels ms) = rs.map (Record.labels ns)) :
    ms = ns := by
  have eq : ms.map Record.Mark.receipt = ns.map Record.Mark.receipt :=
    left.receipts.trans right.receipts.symm
  apply List.ext_getElem
  · simpa using congrArg List.length eq
  intro i im in'
  have hit := congrArg (fun l => l[i]?) eq
  simp only [List.getElem?_map,List.getElem?_eq_getElem im,List.getElem?_eq_getElem in',
    Option.map_some,Option.some.injEq] at hit
  have hit : ms[i].receipt = ns[i].receipt := Option.some.inj hit
  have hx : rs[i]? = some ms[i].receipt := by
    rw [← left.receipts,List.getElem?_map,List.getElem?_eq_getElem im]; rfl
  have data := congrArg (fun l => l[i]?) meta
  simp only [List.getElem?_map,hx,Option.map_some,Option.some.injEq] at data
  have data : Record.labels ms ms[i].receipt = Record.labels ns ms[i].receipt :=
    Option.some.inj data
  rw [hit] at data
  have l := (committed_transaction ea left (List.getElem?_eq_getElem im)).2.2.2.1
  have r' := (committed_transaction ga right (List.getElem?_eq_getElem in')).2.2.2.1
  rw [hit,data,r'] at l
  obtain ⟨_,tail⟩ := Prod.mk.inj (Option.some.inj l)
  obtain ⟨code,body⟩ := Prod.mk.inj tail
  exact Record.Mark.mk.injEq .. |>.mpr ⟨hit,code.symm,body.symm⟩


/-- The compared child state roots need no separate collision assumption.
    We reconstruct the same state by replaying the common effects. -/
theorem common (ea : CodecOK e) (ga : CodecOK g) (key : e.key = g.key)
    (left : Closed e h p clock s t xs rs u edits ms b)
    (right : Closed g h p' tick w t ys qs z edits ns d)
    (supply : s.supply = w.supply)
    (seq : b.header.seq.val = d.header.seq.val)
    (transactions : b.header.txs = d.header.txs)
    (safe : ∀ k, ¬txRootException h b.tx d.tx k) :
    rs = qs ∧ ms = ns ∧ b.state = d.state ∧ b.tx = d.tx ∧
      b.header.state = d.header.state ∧ b.header.drops = d.header.drops := by
  have tx := left.txRoot.symm.trans (transactions.trans right.txRoot)
  have trees : b.tx = d.tx := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,problem⟩ := different_maps left.transactions.ok right.transactions.ok ne tx
    exact safe k problem
  obtain ⟨events,meta⟩ := equal_roots left.transactions right.transactions left.ordered
    right.ordered tx safe
  have other := right.start
  rw [← seq] at other
  obtain rfl := agree_chain ea ga key b.header.seq.isLt left.start other
    left.checked.chain right.checked.chain events
  obtain ⟨ca,a,tr,done⟩ := left.stored
  obtain ⟨cb,c,tr',done'⟩ := right.stored
  have play := tr'.run
  rw [← seq] at play
  obtain rfl := replay_agreement key tr.run play
  have state : b.state.tree = d.state.tree := Option.some.inj (done.symm.trans done')
  have amount : b.state.supply = d.state.supply := by
    rw [left.supply,right.supply]
    have burn := left.checked.burn
    have burn' := right.checked.burn
    omega
  refine ⟨rfl,same_marks ea ga left right meta,State.mk.injEq .. |>.mpr ⟨state,amount⟩,
    trees,?_,?_⟩
  · rw [left.header.digest,right.header.digest,state]
  apply Fin.ext
  have drops := left.header.supply
  have drops' := right.header.supply
  omega

/-- Cross-height application. The two policies need only agree on account
    indexing, with the same maintenance edits and stored parent. -/
theorem observed {V : Type} {f : Ancestry.Family V} {a c : Ancestry.Cert V} {i : Nat}
    (ev : Ancestry.Evidence f) (rules : Ancestry.Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i+1 ≤ a.height)
    (ea : CodecOK e) (ga : CodecOK g) (key : e.key = g.key)
    (left : Closed e f.h (a.ledger i) clock s t xs rs u edits ms b)
    (right : Closed g f.h (c.ledger i) tick w v ys qs z edits ns d)
    (hb : a.ledger (i+1) = b.header) (hd : c.ledger (i+1) = d.header)
    (origin : ∀ k, ¬History.ExceptionOn f.h ⟨t,s.supply⟩ ⟨v,w.supply⟩ k)
    (safe : ∀ k, ¬txRootException f.h b.tx d.tx k) :
    rs = qs ∧ ms = ns ∧ b = d ∧ rs.map fee = qs.map fee := by
  have parent := History.historical_state ev rules oc later pos (by omega)
    left.origin right.origin origin
  obtain ⟨rfl,supply⟩ := State.mk.inj parent
  have header := (Ancestry.cross_height ev rules oc later).2 (i+1) (by omega) lim
  rw [hb,hd] at header
  obtain ⟨receipts,records,state,tx,_⟩ := common ea ga key left right supply
    (by rw [header]) (by rw [header]) safe
  exact ⟨receipts,records,Seal.Block.mk.injEq .. |>.mpr ⟨header.symm,state,tx⟩,
    congrArg (List.map fee) receipts⟩

end
end XRPL.RootAgreement
