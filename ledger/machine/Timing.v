(** XRPLF/rippled 3.5.0. Compiled NetClock wrappers in machine/entry.elf.
    Adapted from platonicsocrates/xrpl-verify 31fa369 (MIT, see close-time/LICENSE).
    The two function contracts include the release's zero-resolution case.
    Function-level statements only. No Linux process entry is assumed. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Common Require Import ExitSim PropExec CatExec CatSim SeqExec StepTac.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From XrplVerify Require Import HarnessMemImage HarnessCode CloseTimeSpec Word32 SegsApp.

Import ListNotations.
Open Scope bv_scope.

(** A conditional branch inside a chain. [L] is the step lemma for the
    direction taken; the branch condition is left as the first goal. *)
Ltac stepb L F D :=
  chain_step;
  [ reflexivity
  | eapply L; [ exact F | reflexivity | exact D | ]
  | step_simpl ].

Section Code.
Context {fx : FPState}.

(** Whatever follows the image's segments in the run's list. *)
Variable vt : list Segment.

Local Abbreviation segs := (harness_segs ++ vt).
Local Abbreviation FA := (fetch_word_app harness_segs vt _ _).

Lemma v_add_low : forall x y : word,
  (bv_unsigned (v_add x y) mod two32
   = (bv_unsigned x + bv_unsigned y) mod two32)%Z.
Proof.
  intros x y. unfold v_add. rewrite Z_to_bv_unsigned, wrap64. unfold two32.
  Z.div_mod_to_equations; lia.
Qed.

(** What the four arithmetic instructions at 1115c-11168 leave in a0: the
    rounded close time. *)
Lemma rounded_value : forall c r : Z,
  (0 < c < two32)%Z -> (0 < r < two32)%Z ->
  v_subw (v_add (v_srliw (sx32 r) 1) (sx32 c))
         (v_remuw (v_add (v_srliw (sx32 r) 1) (sx32 c)) (sx32 r))
  = sx32 (round_close_time c r).
Proof.
  intros c r Hc Hr.
  assert (Hrmod : (r mod two32 = r)%Z) by (apply Z.mod_small; lia).
  assert (Hhalf : (bv_unsigned (v_srliw (sx32 r) 1) = r / 2)%Z).
  { rewrite (v_srliw1_sx32 _ r) by apply sx32_low. rewrite Hrmod.
    rewrite Z_to_bv_unsigned, wrap64. apply Z.mod_small.
    clear - Hr. unfold two32 in *. Z.div_mod_to_equations; lia. }
  (* the low 32 bits of a0 after the add *)
  assert (V0 : (bv_unsigned (v_add (v_srliw (sx32 r) 1) (sx32 c)) mod two32
                = (c + r / 2) mod two32)%Z).
  { rewrite v_add_low, Hhalf. rewrite Z.add_mod by discriminate.
    rewrite sx32_low. rewrite <- Z.add_mod by discriminate.
    f_equal. apply Z.add_comm. }
  rewrite (v_remuw_sx32 _ _ (c + r / 2) r V0 (sx32_low r))
    by (rewrite Hrmod; clear - Hr; lia).
  rewrite Hrmod.
  rewrite (v_subw_sx32 _ _ (c + r / 2) (((c + r / 2) mod two32) mod r)
             V0 (sx32_low _)).
  apply sx32_congr. unfold round_close_time.
  destruct (c =? 0)%Z eqn:E; [apply Z.eqb_eq in E; clear - Hc E; lia |].
  cbv zeta. rewrite Z.mod_mod by discriminate.
  rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

(** What [addiw a2, a2, 1] leaves in a2: the second after the previous
    close. *)
Lemma next_value : forall p : Z,
  v_addiw (sx32 p) 1 = sx32 ((p + 1) mod two32).
Proof.
  intro p. rewrite (v_addiw_sx32 _ p 1 (sx32_low p)).
  symmetry. apply sx32_mod.
Qed.

Lemma round_close_time_range : forall c r,
  (0 <= round_close_time c r < two32)%Z.
Proof.
  intros c r. unfold round_close_time.
  destruct (c =? 0)%Z; [unfold two32; lia |].
  cbv zeta. apply Z.mod_pos_bound. reflexivity.
Qed.

Theorem effective_positive : forall regs mem rom (c r p : Z) (ra : word),
  (0 <= c < two32)%Z -> (0 < r < two32)%Z -> (0 <= p < two32)%Z ->
  getr regs 10 = sx32 c -> getr regs 11 = sx32 r -> getr regs 12 = sx32 p ->
  getr regs 1 = ra ->
  exists regs',
    msteps segs (mkst regs 0x11154 mem rom) (mkst regs' (v_jalr ra 0) mem rom)
    /\ getr regs' 10 = sx32 (eff_close_time c r p)
    /\ (forall x : reg, x <> 10 -> x <> 11 -> x <> 12 -> x <> 13 ->
          getr regs' x = getr regs x).
Proof.
  intros regs mem rom c r p ra Hc Hr Hp H10 H11 H12 H1.
  destruct (Z.eq_dec c 0) as [Hc0 | Hc0].
  - (* closeTime = 0: the branch at 11154 is taken, straight to the return *)
    subst c. exists regs. split; [| split].
    + stepb step_beq_tk (FA F_11154) D_11154.
      { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
      stepjr (FA F_11178) D_11178 ra ltac:(exact H1).
      apply mst_refl.
    + rewrite H10. reflexivity.
    + intros; reflexivity.
  - (* closeTime <> 0: round, then take the larger of the two *)
    assert (Hne : c_eq (getr regs 10) (getr regs 0) = false).
    { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb.
      apply Z.eqb_neq. rewrite Z.mod_small by exact Hc.
      rewrite Z.mod_small by (unfold two32; lia). exact Hc0. }
    assert (Hc' : (0 < c < two32)%Z) by (clear - Hc Hc0; lia).
    assert (R10 : reg_get regs 10 = sx32 c) by (rewrite <- H10; symmetry; apply getr_nz; reg_neq_tac).
    assert (R11 : reg_get regs 11 = sx32 r) by (rewrite <- H11; symmetry; apply getr_nz; reg_neq_tac).
    assert (R12 : reg_get regs 12 = sx32 p) by (rewrite <- H12; symmetry; apply getr_nz; reg_neq_tac).
    assert (Hrne : c_eq (getr regs 11) (getr regs 0) = false).
    { rewrite H11, getr_zero, <- sx32_zero, sx32_eqb.
      apply Z.eqb_neq. rewrite Z.mod_small by lia.
      rewrite Z.mod_small by (unfold two32; lia). lia. }
    pose proof (rounded_value c r Hc' Hr) as VX.
    pose proof (next_value p) as VQ.
    pose proof (round_close_time_range c r) as Hrr.
    assert (Heff : eff_close_time c r p
                   = Z.max (round_close_time c r) ((p + 1) mod two32)).
    { unfold eff_close_time.
      destruct (c =? 0)%Z eqn:E; [apply Z.eqb_eq in E; contradiction | reflexivity]. }
    assert (Hcmp : c_ltu (sx32 ((p + 1) mod two32)) (sx32 (round_close_time c r))
                   = ((p + 1) mod two32 <? round_close_time c r)%Z).
    { rewrite sx32_ltu. rewrite Z.mod_mod by discriminate.
      rewrite (Z.mod_small (round_close_time c r)) by exact Hrr. reflexivity. }
    destruct ((p + 1) mod two32 <? round_close_time c r)%Z eqn:Elt.
    + (* previous close + 1 is smaller: keep the rounded time *)
      eexists. split; [| split].
      * stepb step_beq_ft (FA F_11154) D_11154. { exact Hne. }
        stepb step_beq_ft (FA F_11158) D_11158. { exact Hrne. }
        stepi (FA F_1115c) D_1115c. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11160) D_11160. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11164) D_11164. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11168) D_11168. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        rewrite VX.
        stepi (FA F_1116c) D_1116c. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        rewrite VQ.
        stepb step_bltu_tk (FA F_11170) D_11170.
        { getr_resolve. exact Hcmp. }
        stepjr (FA F_11178) D_11178 ra ltac:(getr_resolve; exact H1).
        apply mst_refl.
      * getr_resolve. rewrite Heff. f_equal.
        apply Z.ltb_lt in Elt. clear - Elt. lia.
      * intros y Hy10 Hy11 Hy12 Hy13.
        rewrite !getr_other by assumption. reflexivity.
    + (* otherwise: the second after the previous close *)
      eexists. split; [| split].
      * stepb step_beq_ft (FA F_11154) D_11154. { exact Hne. }
        stepb step_beq_ft (FA F_11158) D_11158. { exact Hrne. }
        stepi (FA F_1115c) D_1115c. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11160) D_11160. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11164) D_11164. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        stepi (FA F_11168) D_11168. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        rewrite VX.
        stepi (FA F_1116c) D_1116c. getr_resolve. imm_norm. rewrite ?R10, ?R11, ?R12.
        rewrite VQ.
        stepb step_bltu_ft (FA F_11170) D_11170.
        { getr_resolve. exact Hcmp. }
        stepi (FA F_11174) D_11174. getr_resolve. rewrite v_addi_0.
        stepjr (FA F_11178) D_11178 ra ltac:(getr_resolve; exact H1).
        apply mst_refl.
      * getr_resolve. rewrite Heff. f_equal.
        apply Z.ltb_ge in Elt. clear - Elt. lia.
      * intros y Hy10 Hy11 Hy12 Hy13.
        rewrite !getr_other by assumption. reflexivity.
Qed.

Definition rounded35 (c r : Z) : Z :=
  if (r =? 0)%Z then c else round_close_time c r.

Definition effective35 (c r p : Z) : Z :=
  if (c =? 0)%Z then 0%Z else Z.max (rounded35 c r) ((p + 1) mod two32).

Theorem rounded_code : forall regs mem rom (c r : Z) (ra : word),
  (0 <= c < two32)%Z -> (0 <= r < two32)%Z ->
  getr regs 10 = sx32 c -> getr regs 11 = sx32 r -> getr regs 1 = ra ->
  exists regs',
    msteps segs (mkst regs 0x11138 mem rom) (mkst regs' (v_jalr ra 0) mem rom)
    /\ getr regs' 10 = sx32 (rounded35 c r)
    /\ (forall x : reg, x <> 10 -> x <> 11 -> x <> 12 -> getr regs' x = getr regs x).
Proof.
  intros regs mem rom c r ra Hc Hr H10 H11 H1.
  destruct (Z.eq_dec c 0) as [Ez|En].
  - subst c. exists regs. split; [| split].
    + stepb step_beq_tk (FA F_11138) D_11138.
      { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
      stepjr (FA F_11150) D_11150 ra ltac:(exact H1). apply mst_refl.
    + unfold rounded35. destruct (r =? 0)%Z; exact H10.
    + intros; reflexivity.
  - assert (Hne : c_eq (getr regs 10) (getr regs 0) = false).
    { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb.
      apply Z.eqb_neq. rewrite Z.mod_small by exact Hc.
      rewrite Z.mod_small by (unfold two32; lia). exact En. }
    destruct (Z.eq_dec r 0) as [Er|Er].
    + subst r. exists regs. split; [|split].
      * stepb step_beq_ft (FA F_11138) D_11138. { exact Hne. }
        stepb step_beq_tk (FA F_1113c) D_1113c.
        { rewrite H11, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
        stepjr (FA F_11150) D_11150 ra ltac:(exact H1). apply mst_refl.
      * exact H10.
      * intros; reflexivity.
    + assert (Hrne : c_eq (getr regs 11) (getr regs 0) = false).
      { rewrite H11, getr_zero, <- sx32_zero, sx32_eqb.
        apply Z.eqb_neq. rewrite Z.mod_small by exact Hr.
        rewrite Z.mod_small by (unfold two32; lia). exact Er. }
      assert (R10 : reg_get regs 10 = sx32 c) by (rewrite <- H10; symmetry; apply getr_nz; reg_neq_tac).
      assert (R11 : reg_get regs 11 = sx32 r) by (rewrite <- H11; symmetry; apply getr_nz; reg_neq_tac).
      eexists. split; [|split].
      * stepb step_beq_ft (FA F_11138) D_11138. { exact Hne. }
        stepb step_beq_ft (FA F_1113c) D_1113c. { exact Hrne. }
        stepi (FA F_11140) D_11140. getr_resolve. imm_norm. rewrite ?R10, ?R11.
        stepi (FA F_11144) D_11144. getr_resolve. imm_norm. rewrite ?R10, ?R11.
        stepi (FA F_11148) D_11148. getr_resolve. imm_norm. rewrite ?R10, ?R11.
        stepi (FA F_1114c) D_1114c. getr_resolve. imm_norm. rewrite ?R10, ?R11.
        rewrite (rounded_value c r) by lia.
        stepjr (FA F_11150) D_11150 ra ltac:(getr_resolve; exact H1).
        apply mst_refl.
      * getr_resolve. unfold rounded35. rewrite (proj2 (Z.eqb_neq _ _) Er). reflexivity.
      * intros y Hx Hy Hz. rewrite !getr_other by assumption. reflexivity.
Qed.

Theorem effective_code : forall regs mem rom (c r p : Z) (ra : word),
  (0 <= c < two32)%Z -> (0 <= r < two32)%Z -> (0 <= p < two32)%Z ->
  getr regs 10 = sx32 c -> getr regs 11 = sx32 r -> getr regs 12 = sx32 p ->
  getr regs 1 = ra ->
  exists regs',
    msteps segs (mkst regs 0x11154 mem rom) (mkst regs' (v_jalr ra 0) mem rom)
    /\ getr regs' 10 = sx32 (effective35 c r p)
    /\ (forall x : reg, x <> 10 -> x <> 11 -> x <> 12 -> x <> 13 ->
          getr regs' x = getr regs x).
Proof.
  intros regs mem rom c r p ra Hc Hr Hp H10 H11 H12 H1.
  destruct (Z.eq_dec r 0) as [Er|Er].
  2: { unfold effective35, rounded35. rewrite (proj2 (Z.eqb_neq _ _) Er).
       apply effective_positive; try assumption; lia. }
  subst r.
  destruct (Z.eq_dec c 0) as [Ez|En].
  - subst c. exists regs. split; [|split].
    + stepb step_beq_tk (FA F_11154) D_11154.
      { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
      stepjr (FA F_11178) D_11178 ra ltac:(exact H1). apply mst_refl.
    + exact H10.
    + intros; reflexivity.
  - assert (Hne : c_eq (getr regs 10) (getr regs 0) = false).
    { rewrite H10, getr_zero, <- sx32_zero, sx32_eqb.
      apply Z.eqb_neq. rewrite Z.mod_small by exact Hc.
      rewrite Z.mod_small by (unfold two32; lia). exact En. }
    assert (R10 : reg_get regs 10 = sx32 c) by (rewrite <- H10; symmetry; apply getr_nz; reg_neq_tac).
    assert (R12 : reg_get regs 12 = sx32 p) by (rewrite <- H12; symmetry; apply getr_nz; reg_neq_tac).
    assert (Heff : effective35 c 0 p = Z.max c ((p+1) mod two32)).
    { unfold effective35, rounded35. rewrite (proj2 (Z.eqb_neq _ _) En). reflexivity. }
    assert (Hcmp : c_ltu (sx32 ((p + 1) mod two32)) (sx32 c)
                   = ((p + 1) mod two32 <? c)%Z).
    { rewrite sx32_ltu. rewrite Z.mod_mod by discriminate.
      rewrite (Z.mod_small c) by exact Hc. reflexivity. }
    destruct ((p + 1) mod two32 <? c)%Z eqn:Elt.
    + eexists. split; [|split].
      * stepb step_beq_ft (FA F_11154) D_11154. { exact Hne. }
        stepb step_beq_tk (FA F_11158) D_11158.
        { rewrite H11, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
        stepi (FA F_1116c) D_1116c. getr_resolve. imm_norm. rewrite ?R12, next_value.
        stepb step_bltu_tk (FA F_11170) D_11170.
        { getr_resolve. rewrite ?R10. exact Hcmp. }
        stepjr (FA F_11178) D_11178 ra ltac:(getr_resolve; exact H1).
        apply mst_refl.
      * getr_resolve. rewrite ?R10, Heff. f_equal. apply Z.ltb_lt in Elt. lia.
      * intros y Hy10 Hy11 Hy12 Hy13. rewrite !getr_other by assumption. reflexivity.
    + eexists. split; [|split].
      * stepb step_beq_ft (FA F_11154) D_11154. { exact Hne. }
        stepb step_beq_tk (FA F_11158) D_11158.
        { rewrite H11, getr_zero, <- sx32_zero, sx32_eqb. reflexivity. }
        stepi (FA F_1116c) D_1116c. getr_resolve. imm_norm. rewrite ?R12, next_value.
        stepb step_bltu_ft (FA F_11170) D_11170.
        { getr_resolve. rewrite ?R10. exact Hcmp. }
        stepi (FA F_11174) D_11174. getr_resolve. rewrite v_addi_0.
        stepjr (FA F_11178) D_11178 ra ltac:(getr_resolve; exact H1).
        apply mst_refl.
      * getr_resolve. rewrite Heff. f_equal. apply Z.ltb_ge in Elt. lia.
      * intros y Hy10 Hy11 Hy12 Hy13. rewrite !getr_other by assumption. reflexivity.
Qed.

(** Connect the functional result to protocol properties under the documented
    legal resolutions, non-epoch input and unsaturated prior time. *)
Theorem effective_boundary : forall regs mem rom (c r p : Z) (ra : word),
  (0 < c < two32)%Z -> In r resolutions -> (0 <= p < two32 - 1)%Z ->
  getr regs 10 = sx32 c -> getr regs 11 = sx32 r -> getr regs 12 = sx32 p ->
  getr regs 1 = ra ->
  exists regs' v,
    msteps segs (mkst regs 0x11154 mem rom) (mkst regs' (v_jalr ra 0) mem rom)
    /\ getr regs' 10 = sx32 v /\ (p < v < two32)%Z
    /\ (v = (p + 1)%Z \/ ((v mod r = 0)%Z /\ (c - r/2 <= v <= c + r/2)%Z)).
Proof.
  intros regs mem rom c r p ra Hc Hr Hp H10 H11 H12 H1.
  assert (Hres : (0 < r < two32)%Z).
  { clear - Hr. legal_resolution Hr; unfold two32; lia. }
  destruct (effective_positive regs mem rom c r p ra ltac:(lia) Hres ltac:(lia)
    H10 H11 H12 H1) as [regs' [steps [ret _]]].
  exists regs', (eff_close_time c r p).
  split; [exact steps |]. split; [exact ret |]. split.
  - split; [exact (eff_after_prior c r p Hc Hp) | exact (proj2 (eff_range c r p))].
  - exact (eff_on_boundary c r p Hr Hc Hp).
Qed.

End Code.
Goal True.
  idtac "<rounded_code>".
  Print Assumptions rounded_code.
  idtac "</rounded_code>".
  idtac "<effective_code>".
  Print Assumptions effective_code.
  idtac "</effective_code>".
  idtac "<effective_boundary>".
  Print Assumptions effective_boundary.
  idtac "</effective_boundary>".
Abort.
