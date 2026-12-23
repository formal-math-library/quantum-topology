import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArcProperties
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePieces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The speed of the pieces of the probes

The arcs between two legs depend smoothly on the legs and on their interval of depths, which range
over a compact set. So a smooth function changes at a bounded rate along the pieces of the probes
of a graph model, whatever the numbers of their strands and meridians.
-/

noncomputable section

open Set Real Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space)

/-- A smooth function of space changes along a curve in a ball at most at a multiple of the speed
of the curve. -/
theorem exists_bound_deriv_comp {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ → Space) (τ : ℝ), DifferentiableAt ℝ q τ → ‖q τ‖ ≤ R →
      |deriv (fun u => G (q u)) τ| ≤ C * ‖deriv q τ‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q τ hq hR => ?_⟩
  have h : HasDerivAt (fun u => G (q u)) (fderiv ℝ G (q τ) (deriv q τ)) τ :=
    (hG.differentiable (by simp) (q τ)).hasFDerivAt.comp_hasDerivAt τ hq.hasDerivAt
  rw [h.deriv, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((hC _ (by simpa using hR)).trans (le_max_left _ _)) (norm_nonneg _))

/-- The legs of an arc and the start and the width of its interval of depths. -/
abbrev ArcData : Type := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

/-- The speed of a thin arc is bounded for legs in a bounded set of directions. -/
theorem exists_bound_deriv_pillowArc {c : ℝ} (hc : 0 < c) (ν r A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P Q : ℝ × ℝ, ∀ D ε : ℝ, IsArcInterval D ε → |P.1| ≤ A → |Q.1| ≤ A →
      |P.2| ≤ c / 2 → |Q.2| ≤ c / 2 → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖deriv (pillowArc c ν r P Q D ε) τ‖ ≤ B := by
  -- the first half, with the depth not folded at the middle
  let dep : ArcData × ℝ → ℝ := fun w => (1 - arcTurn w.2) * (5 / 2 - w.2 / 2) +
    arcTurn w.2 * (w.1.2.2.1 + w.1.2.2.2 * (9 * (2 * w.2 - 1) ^ 2))
  let Φ : ArcData × ℝ → Space := fun w =>
    fanPoint w.1.1 (dep w) ((1 - arcShare w.2) * legAngle w.1.1 + arcShare w.2 * legAngle w.1.2.1) +
      pillowHeight c ν r w.1.1.2 (dep w) • !₂[0, 0, 1]
  let U : Set (ArcData × ℝ) := {w | |w.1.1.2| < c}
  have hU : IsOpen U := isOpen_lt (f := fun w : ArcData × ℝ => |w.1.1.2|) (by fun_prop)
    continuous_const
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    intro w hw
    have hrad : ContDiff ℝ ∞ radialVector :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [radialVector] <;> fun_prop
    have hla : ContDiff ℝ ∞ legAngle := by
      show ContDiff ℝ ∞ fun P : ℝ × ℝ => P.1 + arctan (2 * P.2)
      exact contDiff_fst.add (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_snd))
    have hT : ContDiff ℝ ∞ arcTurn := by unfold arcTurn; fun_prop
    have hS : ContDiff ℝ ∞ arcShare := by unfold arcShare; fun_prop
    have hW : ContDiff ℝ ∞ legWeight := by unfold legWeight; fun_prop
    have hL : ContDiff ℝ ∞ legLevel := by unfold legLevel; fun_prop
    have hP : ContDiff ℝ ∞ legSpread := by unfold legSpread; fun_prop
    have hT' : ContDiff ℝ ∞ fun w : ArcData × ℝ => arcTurn w.2 := hT.comp contDiff_snd
    have hdep : ContDiff ℝ ∞ dep := ((contDiff_const.sub hT').mul (by fun_prop)).add
      (hT'.mul (by fun_prop))
    have hθ : ContDiff ℝ ∞ fun w : ArcData × ℝ =>
        (1 - arcShare w.2) * legAngle w.1.1 + arcShare w.2 * legAngle w.1.2.1 :=
      ((contDiff_const.sub (hS.comp contDiff_snd)).mul
        (hla.comp (contDiff_fst.comp contDiff_fst))).add ((hS.comp contDiff_snd).mul
          (hla.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))
    have hα : ContDiff ℝ ∞ fun w : ArcData × ℝ => w.1.1.1 := by fun_prop
    have hoff : ContDiff ℝ ∞ fun w : ArcData × ℝ => w.1.1.2 := by fun_prop
    have hfan : ContDiff ℝ ∞ fun w : ArcData × ℝ => fanPoint w.1.1 (dep w)
        ((1 - arcShare w.2) * legAngle w.1.1 + arcShare w.2 * legAngle w.1.2.1) :=
      ((((contDiff_const.sub (hW.comp hdep)).mul hdep).smul (hrad.comp hθ)).add
        (((hW.comp hdep).mul hdep).smul (hrad.comp hα))).add
        (((hW.comp hdep).mul (hoff.mul (hP.comp hdep))).smul
          (hrad.comp (hα.add contDiff_const)))
    have hsq : ContDiffAt ℝ ∞ (fun w : ArcData × ℝ => pillowHeight c ν r w.1.1.2 (dep w)) w :=
      contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul
        (ContDiffAt.sqrt (contDiffAt_const.sub
          ((((hL.comp hdep).mul hoff).div_const c).pow 2).contDiffAt)
            (radicand_pos hc hw (dep w)).ne'))))
    exact (hfan.contDiffAt.add (hsq.smul contDiffAt_const)).contDiffWithinAt
  let K : Set (ArcData × ℝ) := ((Icc (-A) A ×ˢ Icc (-(c / 2)) (c / 2)) ×ˢ
    (Icc (-A) A ×ˢ Icc (-(c / 2)) (c / 2)) ×ˢ (Icc 0 (1 / 8) ×ˢ Icc 0 (1 / 8))) ×ˢ Icc 0 (1 / 2)
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))).prod
      isCompact_Icc
  have hKU : K ⊆ U := fun w hw => by
    show |w.1.1.2| < c
    rw [abs_lt]
    obtain ⟨⟨⟨-, h, h'⟩, -⟩, -⟩ := hw
    constructor <;> linarith
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun w => fderiv ℝ Φ w ((0 : ArcData), (1 : ℝ)))
    (((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU).clm_apply continuousOn_const)
  have half : ∀ P Q : ℝ × ℝ, ∀ D ε : ℝ, IsArcInterval D ε → |P.1| ≤ A → |Q.1| ≤ A →
      |P.2| ≤ c / 2 → |Q.2| ≤ c / 2 → ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
        ‖deriv (pillowArc c ν r P Q D ε) τ‖ ≤ max B 0 := by
    intro P Q D ε h hP1 hQ1 hP2 hQ2 τ hτ
    set z : ArcData := (P, Q, (D, ε))
    have hmem : (z, τ) ∈ K := by
      refine ⟨⟨⟨abs_le.1 hP1, abs_le.1 hP2⟩, ⟨abs_le.1 hQ1, abs_le.1 hQ2⟩, ?_, ?_⟩, hτ⟩ <;>
        constructor <;> linarith [h.pos, h.gap_pos, h.le]
    have hev : pillowArc c ν r P Q D ε =ᶠ[𝓝 τ] fun u => Φ (z, u) := by
      filter_upwards [Iio_mem_nhds (show τ < 5 / 9 by linarith [hτ.2])] with u hu
      rcases le_or_gt u (1 / 2) with h2 | h2
      · simp only [Φ, dep, z, pillowArc, fanArc, arcLeg, arcDepth, if_pos h2,
          min_eq_left (show u ≤ 1 - u by linarith)]
      · have h49 : 4 / 9 ≤ u := by linarith
        have hT := (arcTurn_spec u).2.2.1 h49 (mem_Iio.1 hu).le
        have hle : D + ε * (9 * (2 * u - 1) ^ 2) ≤ 1 / 8 := by
          have hsq : 9 * (2 * u - 1) ^ 2 ≤ 1 := by nlinarith [mem_Iio.1 hu]
          linarith [h.le, mul_le_of_le_one_right h.gap_pos.le hsq]
        rw [(pillowArc_eq_of_mid h h49 (mem_Iio.1 hu).le).1, arcDepth, hT]
        simp [Φ, dep, z, hT, fanPoint_of_le _ _ hle, pillowHeight, pillowHalfHeight,
          (legLevel_spec _).2.1 (hle.trans (by norm_num))]
    have hd : HasDerivAt (fun u => Φ (z, u)) (fderiv ℝ Φ (z, τ) ((0 : ArcData), (1 : ℝ))) τ :=
      ((hΦ.differentiableOn (by simp) _ (hKU hmem)).differentiableAt
        (hU.mem_nhds (hKU hmem))).hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_const τ z).prodMk (hasDerivAt_id' τ))
    rw [hev.deriv_eq, hd.deriv]
    exact (hB _ hmem).trans (le_max_left _ _)
  refine ⟨max B 0, le_max_right _ _, fun P Q D ε h hP1 hQ1 hP2 hQ2 τ hτ => ?_⟩
  rcases le_or_gt τ (1 / 2) with h2 | h2
  · exact half P Q D ε h hP1 hQ1 hP2 hQ2 τ ⟨hτ.1, h2⟩
  have hev : pillowArc c ν r P Q D ε =ᶠ[𝓝 τ] fun u => pillowArc c ν r Q P D ε (1 - u) := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 2) < τ by linarith)
      (show τ < 3 / 2 by linarith [hτ.2])] with u hu
    exact ((pillowArc_symm h hu.1.le hu.2.le).1).symm
  rw [hev.deriv_eq, deriv_comp_const_sub, norm_neg]
  exact half Q P D ε h hQ1 hP1 hQ2 hP2 (1 - τ) ⟨by linarith [hτ.2], by linarith⟩

/-- The norm of a point of space is at most the sum of the sizes of its coordinates. -/
theorem norm_le_abs_add_abs_add_abs (x : Space) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

namespace GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o) {c : ℝ}

/-- Along the pieces of the probes of a narrow pillow a smooth function changes at a bounded
rate, whatever the numbers of strands and meridians. -/
theorem exists_speed_bound (hc : Γ.IsNarrow c) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Ico (0 : ℝ) 1,
      (∀ (a : Γ.Edge → ℕ) (x : Γ.StrandEnd a),
        |deriv (fun u => g (Γ.strandPiece c 1 1 x u).proj) τ| ≤ B) ∧
      (∀ (a : Γ.Edge → ℕ) (D : Γ.Diagram a) (p : Σ v, Fin (∑ j, Γ.portSizes a v j)),
        |deriv (fun u => g (Γ.arcPiece c 1 1 D p u).proj) τ| ≤ B) ∧
      ∀ (m : Γ.Edge → ℕ) (y : Σ e, Fin (m e)),
        |deriv (fun u => g (Γ.meridianPiece c m y u).proj) τ| ≤ B := by
  have hcoord : ∀ {q : ℝ → Space} {w : Space} {t : ℝ},
      (∀ i, HasDerivAt (fun s => q s i) (w i) t) → HasDerivAt q w t := fun h => by
    rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
    refine hasFDerivWithinAt_euclidean.2 fun i => ?_
    rw [hasFDerivWithinAt_univ]
    refine (h i).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hball : ∀ v, ContDiff ℝ ∞ fun q => g (Γ.ball v q) := fun v =>
    contMDiff_iff_contDiff.1 (hg.comp (Γ.isPositiveEmbedding_ball v).2.1)
  have htube : ∀ e, ContDiff ℝ ∞ fun q => g (Γ.tube e q) := fun e =>
    contMDiff_iff_contDiff.1 (hg.comp (Γ.isPositiveEmbedding_tube e).2.1)
  choose Cb hCb0 hCb using fun v => exists_bound_deriv_comp (hball v) 3
  choose Ct hCt0 hCt using fun e => exists_bound_deriv_comp (htube e) 4
  obtain ⟨A, hA⟩ := Finite.exists_le fun x : Γ.Edge × Bool => |Γ.portAngle x|
  obtain ⟨Ba, hBa0, hBa⟩ := exists_bound_deriv_pillowArc hc.pos 1 1 A
  have hst : ∀ u, |deriv smoothTransition u| ≤ 2 := fun u =>
    abs_le.2 ⟨by linarith [smoothTransition.monotone.deriv_nonneg (x := u)],
      deriv_smoothTransition_le_two u⟩
  set Bt := ∑ e, Ct e
  set Bb := ∑ v, Cb v
  have hBt : ∀ e, Ct e ≤ Bt := fun e =>
    Finset.single_le_sum (fun i _ => hCt0 i) (Finset.mem_univ e)
  have hBb : ∀ v, Cb v ≤ Bb := fun v =>
    Finset.single_le_sum (fun i _ => hCb0 i) (Finset.mem_univ v)
  have hBt0 : 0 ≤ Bt := Finset.sum_nonneg fun i _ => hCt0 i
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun i _ => hCb0 i
  refine ⟨Bt * 16 + Bb * Ba + Bt * (6 * π), by positivity,
    fun τ hτ => ⟨fun a x => ?_, fun a D p => ?_, fun m y => ?_⟩⟩
  · have hd : HasDerivAt (Γ.strandPoint c 1 1 x)
        ((-(endSign x.1.2 * (1 / 2 + 5 / 2 * (deriv smoothTransition (3 * τ - 1) * 3)))) •
          EuclideanSpace.single 0 1) τ := by
      have hs : HasDerivAt slabProgress (1 / 2 + 5 / 2 * (deriv smoothTransition (3 * τ - 1) * 3))
          τ := by
        have h1 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
          (3 * τ - 1)).hasDerivAt.comp τ (((hasDerivAt_id' τ).const_mul (3 : ℝ)).sub_const 1)
        exact ((((hasDerivAt_id' τ).div_const 2).const_add (-(3 / 2 : ℝ))).add
          (h1.const_mul (5 / 2))).congr_deriv (by ring)
      refine hcoord fun i => ?_
      fin_cases i
      · simpa [strandPoint, Pi.neg_def] using (hs.const_mul (endSign x.1.2)).neg
      · simpa [strandPoint] using hasDerivAt_const τ
          (-(endSign x.1.2 * strandOffset c x.1.2 x.2 / Γ.width))
      · simpa [strandPoint] using hasDerivAt_const τ
          (pillowHeight c 1 1 (strandOffset c x.1.2 x.2) 1 / Γ.width)
    obtain ⟨hbox, -⟩ := Γ.strandPoint_spec hc (ν := 1) (r := 1) (by norm_num) (by norm_num) x
      (Ico_subset_Icc_self hτ)
    have h := hCt x.1.1 (Γ.strandPoint c 1 1 x) τ hd.differentiableAt
      ((norm_le_abs_add_abs_add_abs _).trans (by linarith [hbox.1, hbox.2.1, hbox.2.2]))
    have hv : ‖deriv (Γ.strandPoint c 1 1 x) τ‖ ≤ 16 := by
      rw [hd.deriv, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_neg, norm_mul,
        Real.norm_eq_abs, (endSign_sq _).2, one_mul, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
        abs_of_pos (three_pos : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hst (3 * τ - 1)]
    refine (h.trans (mul_le_mul (hBt _) hv (norm_nonneg _) hBt0)).trans ?_
    linarith [mul_nonneg hBb0 hBa0,
      mul_nonneg hBt0 (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) pi_pos.le)]
  · obtain ⟨v, i⟩ := p
    set P := Γ.endLeg c (Γ.endAt v i)
    set Q := Γ.endLeg c (Γ.endAt v ((D v).rowMap i))
    set Dp := rowDepth i ((D v).rowMap i)
    set ε := rowGap (∑ j, Γ.portSizes a v j)
    have hI : IsArcInterval Dp ε := isArcInterval_row i ((D v).rowMap i)
    have hleg : ∀ k : Fin (∑ j, Γ.portSizes a v j), |(Γ.endLeg c (Γ.endAt v k)).1| ≤ A ∧
        |(Γ.endLeg c (Γ.endAt v k)).2| ≤ c / 2 := fun k => by
      refine ⟨hA (Γ.endAt v k).1, ?_⟩
      obtain ⟨h0, h1⟩ := strandOffset_mem hc.pos (Γ.endAt v k).1.2 (Γ.endAt v k).2
      show |strandOffset c _ _| ≤ _
      rw [← one_mul |strandOffset c _ _|, ← (endSign_sq (Γ.endAt v k).1.2).2, ← abs_mul,
        ← abs_neg, abs_of_pos h0]
      exact h1.le
    obtain ⟨hP1, hP2⟩ := hleg i
    obtain ⟨hQ1, hQ2⟩ := hleg ((D v).rowMap i)
    have hdiff : DifferentiableAt ℝ (pillowArc c 1 1 P Q Dp ε) τ :=
      ((contDiffOn_pillowArc hI hc.pos (Γ.endLeg_spec hc _).1
        (Γ.endLeg_spec hc _).1).1.contDiffAt
          (Ioo_mem_nhds (by linarith [hτ.1]) (by linarith [hτ.2]))).differentiableAt (by simp)
    obtain ⟨-, -, -, -, -, -, hnorm⟩ := Γ.pillowArc_row_spec hc (ν := 1) (r := 1) (by norm_num)
      (by norm_num) v i ((D v).rowMap i) (Ico_subset_Icc_self hτ) rfl rfl
    have h := hCb v (pillowArc c 1 1 P Q Dp ε) τ hdiff hnorm
    have hv := hBa P Q Dp ε hI hP1 hQ1 hP2 hQ2 τ (Ico_subset_Icc_self hτ)
    refine (h.trans (mul_le_mul (hBb _) hv (norm_nonneg _) hBb0)).trans ?_
    linarith [mul_nonneg hBt0 (show (0 : ℝ) ≤ 16 by norm_num),
      mul_nonneg hBt0 (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) pi_pos.le)]
  · obtain ⟨e, j⟩ := y
    have hw := Γ.width_pos
    set s := 3 / 4 * (8 * c / Γ.width) with hs_def
    have hs : |s| ≤ 3 / 2 := by
      rw [abs_of_nonneg (by have := hc.pos; positivity), hs_def]
      rw [← mul_div_assoc, div_le_iff₀ hw]
      linarith [hc.le_width]
    set q : ℝ → Space := fun t => !₂[meridianLevel j, -(s * Real.sin (2 * π * t)),
      c / (2 * Γ.width) + s * Real.cos (2 * π * t)]
    have hd : HasDerivAt q !₂[0, -(s * (Real.cos (2 * π * τ) * (2 * π))),
        s * (-Real.sin (2 * π * τ) * (2 * π))] τ := by
      have harg : HasDerivAt (fun t => 2 * π * t) (2 * π) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * π)
      refine hcoord fun i => ?_
      fin_cases i
      · simpa [q] using hasDerivAt_const τ (meridianLevel j)
      · simpa [q, Pi.neg_def] using ((harg.sin).const_mul s).neg
      · simpa [q] using ((harg.cos).const_mul s).const_add (c / (2 * Γ.width))
    have hsin : ∀ u, |s * Real.sin u| ≤ 3 / 2 ∧ |s * Real.cos u| ≤ 3 / 2 := fun u => by
      rw [abs_mul s, abs_mul s]
      exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one u)).trans hs,
        (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one u)).trans hs⟩
    have hq : ‖q τ‖ ≤ 4 := by
      refine (norm_le_abs_add_abs_add_abs _).trans ?_
      have hl : |meridianLevel j| ≤ 1 - 3 / 16 := by
        have hj : ((j : ℕ) : ℝ) + 1 ≤ m e := by exact_mod_cast j.isLt
        have h0 : 0 ≤ (((j : ℕ) : ℝ) + 1) / (m e + 1) := by positivity
        have h1 : (((j : ℕ) : ℝ) + 1) / (m e + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        rw [abs_le, meridianLevel]
        constructor <;> linarith
      have hcw : |c / (2 * Γ.width)| ≤ 1 / 8 := by
        rw [abs_of_nonneg (by have := hc.pos; positivity), div_le_iff₀ (by positivity)]
        linarith [hc.le_width]
      obtain ⟨a1, a2⟩ := hsin (2 * π * τ)
      have a3 := (abs_add_le (c / (2 * Γ.width)) (s * Real.cos (2 * π * τ))).trans
        (add_le_add hcw a2)
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, abs_neg]
      linarith
    have hv : ‖deriv q τ‖ ≤ 6 * π := by
      rw [hd.deriv]
      refine (norm_le_abs_add_abs_add_abs _).trans ?_
      obtain ⟨a1, a2⟩ := hsin (2 * π * τ)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, abs_zero, zero_add]
      rw [← mul_assoc, abs_neg, abs_mul (s * _) (2 * π), ← mul_assoc,
        abs_mul (s * _) (2 * π), mul_neg, abs_neg, abs_of_pos two_pi_pos, ← add_mul]
      nlinarith [pi_pos]
    have h := hCt e q τ hd.differentiableAt hq
    refine (h.trans (mul_le_mul (hBt _) hv (norm_nonneg _) hBt0)).trans ?_
    linarith [mul_nonneg hBb0 hBa0, mul_nonneg hBt0 (show (0 : ℝ) ≤ 16 by norm_num)]

end GraphModel

end Canon.Skein
