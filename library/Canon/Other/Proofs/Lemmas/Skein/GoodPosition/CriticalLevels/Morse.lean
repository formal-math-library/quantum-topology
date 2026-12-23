import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Crit
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Non-degenerate critical times by tilting the levels

The levels over a strip are tilted by a small linear form of the places, cut off near the sides.
For almost every form all critical times become non-degenerate.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The linear form of a place with coefficients `v`. -/
def tiltForm (v : ℝ × ℝ) (P : ℂ) : ℝ := v.1 * P.re + v.2 * P.im

/-- Coordinates with the level tilted by the form of `v` of the place, cut off by `w`. -/
def tiltCoords (w : ℝ → ℝ) (v : ℝ × ℝ) (p : (ℝ × ℂ) × (ℝ × ℂ)) : (ℝ × ℂ) × (ℝ × ℂ) :=
  ((p.1.1 + w p.1.1 * tiltForm v p.1.2, p.1.2),
    (p.2.1 * (1 + deriv w p.1.1 * tiltForm v p.1.2) + w p.1.1 * tiltForm v p.2.2, p.2.2))

/-- The values `v` for which `x + v₁ p + v₂ q` has a zero with zero derivative where `p` does not
vanish are a null set. -/
lemma null_of_double_zero (x p q : ℝ → ℝ) (S : Set ℝ)
    (hx : ∀ s ∈ S, DifferentiableAt ℝ x s) (hp : ∀ s ∈ S, DifferentiableAt ℝ p s)
    (hq : ∀ s ∈ S, DifferentiableAt ℝ q s) :
    volume {v : ℝ × ℝ | ∃ s ∈ S, p s ≠ 0 ∧ x s + v.1 * p s + v.2 * q s = 0 ∧
      deriv x s + v.1 * deriv p s + v.2 * deriv q s = 0} = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set T : Set (ℝ × ℝ) := {z | z.1 ∈ S ∧ p z.1 ≠ 0 ∧
    deriv x z.1 + z.2 * deriv q z.1 = (x z.1 + z.2 * q z.1) / p z.1 * deriv p z.1}
  set f : ℝ × ℝ → ℝ × ℝ := fun z => (-((x z.1 + z.2 * q z.1) / p z.1), z.2)
  have hd : ∀ z ∈ T, DifferentiableAt ℝ f z := fun z hz => by
    have h₁ : ∀ g : ℝ → ℝ, DifferentiableAt ℝ g z.1 →
        DifferentiableAt ℝ (fun z : ℝ × ℝ => g z.1) z := fun g hg => hg.comp z differentiableAt_fst
    have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) z := differentiableAt_snd
    have hnum : DifferentiableAt ℝ (fun z : ℝ × ℝ => x z.1 + z.2 * q z.1) z :=
      (h₁ x (hx _ hz.1)).add (hsnd.mul (h₁ q (hq _ hz.1)))
    have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ => (p z.1)⁻¹) z :=
      (differentiableAt_inv hz.2.1).comp z (h₁ p (hp _ hz.1))
    exact DifferentiableAt.prodMk
      ((hnum.mul hden).congr_of_eventuallyEq (.of_forall fun _ => div_eq_mul_inv _ _)).fun_neg hsnd
  refine measure_mono_null (t := f '' T) (fun v ⟨s, hs, hp0, h₀, h₁⟩ => ⟨(s, v.2), ?_, ?_⟩)
    (null_image_of_not_surjective volume le_rfl f hd fun z hz hsurj => ?_)
  · refine ⟨hs, hp0, ?_⟩
    rw [show x s + v.2 * q s = -v.1 * p s by linarith, mul_div_cancel_right₀ _ hp0]
    linarith
  · refine Prod.ext ?_ rfl
    show -((x s + v.2 * q s) / p s) = v.1
    rw [show x s + v.2 * q s = -v.1 * p s by linarith, mul_div_cancel_right₀ _ hp0, neg_neg]
  · have hinj := LinearMap.injective_iff_surjective.2
      (show Surjective (fderiv ℝ f z).toLinearMap from hsurj)
    have h := (hd z hz).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, z.2)) z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    have h0 : HasDerivAt (fun s => f (s, z.2)) 0 z.1 := by
      refine (((((hx _ hz.1).hasDerivAt.add ((hq _ hz.1).hasDerivAt.const_mul z.2)).div
        (hp _ hz.1).hasDerivAt hz.2.1).neg).prodMk (hasDerivAt_const z.1 z.2)).congr_deriv ?_
      refine Prod.ext ?_ rfl
      show -(((deriv x z.1 + z.2 * deriv q z.1) * p z.1 -
        (x z.1 + z.2 * q z.1) * deriv p z.1) / p z.1 ^ 2) = (0 : ℝ)
      rw [hz.2.2]
      field_simp [hz.2.1]
      ring
    have := hinj ((h.unique h0).trans (map_zero (fderiv ℝ f z).toLinearMap).symm)
    simp at this

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m} {ι : Type*} [Finite ι] [DecidableEq ι]
  {B : ι → LevelBand F} {V : Type*} {hb : Pairwise (Disjoint on fun e => (B e).range)}
  {v : StatedTangle F → V} {e : ι} {y y' : ℝ} {σ : Fin m × Bool → ℤˣ}

omit [Finite ι] [DecidableEq ι] in
/-- The times in the unit interval over a strip form a compact set, on which continuous functions
of the coordinates are bounded. -/
lemma IsTangle.isCompact_timesOver (hT : IsTangle γ) (b : LevelBand F) (a c : ℝ)
    (k : Fin n ⊕ Fin m) : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ (γ k s).proj.1 ∈ b.strip a c} :=
  isCompact_Icc.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (f := fun u => (γ k u).proj.1) (fun _ hs =>
      (hT.continuousWithinAt_base (Icc_subset_times k hs)).mono (Icc_subset_times k))
        isClosed_Icc (b.isClosed_strip a c)) inter_subset_left

/-- **Non-degenerate critical times**: a move that keeps the values and admissibility at two lines
makes all critical times between them non-degenerate. -/
theorem exists_isMorseOn (hP : IsStepInvariant B v) (hT : IsTangle γ) (hyy : y < y')
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ) :
    ∃ (δ : Strands F n m) (hT' : IsTangle δ), IsAdmissible B (lineLevels e y) δ ∧
      IsAdmissible B (lineLevels e y') δ ∧ IsMorseOn (B e) y y' δ ∧
      lineValue hb v e y hT σ = lineValue hb v e y hT' σ ∧
      lineValue hb v e y' hT σ = lineValue hb v e y' hT' σ := by
  set b := B e
  set Q : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ) := fun k u => b.coords (γ k u)
  set S : Fin n ⊕ Fin m → Set ℝ :=
    fun k => {s | s ∈ Icc (0 : ℝ) 1 ∧ (γ k s).proj.1 ∈ b.strip y y'}
  have hS : ∀ k, IsCompact (S k) := hT.isCompact_timesOver b y y'
  have hQ : ∀ k, ∀ s ∈ S k, ContDiffAt ℝ ∞ (Q k) s := fun k s hs =>
    hT.contDiffAt_coords (Icc_subset_times k hs.1) (b.strip_subset_range _ _ hs.2)
  have hV : ∀ k, ∀ s ∈ S k, ContinuousAt (deriv fun u => (Q k u).1) s := fun k s hs =>
    (((hQ k s hs).fst.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
      ).continuousAt.congr (.of_forall fun u => fderiv_apply_one_eq_deriv)
  have hfst : ∀ k, ∀ s ∈ S k, deriv (strandLevel b (γ k)) s = (deriv (fun u => (Q k u).1) s).1 :=
    fun k s hs =>
      (hT.coordVelocity_fst (Icc_subset_times k hs.1) (b.strip_subset_range _ _ hs.2)).symm
  -- the critical levels keep away from the sides
  set m₀ := (y + y') / 2
  set d := (y' - y) / 2
  obtain ⟨R, ⟨hR0, hRd⟩, hR⟩ : ∃ R ∈ Ioo 0 d, ∀ k, ∀ s ∈ S k,
      deriv (strandLevel b (γ k)) s = 0 → |strandLevel b (γ k) s - m₀| < R := by
    set Z : Fin n ⊕ Fin m → Set ℝ := fun k => {s | s ∈ S k ∧ (deriv (fun u => (Q k u).1) s).1 = 0}
    have hZ : IsCompact (⋃ k, (fun s => |(Q k s).1.1 - m₀|) '' Z k) := isCompact_iUnion fun k =>
      ((hS k).of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
        (f := fun s => (deriv (fun u => (Q k u).1) s).1)
        (fun s hs => (hV k s hs).fst.continuousWithinAt) (hS k).isClosed isClosed_singleton)
          inter_subset_left).image_of_continuousOn fun s hs =>
        ((((hQ k s hs.1).continuousAt.fst.fst).sub continuousAt_const).abs).continuousWithinAt
    have hlt : ∀ z ∈ ⋃ k, (fun s => |(Q k s).1.1 - m₀|) '' Z k, z < d := by
      intro z hz
      obtain ⟨k, s, ⟨hs, h0⟩, rfl⟩ := mem_iUnion.1 hz
      have hl := (b.mem_strip.1 hs.2).2
      obtain ⟨s₀, hs₀, hst⟩ :=
        hT.exists_sameTime_mem_Ico (Icc_subset_times k hs.1) (b.strip_subset_range _ _ hs.2)
      have hmem : (k, s₀) ∈ critTimes b y y' γ := by
        refine ⟨hs₀, hT.eq_of_sameTime hst ▸ hs.2, ?_⟩
        have hs₀' : s₀ ∈ times k := Icc_subset_times k (Ico_subset_Icc_self hs₀)
        rw [← hT.coordVelocity_fst hs₀' (hT.eq_of_sameTime hst ▸ b.strip_subset_range _ _ hs.2),
          ← hT.coordVelocity_eq b hst]
        exact h0
      have hne := hT.strandLevel_ne_of_isTransverseAt
        (isAdmissible_lineLevels.1 hA).2.transverse hmem
      have hne' := hT.strandLevel_ne_of_isTransverseAt
        (isAdmissible_lineLevels.1 hA').2.transverse hmem
      rw [show strandLevel b (γ (k, s₀).1) (k, s₀).2 = (Q k s).1.1 by
        simp only [strandLevel, Q, hT.eq_of_sameTime hst]] at hne hne'
      show |(Q k s).1.1 - m₀| < d
      rw [abs_lt]
      have h₁ := hl.1.lt_of_ne hne.symm
      have h₂ := hl.2.lt_of_ne hne'
      change y < (Q k s).1.1 at h₁
      change (Q k s).1.1 < y' at h₂
      constructor <;> simp only [m₀, d] <;> linarith
    have hd : 0 < d := half_pos (sub_pos.2 hyy)
    obtain ⟨M, hM, hMd⟩ :
        ∃ M, (∀ z ∈ ⋃ k, (fun s => |(Q k s).1.1 - m₀|) '' Z k, z ≤ M) ∧ M < d := by
      by_cases hne : (⋃ k, (fun s => |(Q k s).1.1 - m₀|) '' Z k).Nonempty
      · obtain ⟨M, hM, hmax⟩ := hZ.exists_isGreatest hne
        exact ⟨M, hmax, hlt M hM⟩
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne, hd⟩
    refine ⟨(max M 0 + d) / 2, ⟨by positivity, by linarith [max_lt hMd hd]⟩, fun k s hs h0 => ?_⟩
    have := hM _ (mem_iUnion.2 ⟨k, s, ⟨hs, (hfst k s hs) ▸ h0⟩, rfl⟩)
    linarith [show |strandLevel b (γ k) s - m₀| ≤ M from this, le_max_left M 0, max_lt hMd hd]
  set R' := (R + d) / 2
  obtain ⟨hRR', hR'd⟩ : R < R' ∧ R' < d := by constructor <;> simp only [R'] <;> linarith
  set w : ContDiffBump m₀ := ⟨R, R', hR0, hRR'⟩
  have hw1 : ∀ {x}, |x - m₀| ≤ R → w x = 1 := fun hx =>
    w.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hw0 : ∀ {x}, R' ≤ |x - m₀| → w x = 0 := fun hx =>
    w.zero_of_le_dist (by rwa [Real.dist_eq])
  have hdw0 : ∀ {x}, R' ≤ |x - m₀| → deriv w x = 0 := fun hx => by
    refine (IsLocalMin.deriv_eq_zero ?_)
    filter_upwards with z
    rw [hw0 hx]
    exact w.nonneg
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |deriv w x| ≤ C :=
    (((contDiff_infty_iff_deriv.1 w.contDiff).2.continuous.abs.bounded_above_of_compact_support
      (w.hasCompactSupport.deriv.comp_left abs_zero)).imp fun C h x =>
        (le_abs_self _).trans (h x))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- bounds over the strip
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ k, ∀ s ∈ S k,
      ‖(Q k s).1.2‖ ≤ M ∧ ‖(deriv (fun u => (Q k u).1) s).2‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_iUnion fun k => (hS k).image_of_continuousOn
      (f := fun s => ((Q k s).1.2, (deriv (fun u => (Q k u).1) s).2)) fun s hs =>
        ((hQ k s hs).continuousAt.fst.snd.prodMk (hV k s hs).snd).continuousWithinAt
      ).isBounded.exists_norm_le
    refine ⟨max M 1, lt_max_of_lt_right one_pos, fun k s hs => ?_⟩
    have := (hM _ (mem_iUnion.2 ⟨k, s, hs, rfl⟩)).trans (le_max_left M 1)
    exact ⟨(norm_fst_le ((Q k s).1.2, (deriv (fun u => (Q k u).1) s).2)).trans this,
      (norm_snd_le ((Q k s).1.2, (deriv (fun u => (Q k u).1) s).2)).trans this⟩
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ > (0 : ℝ), ∀ k, ∀ s ∈ S k, R ≤ |strandLevel b (γ k) s - m₀| →
      μ ≤ |(deriv (fun u => (Q k u).1) s).1| := by
    have hK : IsCompact (⋃ k, (fun s => |(deriv (fun u => (Q k u).1) s).1|) ''
        {s | s ∈ S k ∧ R ≤ |(Q k s).1.1 - m₀|}) := isCompact_iUnion fun k =>
      ((hS k).of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
        (f := fun s => |(Q k s).1.1 - m₀|) (fun s hs =>
          (((hQ k s hs).continuousAt.fst.fst.sub continuousAt_const).abs).continuousWithinAt)
        (hS k).isClosed isClosed_Ici) inter_subset_left).image_of_continuousOn fun s hs =>
        (hV k s hs.1).fst.abs.continuousWithinAt
    by_cases hne : (⋃ k, (fun s => |(deriv (fun u => (Q k u).1) s).1|) ''
        {s | s ∈ S k ∧ R ≤ |(Q k s).1.1 - m₀|}).Nonempty
    · obtain ⟨μ, hμ, hmin⟩ := hK.exists_isLeast hne
      obtain ⟨k, s, ⟨hs, hs'⟩, rfl⟩ := mem_iUnion.1 hμ
      refine ⟨_, abs_pos.2 fun h0 => ?_, fun k' s' hs₁ hs₂ =>
        hmin (mem_iUnion.2 ⟨k', s', ⟨hs₁, hs₂⟩, rfl⟩)⟩
      exact (hR k s hs ((hfst k s hs).trans h0)).not_ge hs'
    · exact ⟨1, one_pos, fun k s hs hs' =>
        absurd ⟨_, mem_iUnion.2 ⟨k, s, ⟨hs, hs'⟩, rfl⟩⟩ hne⟩
  -- the choice of the form
  set J : Fin n ⊕ Fin m → Set ℝ := fun k =>
    {s | s ∈ times k ∧ (γ k s).proj.1 ∈ b.range ∧ |strandLevel b (γ k) s - m₀| < R}
  set X₁ : Fin n ⊕ Fin m → ℝ → ℝ := fun k u => (deriv (fun u => (Q k u).1) u).1
  set P₁ : Fin n ⊕ Fin m → ℝ → ℝ := fun k u => (deriv (fun u => (Q k u).1) u).2.re
  set P₂ : Fin n ⊕ Fin m → ℝ → ℝ := fun k u => (deriv (fun u => (Q k u).1) u).2.im
  have hJ : ∀ k, ∀ s ∈ J k, DifferentiableAt ℝ (deriv fun u => (Q k u).1) s := fun k s hs =>
    ((((hT.contDiffAt_coords hs.1 hs.2.1).fst.fderiv_right (m := ∞) le_rfl).clm_apply
      contDiffAt_const).congr_of_eventuallyEq
        (.of_forall fun u => fderiv_apply_one_eq_deriv.symm)).differentiableAt (by simp)
  set bad := fun k => {u : ℝ × ℝ | ∃ s ∈ J k, (P₁ k s ≠ 0 ∨ P₂ k s ≠ 0) ∧
    X₁ k s + u.1 * P₁ k s + u.2 * P₂ k s = 0 ∧
    deriv (X₁ k) s + u.1 * deriv (P₁ k) s + u.2 * deriv (P₂ k) s = 0}
  have hnull : volume (⋃ k, bad k) = 0 := measure_iUnion_null fun k => by
    have h₁ := null_of_double_zero (X₁ k) (P₁ k) (P₂ k) (J k) (fun s hs => (hJ k s hs).fst)
      (fun s hs => Complex.reCLM.differentiableAt.comp s (hJ k s hs).snd)
      fun s hs => Complex.imCLM.differentiableAt.comp s (hJ k s hs).snd
    have h₂ := null_of_double_zero (X₁ k) (P₂ k) (P₁ k) (J k) (fun s hs => (hJ k s hs).fst)
      (fun s hs => Complex.imCLM.differentiableAt.comp s (hJ k s hs).snd)
      fun s hs => Complex.reCLM.differentiableAt.comp s (hJ k s hs).snd
    refine measure_mono_null ?_ (measure_union_null h₁
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).measure_preimage
        (NullMeasurableSet.of_null h₂) |>.trans h₂))
    rintro u ⟨s, hs, hne | hne, e₁, e₂⟩
    · exact .inl ⟨s, hs, hne, e₁, e₂⟩
    · refine .inr ⟨s, hs, hne, ?_, ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap] <;> linarith
  obtain ⟨u, hu, hugood⟩ := exists_mem_notMem_of_null (volume : Measure (ℝ × ℝ))
    (U := Metric.ball 0 (min (1 / (4 * M * (C + 1))) (μ / (8 * M)))) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by positivity)⟩ hnull
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff, lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)] at hu
  -- estimates
  have hform : ∀ (l : ℝ), l ∈ Icc (0 : ℝ) 1 → ∀ P : ℂ, ‖P‖ ≤ M →
      |tiltForm (l • u) P| ≤ 2 * M * ‖u‖ := fun l hl P hP => by
    have h₁ : |u.1| ≤ ‖u‖ := norm_fst_le u
    have h₂ : |u.2| ≤ ‖u‖ := norm_snd_le u
    have hl' : |l| ≤ 1 := abs_le.2 ⟨by linarith [hl.1], hl.2⟩
    calc |tiltForm (l • u) P| ≤ |l * u.1 * P.re| + |l * u.2 * P.im| := abs_add_le _ _
      _ = |l| * (|u.1| * |P.re| + |u.2| * |P.im|) := by simp only [abs_mul]; ring
      _ ≤ 1 * (‖u‖ * M + ‖u‖ * M) := by
          gcongr
          exacts [(Complex.abs_re_le_norm P).trans hP, (Complex.abs_im_le_norm P).trans hP]
      _ = 2 * M * ‖u‖ := by ring
  have hsmall : ∀ {ℓ : ℝ}, |ℓ| ≤ 2 * M * ‖u‖ → ∀ x, |deriv w x * ℓ| ≤ 1 / 2 := fun {ℓ} hℓ x => by
    rw [abs_mul]
    nlinarith [mul_le_mul (hC x) hℓ (abs_nonneg ℓ) hC0, norm_nonneg u]
  have hmono : ∀ {ℓ : ℝ}, |ℓ| ≤ 2 * M * ‖u‖ → StrictMono fun x => x + w x * ℓ := fun {ℓ} hℓ =>
    strictMono_of_deriv_pos fun x => by
      have hd : HasDerivAt (fun x => x + w x * ℓ) (1 + deriv w x * ℓ) x :=
        (hasDerivAt_id' x).add ((w.contDiff.differentiable (n := ∞) (by simp)
          x).hasDerivAt.mul_const ℓ)
      rw [hd.deriv]
      linarith [neg_le_of_abs_le (hsmall hℓ x)]
  -- the strip data
  have hper : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip y y' →
      ∃ s₀ ∈ S k, Q k s = Q k s₀ ∧
        deriv (fun u => (Q k u).1) s = deriv (fun u => (Q k u).1) s₀ := fun k s hs hm => by
    obtain ⟨s₀, hs₀, hst⟩ := exists_sameTime_mem_Icc hs
    exact ⟨s₀, ⟨hs₀, hT.eq_of_sameTime hst ▸ hm⟩, by simp only [Q, hT.eq_of_sameTime hst],
      hT.coordVelocity_eq b hst⟩
  have hsub : ∀ {x}, x ∈ Icc (m₀ - R') (m₀ + R') → x ∈ Icc y y' := fun hx => by
    constructor <;> simp only [m₀, d] at hx hR'd ⊢ <;> linarith [hx.1, hx.2]
  have hbounds : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip y y' →
      ‖(Q k s).1.2‖ ≤ M ∧ ‖(deriv (fun u => (Q k u).1) s).2‖ ≤ M := fun k s hs hm => by
    obtain ⟨s₀, hs₀, e₁, e₂⟩ := hper k s hs hm
    rw [e₁, e₂]
    exact hM k s₀ hs₀
  have hderiv : ∀ (l : ℝ) k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.range →
      HasDerivAt (fun x => (tiltCoords w (l • u) (Q k x)).1)
        (((deriv (fun u => (Q k u).1) s).1 *
          (1 + deriv w (Q k s).1.1 * tiltForm (l • u) (Q k s).1.2) +
          w (Q k s).1.1 * tiltForm (l • u) (deriv (fun u => (Q k u).1) s).2,
          (deriv (fun u => (Q k u).1) s).2) : ℝ × ℂ) s := by
    intro l k s hs hr
    have hd := ((hT.contDiffAt_coords (b := b) hs hr).fst.differentiableAt (by simp)).hasDerivAt
    have hx := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hd
    have hP := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hd
    have hℓ : HasDerivAt (fun x => tiltForm (l • u) (Q k x).1.2)
        (tiltForm (l • u) (deriv (fun u => (Q k u).1) s).2) s :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hP).const_mul _).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hP).const_mul _)
    refine ((hx.add (HasDerivAt.mul ((w.contDiff.differentiable (n := ∞) (by simp)
      (Q k s).1.1).hasDerivAt.comp s hx) hℓ)).prodMk hP).congr_deriv ?_
    refine Prod.ext ?_ rfl
    show _ + (_ * _ * _ + _) = _
    simp only [ContinuousLinearMap.coe_fst', Function.comp_apply]
    ring
  have hdata : ∀ l ∈ Icc (0 : ℝ) 1, IsStripData b (m₀ - R') (m₀ + R') γ
      fun k x => tiltCoords w (l • u) (Q k x) := by
    intro l hl
    have hout : ∀ {x : ℝ}, x ∉ Icc (m₀ - R') (m₀ + R') → R' ≤ |x - m₀| := fun {x} hx => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    refine ⟨fun k s hs hr => ?_, fun k s hs hr hm => ?_, fun i s => ?_, fun k s hs hm => ?_,
      fun k s hs hm => hT.height_mem hs, fun k k' s hs s' hs' hm hm' he => ?_, fun k s hs hm => ?_⟩
    · have hq := hT.contDiffAt_coords (b := b) (innerTimes_subset_times k hs) hr
      have hform' : ∀ {g : ℝ → ℂ}, ContDiffAt ℝ ∞ g s →
          ContDiffAt ℝ ∞ (fun x => tiltForm (l • u) (g x)) s := fun hg =>
        (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp s hg)).add
          (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp s hg))
      have hx := hq.fst.fst
      exact ((hx.add ((w.contDiff.contDiffAt.comp s hx).mul (hform' hq.fst.snd))).prodMk
        hq.fst.snd).prodMk ((((hq.snd.fst).mul (contDiffAt_const.add
          (((contDiff_infty_iff_deriv.1 w.contDiff).2.contDiffAt.comp s hx).mul
            (hform' hq.fst.snd)))).add
          ((w.contDiff.contDiffAt.comp s hx).mul (hform' hq.snd.snd))).prodMk hq.snd.snd)
    · have hx := hout fun hx => hm (b.mem_strip.2 ⟨hr, hx⟩)
      simp only [tiltCoords, Q, show w (b.coords (γ k s)).1.1 = 0 from hw0 hx,
        show deriv w (b.coords (γ k s)).1.1 = 0 from hdw0 hx, zero_mul, add_zero, mul_one]
    · simp only [Q, show γ (.inl i) (s + 1) = γ (.inl i) s from hT.loops.periodic i s]
    · have hm' : (γ k s).proj.1 ∈ b.strip y y' :=
        b.mem_strip.2 ⟨b.strip_subset_range _ _ hm, hsub (b.mem_strip.1 hm).2⟩
      obtain ⟨h₁, h₂⟩ : (Q k s).1.1 ∈ Icc (m₀ - R') (m₀ + R') := (b.mem_strip.1 hm).2
      have hmn := (hmono (hform l hl _ (hbounds k s hs hm').1)).monotone
      have e₁ := hmn h₁
      have e₂ := hmn h₂
      have hl₀ : R' ≤ |m₀ - R' - m₀| := by
        rw [sub_sub_cancel_left, abs_neg]
        exact le_abs_self _
      have hr₀ : R' ≤ |m₀ + R' - m₀| := by
        rw [add_sub_cancel_left]
        exact le_abs_self _
      simp only [hw0 hl₀, hw0 hr₀, zero_mul, add_zero] at e₁ e₂
      exact ⟨e₁, e₂⟩
    · obtain ⟨hr, hx⟩ := b.mem_strip.1 hm
      have hP : (Q k s).1.2 = (Q k' s').1.2 := (congrArg Prod.snd he :)
      have hX := congrArg Prod.fst he
      change (Q k s).1.1 + w (Q k s).1.1 * tiltForm (l • u) (Q k s).1.2 =
        (Q k' s').1.1 + w (Q k' s').1.1 * tiltForm (l • u) (Q k' s').1.2 at hX
      rw [← hP] at hX
      have hxe := (hmono (hform l hl _
        (hbounds k s hs (b.mem_strip.2 ⟨hr, hsub hx⟩)).1)).injective hX
      refine hT.sameTime_of_proj_eq hs hs' ?_
      rw [← b.thick_thickInv hr, ← b.thick_thickInv (b.strip_subset_range _ _ hm')]
      exact congrArg b.thick (Prod.ext hxe hP)
    · obtain ⟨hr, hx⟩ := b.mem_strip.1 hm
      have hst := innerTimes_subset_times k hs
      rw [(hderiv l k s hst hr).deriv]
      have hne : 1 + deriv w (Q k s).1.1 * tiltForm (l • u) (Q k s).1.2 ≠ 0 := by
        have := hsmall (hform l hl _ (hbounds k s hst (b.mem_strip.2 ⟨hr, hsub hx⟩)).1)
          (Q k s).1.1
        linarith [neg_le_of_abs_le this]
      have hlin := (b.linearIndependent_curve_iff (hT.contMDiffAt hs) hr).2 (hT.independent hs)
      refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
      have h₂ : p • (deriv (fun u => (Q k u).1) s).2 + q • (Q k s).2.2 = 0 :=
        congrArg Prod.snd hpq
      have h₁ := congrArg Prod.fst hpq
      have hℓ : p * tiltForm (l • u) (deriv (fun u => (Q k u).1) s).2 +
          q * tiltForm (l • u) (Q k s).2.2 = 0 := by
        have hre := congrArg Complex.re h₂
        have him := congrArg Complex.im h₂
        simp at hre him
        simp only [tiltForm]
        linear_combination (l • u).1 * hre + (l • u).2 * him
      refine LinearIndependent.pair_iff.1 hlin p q (Prod.ext ?_ h₂)
      simp only [tiltCoords, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h₁
      have h₃ : (p * (deriv (fun u => (Q k u).1) s).1 + q * (Q k s).2.1) *
          (1 + deriv w (Q k s).1.1 * tiltForm (l • u) (Q k s).1.2) = 0 := by
        linear_combination h₁ - w (Q k s).1.1 * hℓ
      simpa using (mul_eq_zero.1 h₃).resolve_right hne
  have hmix : ∀ l, mixCoords b γ (fun k x => tiltCoords w u (Q k x)) l =
      fun k x => tiltCoords w (l • u) (Q k x) := fun l => by
    funext k x
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [mixCoords, tiltCoords, tiltForm, Q] <;> ring
  have h1 : IsStripData b (m₀ - R') (m₀ + R') γ fun k x => tiltCoords w u (Q k x) := by
    simpa using hdata 1 ⟨zero_le_one, le_rfl⟩
  have hn : y ∉ Icc (m₀ - R') (m₀ + R') := fun h => by simp only [m₀, d] at h hR'd; linarith [h.1]
  have hn' : y' ∉ Icc (m₀ - R') (m₀ + R') := fun h => by simp only [m₀, d] at h hR'd; linarith [h.2]
  refine ⟨_, h1.isTangle hT, fun i => h1.isAdmissibleAt hT (hA i) (disjoint_line_strip hb hn i),
    fun i => h1.isAdmissibleAt hT (hA' i) (disjoint_line_strip hb hn' i), ?_,
    lineValue_strip hP hn hT (fun l hl => hmix l ▸ hdata l hl) hA h1 σ,
    lineValue_strip hP hn' hT (fun l hl => hmix l ▸ hdata l hl) hA' h1 σ⟩
  -- the critical times
  rintro ⟨k, s⟩ ⟨hI, hm, hd⟩
  have hs := Icc_subset_times k (Ico_subset_Icc_self hI)
  obtain ⟨hr, hlev⟩ := (h1.mem_strip_iff hs).1 hm
  have hi := hT.mem_innerTimes hs (b.isInteriorPoint hr)
  have hδ : strandLevel b
      (stripStrands b (m₀ - R') (m₀ + R') (fun k x => tiltCoords w u (Q k x)) γ k) =ᶠ[𝓝 s]
      fun x => (tiltCoords w u (Q k x)).1.1 :=
    (h1.eventually_eq_point hT hi hr).mono fun x hx => by
      rw [strandLevel, h1.coords_eq (innerTimes_subset_times k hx.1) hx.2.1]
  have hX : HasDerivAt (fun x => (tiltCoords w u (Q k x)).1.1)
      ((deriv (fun u => (Q k u).1) s).1 * (1 + deriv w (Q k s).1.1 * tiltForm u (Q k s).1.2) +
        w (Q k s).1.1 * tiltForm u (deriv (fun u => (Q k u).1) s).2) s := by
    have h := hderiv 1 k s hs hr
    rw [one_smul] at h
    exact (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s h
  change deriv (strandLevel b _) s = 0 at hd
  rw [hδ.deriv_eq, hX.deriv] at hd
  -- the level of the time lies where the cut-off is one
  have hmS : (γ k s).proj.1 ∈ b.strip y y' := by
    by_cases hm₁ : (γ k s).proj.1 ∈ b.strip (m₀ - R') (m₀ + R')
    · exact b.mem_strip.2 ⟨hr, hsub (b.mem_strip.1 hm₁).2⟩
    · rw [h1.eq_coords k s hs hr hm₁] at hlev
      exact b.mem_strip.2 ⟨hr, hlev⟩
  have hsS : s ∈ S k := ⟨Ico_subset_Icc_self hI, hmS⟩
  have hf₁ := hform 1 ⟨zero_le_one, le_rfl⟩ _ (hM k s hsS).1
  have hf₂ := hform 1 ⟨zero_le_one, le_rfl⟩ _ (hM k s hsS).2
  rw [one_smul] at hf₁ hf₂
  have hlt : |strandLevel b (γ k) s - m₀| < R := lt_of_not_ge fun hge => by
    have h₁ := hμ k s hsS hge
    have h₂ : 1 / 2 ≤ |1 + deriv w (Q k s).1.1 * tiltForm u (Q k s).1.2| :=
      le_trans (by linarith [neg_le_of_abs_le (hsmall hf₁ (Q k s).1.1)]) (le_abs_self _)
    have h₃ : |w (Q k s).1.1 * tiltForm u (deriv (fun u => (Q k u).1) s).2| ≤ 2 * M * ‖u‖ := by
      rw [abs_mul, abs_of_nonneg w.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) w.le_one).trans hf₂
    have h₄ := congrArg abs (eq_neg_of_add_eq_zero_left hd)
    rw [abs_neg, abs_mul] at h₄
    nlinarith [mul_le_mul h₁ h₂ (by norm_num) (abs_nonneg _), norm_nonneg u]
  have hJs : s ∈ J k := ⟨hs, hr, hlt⟩
  have hc : ContinuousAt (fun x => (Q k x).1.1) s :=
    (hT.contDiffAt_coords hs hr).continuousAt.fst.fst
  have hev : deriv (strandLevel b
      (stripStrands b (m₀ - R') (m₀ + R') (fun k x => tiltCoords w u (Q k x)) γ k)) =ᶠ[𝓝 s]
      fun x => X₁ k x + u.1 * P₁ k x + u.2 * P₂ k x := by
    refine hδ.deriv.trans ?_
    filter_upwards [(((hc.sub continuousAt_const).abs)).eventually_lt continuousAt_const hlt,
      h1.eventually_eq_point hT hi hr] with x hx hx'
    have hh := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x
      (hderiv 1 k x (innerTimes_subset_times k hx'.1) hx'.2.1)
    have hw' : deriv w (Q k x).1.1 = 0 := by
      refine ((show (w : ℝ → ℝ) =ᶠ[𝓝 (Q k x).1.1] fun _ => 1 from ?_).deriv_eq).trans
        (deriv_const _ _)
      filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const
        hx] with z hz
      exact hw1 (le_of_lt hz)
    simp only [ContinuousLinearMap.coe_fst', one_smul, Function.comp_def] at hh
    rw [hh.deriv, hw', hw1 (le_of_lt hx)]
    simp only [X₁, P₁, P₂, tiltForm]
    ring
  show deriv (deriv (strandLevel b _)) s ≠ 0
  have hsum : HasDerivAt (fun x => X₁ k x + u.1 * P₁ k x + u.2 * P₂ k x)
      (deriv (X₁ k) s + u.1 * deriv (P₁ k) s + u.2 * deriv (P₂ k) s) s :=
    ((hJ k s hJs).fst.hasDerivAt.add
      ((Complex.reCLM.differentiableAt.comp s (hJ k s hJs).snd).hasDerivAt.const_mul u.1)).add
      ((Complex.imCLM.differentiableAt.comp s (hJ k s hJs).snd).hasDerivAt.const_mul u.2)
  rw [hev.deriv_eq, hsum.deriv]
  intro h2
  have e₁ : X₁ k s + u.1 * P₁ k s + u.2 * P₂ k s = 0 :=
    hev.self_of_nhds.symm.trans (hδ.deriv_eq.trans (hX.deriv.trans hd))
  refine hugood (mem_iUnion.2 ⟨k, s, hJs, ?_, e₁, h2⟩)
  by_contra! hne
  have hlin := ((b.linearIndependent_curve_iff (hT.contMDiffAt hi) hr).2
    (hT.independent hi)).ne_zero 0
  refine hlin (Prod.ext ?_ (Complex.ext hne.1 hne.2))
  show X₁ k s = 0
  simpa [hne.1, hne.2] using e₁

end Canon.Skein
