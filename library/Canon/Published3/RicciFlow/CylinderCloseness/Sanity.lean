/-
Tests for the closeness to the round cylinder.
-/
import Canon.Lemmas.Links3.Riemannian.MetricCloseness
import Canon.Lemmas.Links3.Riemannian.ParallelCurvature
import Canon.Lemmas.Links3.RicciFlow.CylinderCloseness
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Published3.RicciFlow.CylinderCloseness
import Canon.Published3.Riemannian.TensorInner.Sanity

/-!
# Tests for the closeness to the round cylinder

* Homotheties, which are the translations of the cylinder, preserve closeness.
* The cylinder of dimension `n` scaled by `c` is at distance `√n |c - 1|` from the cylinder, with
  any number of derivatives. The Euclidean metric is close to the cylinder near the radius `√2`
  only, and nowhere with its first derivatives.
* A tensor that is close to the cylinder is positive, and a metric that is close to it with two
  derivatives has a scalar curvature close to one.
* On a neck the rescaled metric is close to the cylinder, and embeddings of a standard neck for
  which it is close enough to the cylinder are necks.
* A tensor that jumps at a point is not close to the cylinder.
-/

namespace Published3.RicciFlow.CylinderClosenessSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle Set Metric
open Published3.Riemannian

section General

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U V : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} {k l : ℕ} {ε δ : ℝ}

/-- Closeness on a region gives closeness on the smaller regions, with fewer derivatives and up to
larger errors. -/
theorem isCloseToCylinder_mono (h : IsCloseToCylinder g U k ε) (hV : V ⊆ U) (hl : l ≤ k)
    (hδ : ε ≤ δ) : IsCloseToCylinder g V l δ := fun y hy h0 =>
  ⟨(h y (hV hy) h0).1.of_le (by exact_mod_cast hl),
    fun j hj => ((h y (hV hy) h0).2 j (hj.trans hl)).trans hδ⟩

/-- The round cylinder is smooth. -/
theorem contDiffAt_roundCylinder (hy : y ≠ 0) : ContDiffAt ℝ k
    (roundCylinder : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
  (contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))).smul contDiffAt_const

/-- The round cylinder is a Riemannian metric away from the origin. -/
private theorem isMetricOn_roundCylinder :
    _root_.Riemannian.IsMetricOn (roundCylinder (E := EuclideanSpace ℝ (Fin n))) {0}ᶜ :=
  _root_.Riemannian.Neck.isMetricOn_cylinder

/-- Homotheties are isometries of the cylinder. -/
private theorem sq_smul_roundCylinder {c : ℝ} (hc : c ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    c ^ 2 • roundCylinder (c • z) = roundCylinder z := by
  rw [roundCylinder, roundCylinder, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Homotheties preserve closeness: the metric `c² g(c y)` is the pull-back of `g` by the homothety
with the ratio `c`. -/
theorem isCloseToCylinder_homothety {c : ℝ} (hc : c ≠ 0) (h : IsCloseToCylinder g U k ε) :
    IsCloseToCylinder (fun y => c ^ 2 • g (c • y)) ((fun y => c • y) ⁻¹' U) k ε := by
  intro y hy h0
  obtain ⟨h1, h2⟩ := h (c • y) hy (smul_ne_zero hc h0)
  refine ⟨(h1.comp y (contDiff_const_smul c).contDiffAt).const_smul (c ^ 2), fun j hj =>
    (congrArg Real.sqrt (tensorNormSq_homothety hc (fun z _ I => ?_) j h0)).trans_le (h2 j hj)⟩
  rw [← sq_smul_roundCylinder hc z, ← smul_sub]
  rfl

/-- The components of the difference of a metric from the cylinder. -/
private noncomputable abbrev difference (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I z => (g z - roundCylinder z) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The distance of a multiple of the cylinder from the cylinder. -/
private theorem sqrt_tensorNormSq_difference {a : ℝ} (hy : y ≠ 0) (hg : g y = a • roundCylinder y) :
    √(tensorNormSq roundCylinder (difference g) y) = √n * |a - 1| := by
  have hm := isMetricOn_roundCylinder (n := n)
  have h1 := tensorNormSq_metric (hm.symm y) (hm.pos y hy)
  have h2 : tensorNormSq roundCylinder (difference g) y = (a - 1) ^ 2 * n := by
    rw [← h1, tensorNormSq, tensorNormSq, tensorInner, tensorInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [difference, hg, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]

/-- The covariant derivative of a multiple of the cylinder. -/
private theorem covariantDerivative_difference {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hy : y ≠ 0)
    (hφ : DifferentiableAt ℝ φ y) (hg : ∀ᶠ z in 𝓝 y, g z = φ z • roundCylinder z)
    (J : Fin 3 → Fin n) : covariantDerivative roundCylinder (difference g) J y =
      fderiv ℝ φ y (EuclideanSpace.single (J 0) 1) *
        roundCylinder y (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 2) 1) := by
  rw [covariantDerivative_mul_roundCylinder hy (hφ.sub_const 1) (hg.mono fun z hz I => by
    simp [difference, hz, sub_mul]), fderiv_sub_const]

/-- The cylinder scaled by `c` is at distance `√n |c - 1|` from the cylinder, with any number of
derivatives. -/
theorem isCloseToCylinder_smul_iff [NeZero n] {c : ℝ} : IsCloseToCylinder
    (fun y : EuclideanSpace ℝ (Fin n) => c • roundCylinder y) univ k ε ↔ √n * |c - 1| ≤ ε := by
  have h1 (j : ℕ) : ∀ z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), ∀ I,
      iteratedCovariantDerivative roundCylinder (difference fun y => c • roundCylinder y) (j + 1)
        I z = 0 := by
    induction j with
    | zero =>
      intro z hz I
      refine (covariantDerivative_difference (φ := fun _ => c) hz (differentiableAt_const _)
        (Filter.Eventually.of_forall fun _ => rfl) I).trans ?_
      simp
    | succ j ih =>
      exact fun z hz I =>
        ParallelCurvature.covariantDerivative_eq_zero isOpen_compl_singleton ih hz I
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    exact (sqrt_tensorNormSq_difference hy rfl).symm.trans_le
      ((h y (mem_univ y) hy).2 0 (Nat.zero_le k))
  · refine fun h y _ hy => ⟨(contDiffAt_roundCylinder hy).const_smul c, fun j _ => ?_⟩
    cases j with
    | zero => exact (sqrt_tensorNormSq_difference hy rfl).trans_le h
    | succ j =>
      rw [tensorNormSq_roundCylinder hy, Finset.sum_eq_zero fun I _ => by rw [h1 j y hy I]; simp,
        mul_zero, Real.sqrt_zero]
      exact (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans h

/-- The Euclidean metric is a multiple of the cylinder at each point. -/
private theorem flat_eq {f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : f = innerSL ℝ) (hy : y ≠ 0) : f = (‖y‖ ^ 2 / 2) • roundCylinder y := by
  have h0 := norm_ne_zero_iff.2 hy
  have h1 : ‖y‖ ^ 2 / 2 * (2 / ‖y‖ ^ 2) = 1 := by field_simp
  rw [hf, roundCylinder, smul_smul, h1, one_smul]

/-- On the sphere of the radius `r` the Euclidean metric is at distance `√n |r² / 2 - 1|` from the
cylinder. -/
theorem isCloseToCylinder_flat_iff [NeZero n] {r : ℝ} (hr : 0 < r) :
    IsCloseToCylinder (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) (sphere 0 r) 0 ε ↔
      √n * |r ^ 2 / 2 - 1| ≤ ε := by
  have key {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = r) : √(tensorNormSq roundCylinder
      (difference fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) y) = √n * |r ^ 2 / 2 - 1| :=
    hy ▸ sqrt_tensorNormSq_difference (norm_ne_zero_iff.1 (hy ▸ hr.ne'))
      (flat_eq rfl (norm_ne_zero_iff.1 (hy ▸ hr.ne')))
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hr.le
  refine ⟨fun h => ?_, fun h y hy _ => ⟨contDiffAt_const, fun j hj => ?_⟩⟩
  · exact (key hy).symm.trans_le ((h y (by simpa using hy)
      (norm_ne_zero_iff.1 (hy ▸ hr.ne'))).2 0 le_rfl)
  · obtain rfl := Nat.le_zero.1 hj
    exact (key (by simpa using hy)).trans_le h

/-- With its first derivatives the Euclidean metric is nowhere close to the cylinder. -/
theorem not_isCloseToCylinder_flat [NeZero n] (hε : ε < 1 / 2) (hy : y ∈ U) (h0 : y ≠ 0) :
    ¬ IsCloseToCylinder (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) U 1 ε := by
  intro h
  have hr : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have hn : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  -- the radius is greater than one
  have h1 := (sqrt_tensorNormSq_difference (g := fun _ => innerSL ℝ) h0
    (flat_eq rfl h0)).symm.trans_le ((h y hy h0).2 0 zero_le_one)
  have h2 : |‖y‖ ^ 2 / 2 - 1| < 1 / 2 :=
    ((le_mul_of_one_le_left (abs_nonneg _) hn).trans h1).trans_lt hε
  -- the first derivative
  have h3 (J : Fin 3 → Fin n) : covariantDerivative roundCylinder
      (difference fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) J y = y (J 0) *
        roundCylinder y (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 2) 1) := by
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / 2) (innerSL ℝ y) y := by
      refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 : ℝ)⁻¹).congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_inv_mul _ _)
      ext v
      simp
    rw [covariantDerivative_difference h0 hd.differentiableAt
      ((eventually_ne_nhds h0).mono fun z hz => flat_eq rfl hz), hd.fderiv]
    simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right]
  have h4 : 4 / ‖y‖ ^ 2 ≤ ∑ J, covariantDerivative roundCylinder
      (difference fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) J y ^ 2 := by
    let i : Fin n → Fin 3 → Fin n := fun a => ![a, 0, 0]
    have hi : Function.Injective i := fun a b hab => congrFun hab 0
    refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.map ⟨i, hi⟩) fun J => sq_nonneg _)
    have h5 : roundCylinder y (EuclideanSpace.single (0 : Fin n) 1) (EuclideanSpace.single 0 1) =
        2 / ‖y‖ ^ 2 := by
      simp [roundCylinder, innerSL_apply_apply ℝ]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, h3, i, Matrix.cons_val, h5, mul_pow,
      ← Finset.sum_mul]
    rw [← EuclideanSpace.real_norm_sq_eq]
    field_simp
    norm_num
  have h6 := (h y hy h0).2 1 le_rfl
  rw [Real.sqrt_le_iff, tensorNormSq_roundCylinder h0] at h6
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (‖y‖ ^ 2 / 2) ^ (2 + 1))
  have h8 : (‖y‖ ^ 2 / 2) ^ (2 + 1) * (4 / ‖y‖ ^ 2) = (‖y‖ ^ 2) ^ 2 / 2 := by
    field_simp
    ring
  rw [h8] at h7
  have h9 := h7.trans h6.2
  have h10 := (abs_lt.1 h2).1
  nlinarith [h6.1]

/-- A tensor that is close to the cylinder is positive. -/
theorem pos_of_isCloseToCylinder (h : IsCloseToCylinder g U k ε) (hε : ε < 1) (hy : y ∈ U)
    (h0 : y ≠ 0) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < g y v v := by
  have hm := isMetricOn_roundCylinder (n := n)
  have h1 := abs_toForm_le (hm.symm y) (hm.pos y h0) (difference g) ![v, v]
  have h2 : (difference g).toForm y ![v, v] = g y v v - roundCylinder y v v := by
    rw [CovariantTensor.toForm_apply, ← sub_apply, ← sub_apply, CovariantTensor.form_eq_sum,
      ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp [difference, mul_comm]
  have h3 := hm.pos y h0 v hv
  rw [h2, Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val, Real.mul_self_sqrt h3.le] at h1
  have h4 := mul_le_mul_of_nonneg_right ((h y hy h0).2 0 (Nat.zero_le k)) h3.le
  have h5 := (abs_le.1 (h1.trans h4)).1
  nlinarith

/-- A tensor that jumps at a point is not close to the cylinder, however small the jump. -/
theorem not_isCloseToCylinder_update [NeZero n] [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (hy : y ∈ U) (h0 : y ≠ 0) {b : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hb : b ≠ roundCylinder y) :
    ¬ IsCloseToCylinder (Function.update roundCylinder y b) U k ε := by
  intro h
  have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin n)) y
  exact hb (tendsto_nhds_unique (continuousAt_update_same.1 (h y hy h0).1.continuousAt)
    ((contDiffAt_roundCylinder h0 (k := 0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))

end General

section ThreeDimensions

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A metric that is close to the cylinder with two derivatives has a scalar curvature close to
one. -/
theorem exists_scalarCurvature_close {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (U : Set E3), _root_.Riemannian.IsMetricOn g U →
      IsCloseToCylinder g U 2 ε → ∀ y ∈ U, y ≠ 0 → |Riemannian.scalarCurvature g y - 1| ≤ η := by
  have hne : ∀ u ∈ sphere (0 : E3) 1, u ≠ 0 := fun u hu => ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  obtain ⟨r, hr, hnear⟩ := _root_.Riemannian.Surgery.exists_forall_scal_mem
    _root_.Riemannian.Neck.isMetricOn_cylinder (isCompact_sphere (0 : E3) 1) hne
    (isOpen_Ioo (a := 1 - η) (b := 1 + η)) fun u hu => by
      rw [_root_.Riemannian.Surgery.scal_cylinder (hne u hu)]
      constructor <;> linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le 3 2
  refine ⟨r / (C + 1), by positivity, fun g U hg h y hy h0 => ?_⟩
  have hc := norm_pos_iff.2 h0
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hcu : ‖y‖ • ‖y‖⁻¹ • y = y := smul_inv_smul₀ hc.ne' y
  have hmem : ‖y‖⁻¹ • y ∈ (fun z => ‖y‖ • z) ⁻¹' U := by rwa [mem_preimage, hcu]
  obtain ⟨hd, hscal⟩ := _root_.Riemannian.Surgery.scal_dilate hg hc.ne' hmem
  have h1 := hnear _ _ _ (by simpa using hu) hmem hd fun j hj => by
    have h2 := hC _ _ _ (isCloseToCylinder_homothety hc.ne' h) _ hmem
      (smul_ne_zero (inv_ne_zero hc.ne') h0) j hj
    rw [hu, one_pow, one_mul] at h2
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [hscal, hcu, scal_eq_scalarCurvature hg hy, mem_Ioo] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}

/-- On a neck the rescaled metric is close to the cylinder, with as many derivatives as the neck
has. -/
theorem exists_isCloseToCylinder_of_isNeck (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (ε Q : ℝ) (φ : E3 → M),
    IsNeck g ε Q φ → k ≤ 1 / ε →
      IsCloseToCylinder (fun z => Q • Riemannian.pullbackMetric g φ z) (standardNeck ε) k
        (C * ε) := by
  obtain ⟨C, hC0, hC⟩ := exists_isCloseToCylinder 3 k
  refine ⟨C, hC0, fun ε Q φ h hk => hC _ _ _ fun y hy _ => ⟨?_, fun j hj =>
    h.close y hy j ((Nat.cast_le.2 hj).trans hk)⟩⟩
  exact ((h.surgery.contDiffAt_pullback (standardNeck_eq_shell ▸ hy)).const_smul Q).of_le
    (by exact_mod_cast le_top)

/-- An embedding of a standard neck is a neck if the rescaled metric is close enough to the
cylinder. -/
theorem exists_isNeck_of_isCloseToCylinder {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (Q : ℝ) (φ : E3 → M),
    0 < Q → ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (standardNeck ε) → InjOn φ (standardNeck ε) →
      IsCloseToCylinder (fun z => Q • Riemannian.pullbackMetric g φ z) (standardNeck ε) ⌊1 / ε⌋₊ δ →
        IsNeck g ε Q φ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le 3 ⌊1 / ε⌋₊
  refine ⟨ε / (C + 1), by positivity, fun Q φ hQ h1 h2 h => ⟨hε, hQ, h1, h2, fun y hy k hk =>
    (hC _ _ _ h y hy hy.1 k (Nat.le_floor hk)).trans ?_⟩⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end ThreeDimensions

end Published3.RicciFlow.CylinderClosenessSanity
