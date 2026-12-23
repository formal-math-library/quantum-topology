/-
Invariant cut-off functions of the cusps of a group of isometries of hyperbolic space.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ExactDensity
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Cut-off functions of cusps

A partition of unity for a lattice of `ℂ` times a step in the height gives for each cusp a weight
whose translates under the group add up to a function of the height above the cusp and to zero
away from the cusps.  The integral of the lattice part is the area of the torus.

## Main definitions

* `VolumeConjecture.Expansion.latticeWeight w`: the partition of unity of a lattice.
* `VolumeConjecture.Expansion.cuspCutoff Γ H w T`: the invariant cut-off function.

## Main results

* `VolumeConjecture.Expansion.integral_latticeWeight`
* `VolumeConjecture.Expansion.cuspCutoff_moebius`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped MatrixGroups ComplexConjugate ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding IsCuspSystem cuspTranslation
  cuspTranslation_apply contDiffAt_coordinateMap coordinateMap_pos)

/-- A bump on the line whose translates by the integers add up to one. -/
def stepBump (a : ℝ) : ℝ :=
  Real.smoothTransition (a + 1) - Real.smoothTransition a

/-- The bump is smooth. -/
theorem contDiff_stepBump : ContDiff ℝ ∞ stepBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

/-- The bump is zero outside the interval from `-1` to `1`. -/
theorem stepBump_eq_zero {a : ℝ} (h : 1 ≤ |a|) : stepBump a = 0 := by
  rcases le_abs.1 h with h | h
  · rw [stepBump, Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [stepBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- At every point at most two of the translates of the bump by the integers are not zero. -/
theorem stepBump_add_eq_zero (a : ℝ) {n : ℤ} (hn : n ∉ ({-⌊a⌋, -⌊a⌋ - 1} : Finset ℤ)) :
    stepBump (a + n) = 0 := by
  have h0 := Int.floor_le a
  have h1 := Int.lt_floor_add_one a
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  refine stepBump_eq_zero (le_abs.2 ?_)
  rcases lt_trichotomy n (-⌊a⌋) with h | h | h
  · have h' : (n : ℝ) + 2 ≤ -(⌊a⌋ : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ -⌊a⌋)
    exact Or.inr (by linarith)
  · exact absurd h hn.1
  · have h' : -(⌊a⌋ : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : -⌊a⌋ + 1 ≤ n)
    exact Or.inl (by linarith)

/-- The translates of the bump by the integers add up to one. -/
theorem tsum_stepBump (a : ℝ) : ∑' n : ℤ, stepBump (a + n) = 1 := by
  have h0 := Int.floor_le a
  have h1 := Int.lt_floor_add_one a
  rw [tsum_eq_sum fun n hn => stepBump_add_eq_zero a hn, Finset.sum_pair (by omega)]
  simp only [stepBump, Int.cast_sub, Int.cast_neg, Int.cast_one]
  rw [Real.smoothTransition.one_of_one_le (x := a + -⌊a⌋ + 1) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := a + (-⌊a⌋ - 1)) (by linarith),
    show a + (-(⌊a⌋ : ℝ) - 1) + 1 = a + -⌊a⌋ by ring]
  ring

/-- The integral of the bump is one. -/
theorem integral_stepBump : ∫ a, stepBump a = 1 := by
  have hc := Real.smoothTransition.continuous
  have hi : ∀ u v : ℝ, IntervalIntegrable Real.smoothTransition volume u v := fun u v =>
    hc.intervalIntegrable u v
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1) fun a ha => ?_,
    ← intervalIntegral.integral_of_le (by norm_num)]
  · simp only [stepBump]
    rw [intervalIntegral.integral_sub ((hi 0 2).comp_add_right 1 |>.mono_set (by norm_num))
      (hi _ _), intervalIntegral.integral_comp_add_right (fun x => Real.smoothTransition x) 1]
    norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2)]
    have e1 : ∫ x in (1 : ℝ)..2, Real.smoothTransition x = 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => ?_]
      · norm_num
      · rw [uIcc_of_le (by norm_num)] at hx
        exact Real.smoothTransition.one_of_one_le hx.1
    have e2 : ∫ x in (-1 : ℝ)..0, Real.smoothTransition x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hx
        exact Real.smoothTransition.zero_of_nonpos hx.2
    rw [e1, e2]
    ring
  · simp only [mem_Ioc, not_and_or, not_lt, not_le] at ha
    refine stepBump_eq_zero (le_abs.2 ?_)
    rcases ha with ha | ha
    · exact Or.inr (by linarith)
    · exact Or.inl ha.le

/-- The determinant of a pair of complex numbers. -/
def pairDet (w : Fin 2 → ℂ) : ℝ :=
  (w 0).re * (w 1).im - (w 0).im * (w 1).re

/-- The map that sends two complex numbers to `1` and `i`. -/
def pairCoord (w : Fin 2 → ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨(z.re * (w 1).im - z.im * (w 1).re) / pairDet w,
    ((w 0).re * z.im - (w 0).im * z.re) / pairDet w⟩
  map_add' z z' := by apply Complex.ext <;> simp <;> ring
  map_smul' c z := by apply Complex.ext <;> simp <;> ring

/-- The first coordinate in a pair of complex numbers. -/
theorem pairCoord_re (w : Fin 2 → ℂ) (z : ℂ) :
    (pairCoord w z).re = (z.re * (w 1).im - z.im * (w 1).re) / pairDet w := rfl

/-- The second coordinate in a pair of complex numbers. -/
theorem pairCoord_im (w : Fin 2 → ℂ) (z : ℂ) :
    (pairCoord w z).im = ((w 0).re * z.im - (w 0).im * z.re) / pairDet w := rfl

/-- The coordinates of a point give it back. -/
theorem pairCoord_combination {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) (z : ℂ) :
    ((pairCoord w z).re : ℂ) * w 0 + ((pairCoord w z).im : ℂ) * w 1 = z := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, pairCoord_re, pairCoord_im] <;>
    field_simp <;> simp only [pairDet] <;> ring

/-- The coordinates of a point of the lattice are integers. -/
theorem pairCoord_lattice {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) (m n : ℤ) :
    pairCoord w (m * w 0 + n * w 1) = ⟨m, n⟩ := by
  apply Complex.ext <;>
    simp only [pairCoord_re, pairCoord_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero] <;>
    field_simp <;> simp only [pairDet] <;> ring

/-- The partition of unity of the lattice of two complex numbers. -/
def latticeWeight (w : Fin 2 → ℂ) (z : ℂ) : ℝ :=
  stepBump (pairCoord w z).re * stepBump (pairCoord w z).im

/-- The partition of unity is smooth. -/
theorem contDiff_latticeWeight (w : Fin 2 → ℂ) : ContDiff ℝ ∞ (latticeWeight w) :=
  (contDiff_stepBump.comp (Complex.reCLM.contDiff.comp
      (LinearMap.toContinuousLinearMap (pairCoord w)).contDiff)).mul
    (contDiff_stepBump.comp (Complex.imCLM.contDiff.comp
      (LinearMap.toContinuousLinearMap (pairCoord w)).contDiff))

/-- The support of the partition of unity lies in a disc. -/
theorem norm_le_of_latticeWeight_ne_zero {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) {z : ℂ}
    (h : latticeWeight w z ≠ 0) : ‖z‖ ≤ ‖w 0‖ + ‖w 1‖ := by
  rw [latticeWeight, mul_ne_zero_iff] at h
  have h1 : |(pairCoord w z).re| ≤ 1 := le_of_not_gt fun hh => h.1 (stepBump_eq_zero hh.le)
  have h2 : |(pairCoord w z).im| ≤ 1 := le_of_not_gt fun hh => h.2 (stepBump_eq_zero hh.le)
  rw [← pairCoord_combination hw z]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- The translates of the weight by the lattice add up to one. -/
theorem tsum_latticeWeight {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) (z : ℂ) :
    ∑' x : ℤ × ℤ, latticeWeight w (z + (x.1 * w 0 + x.2 * w 1)) = 1 := by
  have hs : ∀ a : ℝ, Summable fun n : ℤ => stepBump (a + n) := fun a =>
    summable_of_ne_finset_zero fun _ hn => stepBump_add_eq_zero a hn
  simp only [latticeWeight, map_add, pairCoord_lattice hw, Complex.add_re, Complex.add_im]
  set a := (pairCoord w z).re
  set b := (pairCoord w z).im
  rw [← (hs a).tsum_mul_tsum (hs b) ?_, tsum_stepBump, tsum_stepBump, one_mul]
  refine (hs a).mul_of_nonneg (hs b) ?_ ?_ <;>
    exact fun n => sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

/-- The integral of the weight is the area of a cell of the lattice. -/
theorem integral_latticeWeight {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) :
    ∫ z, latticeWeight w z = |pairDet w| := by
  have hdet : LinearMap.det (pairCoord w) = (pairDet w)⁻¹ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      Matrix.cons_val_zero, Matrix.cons_val_one, pairCoord_re, pairCoord_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    field_simp
    simp only [pairDet]
    ring
  set g : ℂ → ℝ := fun z => stepBump z.re * stepBump z.im with hg
  have hgc : Continuous g := (contDiff_stepBump.continuous.comp Complex.continuous_re).mul
    (contDiff_stepBump.continuous.comp Complex.continuous_im)
  have hmap : ∫ z, g z ∂(Measure.map (pairCoord w) volume) = ∫ z, latticeWeight w z :=
    integral_map (pairCoord w).continuous_of_finiteDimensional.measurable.aemeasurable
      hgc.aestronglyMeasurable
  have hone : ∫ z, g z = 1 := by
    have h := Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding (g := fun x : ℝ × ℝ =>
        stepBump x.1 * stepBump x.2)
    rw [show ∫ z, g z = _ from h, Measure.volume_eq_prod, integral_prod_mul,
      integral_stepBump, one_mul]
  rw [← hmap, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; exact inv_ne_zero hw),
    integral_smul_measure, hone, hdet, inv_inv, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    mul_one]

/-- The weight of a cusp: the partition of unity times a step in the height. -/
def cutoffWeight (H : SL(2, ℂ)) (w : Fin 2 → ℂ) (T : ℝ) (y : ℂ × ℝ) : ℝ :=
  latticeWeight w (coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).1 *
    Real.smoothTransition
      ((coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y).2 / T - 1)

/-- The weight of a cusp is of class two on the half-space. -/
theorem contDiffAt_cutoffWeight (H : SL(2, ℂ)) (w : Fin 2 → ℂ) (T : ℝ) {y : ℂ × ℝ}
    (hy : 0 < y.2) : ContDiffAt ℝ 2 (cutoffWeight H w T) y := by
  have h := contDiffAt_coordinateMap ((moebius H)⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) hy
  exact (((contDiff_latticeWeight w).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp y h.fst).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp y ((h.snd.div_const T).sub contDiffAt_const))

/-- The weight of a cusp is supported above the height, near the axis of the cusp. -/
theorem of_cutoffWeight_ne_zero {H : SL(2, ℂ)} {w : Fin 2 → ℂ} (hw : pairDet w ≠ 0) {T : ℝ}
    (hT : 0 < T) {p : UpperHalfSpace} (h : cutoffWeight H w T (coords p) ≠ 0) :
    ‖((moebius H)⁻¹ p).z‖ ≤ ‖w 0‖ + ‖w 1‖ ∧ T < ((moebius H)⁻¹ p).t := by
  rw [cutoffWeight, coordinateMap_coords, mul_ne_zero_iff] at h
  refine ⟨norm_le_of_latticeWeight_ne_zero hw h.1, lt_of_not_ge fun hle => h.2 ?_⟩
  exact Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hT]; exact hle)

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {U : Set UpperHalfSpace} {ι : Type*}
  [Fintype ι] {H : ι → SL(2, ℂ)} {ht : ι → ℝ} {w : ι → Fin 2 → ℂ} {T : ι → ℝ}

/-- The cut-off function of the cusps: the sum of the translates of the weights. -/
def cuspCutoff (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (H : ι → SL(2, ℂ))
    (w : ι → Fin 2 → ℂ) (T : ι → ℝ) : ℂ × ℝ → ℝ :=
  translateSum Γ fun y => ∑ i, cutoffWeight (H i) (w i) (T i) y

/-- The cut-off function is invariant under the group. -/
theorem cuspCutoff_smul (γ : Γ) (p : UpperHalfSpace) :
    cuspCutoff Γ H w T (coords (γ • p)) = cuspCutoff Γ H w T (coords p) :=
  translateSum_smul _ γ p

/-- Near a point the cut-off function is a finite sum of translated weights. -/
theorem exists_cuspCutoff_eq_sum (hu : IsUnfolding Γ U) (hsys : IsCuspSystem Γ H ht)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i) (p : UpperHalfSpace) :
    ∃ s : Finset Γ, (cuspCutoff Γ H w T =ᶠ[𝓝 (coords p)] fun y => ∑ γ ∈ s,
        ∑ i, cutoffWeight (H i) (w i) (T i)
          (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) ∧
      ∀ γ ∉ s, ∀ i, (fun y => cutoffWeight (H i) (w i) (T i)
          (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) =ᶠ[𝓝 (coords p)] 0 := by
  classical
  choose S hS hSmem using fun i =>
    hsys.exists_finite_smul hu i (‖w i 0‖ + ‖w i 1‖) (hT i) p
  set s : Finset Γ := Finset.univ.biUnion fun i => (hS i).toFinset.image fun γ => γ⁻¹ with hsdef
  have hev : ∀ᶠ y in 𝓝 (coords p), ∀ γ ∉ s, ∀ i, cutoffWeight (H i) (w i) (T i)
      (coordinateMap ((γ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) = 0 := by
    rw [← map_coords_nhds, eventually_map]
    filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq γ hγ i
    rw [coordinateMap_coords]
    by_contra hne
    obtain ⟨h1, h2⟩ := of_cutoffWeight_ne_zero (hw i) (hT i) hne
    refine hγ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2
      ⟨γ⁻¹, (hS i).mem_toFinset.2 (hSmem i q hq γ⁻¹ ?_ ?_), inv_inv γ⟩⟩)
    · rwa [inv_inv]
    · rw [inv_inv]
      exact h2.le
  refine ⟨s, hev.mono fun y hy => ?_, fun γ hγ i => hev.mono fun y hy => hy γ hγ i⟩
  exact tsum_eq_sum fun γ hγ => Finset.sum_eq_zero fun i _ => hy γ hγ i

/-- The cut-off function is of class two on the half-space. -/
theorem contDiffAt_cuspCutoff (hu : IsUnfolding Γ U) (hsys : IsCuspSystem Γ H ht)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i) (p : UpperHalfSpace) :
    ContDiffAt ℝ 2 (cuspCutoff Γ H w T) (coords p) := by
  obtain ⟨s, hs, -⟩ := exists_cuspCutoff_eq_sum hu hsys hw hT p
  refine (ContDiffAt.sum fun γ _ => ContDiffAt.sum fun i _ => ?_).congr_of_eventuallyEq hs
  exact (contDiffAt_cutoffWeight _ _ _ (coordinateMap_pos _ p.t_pos)).comp _
    ((contDiffAt_coordinateMap _ p.t_pos).of_le (by norm_num))

/-- Off the translates of the horoballs the cut-off function is zero. -/
theorem cuspCutoff_eq_zero (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i) {p : UpperHalfSpace}
    (h : ∀ (γ : Γ) i, ((moebius (H i))⁻¹ (γ • p)).t ≤ T i) :
    cuspCutoff Γ H w T (coords p) = 0 := by
  rw [cuspCutoff, translateSum_coords]
  refine (tsum_congr fun γ => Finset.sum_eq_zero fun i _ => ?_).trans tsum_zero
  by_contra hne
  exact absurd (of_cutoffWeight_ne_zero (hw i) (hT i) hne).2 (not_lt.2 (h γ i))

/-- Above the height the cut-off function is the step in the height. -/
theorem cuspCutoff_moebius (hsys : IsCuspSystem Γ H ht)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, ht i ≤ T i) (i : ι) {q : UpperHalfSpace}
    (hq : T i < q.t) :
    cuspCutoff Γ H w T (coords (moebius (H i) q)) = Real.smoothTransition (q.t / T i - 1) := by
  classical
  rw [cuspCutoff, translateSum_coords]
  let e : ℤ × ℤ → Γ := fun x =>
    ⟨cuspTranslation (H i) (x.1 * w i 0 + x.2 * w i 1), (hlat i _).2 ⟨x.1, x.2, rfl⟩⟩
  have hT' : ∀ j, 0 < T j := fun j => (hsys.pos j).trans_le (hT j)
  have happ : ∀ l, (moebius (H i))⁻¹ (cuspTranslation (H i) l (moebius (H i) q)) =
      translation l q := fun l => by
    rw [cuspTranslation_apply]
    exact (moebius (H i)).symm_apply_apply _
  have he : Function.Injective e := fun x x' hxx => by
    have h := congrArg (fun g : Γ =>
      ((moebius (H i))⁻¹ ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (moebius (H i) q))).z) hxx
    simp only [e, happ, translation_apply_z, add_right_inj] at h
    have h' := congrArg (pairCoord (w i)) h
    rw [pairCoord_lattice (hw i), pairCoord_lattice (hw i), Complex.ext_iff] at h'
    simp only [Int.cast_inj] at h'
    exact Prod.ext h'.1 h'.2
  have hzero : ∀ γ : Γ, ∀ j, cutoffWeight (H j) (w j) (T j) (coords (γ • moebius (H i) q)) ≠ 0 →
      j = i ∧ γ ∈ range e := fun γ j hne => by
    obtain ⟨-, h2⟩ := of_cutoffWeight_ne_zero (hw j) (hT' j) hne
    obtain ⟨rfl, l, hl⟩ := hsys.eq_of_mem i j γ γ.2 q ((hT i).trans_lt hq) ((hT j).trans_lt h2)
    obtain ⟨m, n, rfl⟩ := (hlat i l).1 (hl ▸ γ.2)
    exact ⟨rfl, (m, n), Subtype.ext hl.symm⟩
  rw [← he.tsum_eq fun γ hγ => ?_]
  · have hterm : ∀ x, ∑ j, cutoffWeight (H j) (w j) (T j) (coords (e x • moebius (H i) q)) =
        latticeWeight (w i) (q.z + (x.1 * w i 0 + x.2 * w i 1)) *
          Real.smoothTransition (q.t / T i - 1) := fun x => by
      rw [Finset.sum_eq_single i (fun j _ hj => by_contra fun hne => hj (hzero (e x) j hne).1)
        (fun h => absurd (Finset.mem_univ i) h), cutoffWeight, coordinateMap_coords]
      show latticeWeight (w i) ((moebius (H i))⁻¹ (cuspTranslation (H i) _ (moebius (H i) q))).z *
        Real.smoothTransition (((moebius (H i))⁻¹
          (cuspTranslation (H i) _ (moebius (H i) q))).t / T i - 1) = _
      rw [happ, translation_apply_z, translation_apply_t]
    simp only [hterm]
    rw [tsum_mul_right, tsum_latticeWeight (hw i), one_mul]
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    exact (hzero γ j hj).2

end VolumeConjecture.Expansion

end
