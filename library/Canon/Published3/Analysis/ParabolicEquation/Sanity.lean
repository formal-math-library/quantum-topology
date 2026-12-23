/-
Tests for linear parabolic equations on a manifold and their solutions.
-/
import Canon.Lemmas.Links3.Analysis.TimeSmoothness
import Canon.Lemmas.Links3.Riemannian.SmoothInverse
import Canon.Lemmas.Links3.Riemannian.TensorFrame
import Canon.Published3.Analysis.CarreDuChamp.Sanity
import Canon.Published3.Analysis.ParabolicEquation
import Canon.Published3.Analysis.SecondOrderOperator.Sanity
import Canon.Published3.Riemannian.LaplaceBeltrami.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Tests for linear parabolic equations

* The Laplace–Beltrami operator of a Riemannian metric is elliptic, so the heat equation is a
  parabolic equation in the sense of the definition.
* The carré du champ of an elliptic operator is positive where the differential is not zero.
* On the line, `-d²/dx²` is not elliptic, and a family whose leading coefficient jumps at some time
  is not elliptic either.
* Solutions are smooth in time and space in every chart.
* The function `e⁻ᵗ sin x` solves the heat equation on the line, and `eᵗ sin x` does not.
-/

namespace Published3

open Set
open scoped Manifold ContDiff
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The Laplace–Beltrami operator of a Riemannian metric is elliptic. -/
theorem isEllipticFamily_laplaceBeltrami (J : Set ℝ)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    IsEllipticFamily (n := n) J fun _ => Riemannian.laplaceBeltrami g := by
  intro φ hφ
  have hm := _root_.Riemannian.isMetricOn_chartMetric g hφ
  let G := chartMetric g.inner φ
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have hsnd : MapsTo (Prod.snd : ℝ × EuclideanSpace ℝ (Fin n) → _) (J ×ˢ φ.target) φ.target :=
    fun p hp => hp.2
  have hinv := fun i j => Riemannian.contDiffOn_inverseMetric hm i j
  have hΓ : ∀ i j k, ContDiffOn ℝ ∞ (fun y => _root_.Riemannian.christoffel G y (e i) (e j) k)
      φ.target := by
    intro i j k
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hm.contDiffOn_christoffelCLM.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  refine ⟨fun _ y => Riemannian.inverseMetric G y,
    fun _ y k => -∑ i, ∑ j, Riemannian.inverseMetric G y i j *
      _root_.Riemannian.christoffel G y (e i) (e j) k, 0,
    fun i j => (hinv i j).comp contDiffOn_snd hsnd,
    fun k => ContDiffOn.comp (t := φ.target) (g := fun y => -∑ i, ∑ j,
      Riemannian.inverseMetric G y i j * _root_.Riemannian.christoffel G y (e i) (e j) k)
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hinv i j).mul (hΓ i j k)).neg
      contDiffOn_snd hsnd, contDiffOn_const, fun t _ y hy => ⟨?_, fun u hu => ?_⟩⟩
  · exact (Riemannian.posDef_gram (hm.symm y) (hm.pos y hy)).inv
  · have hs := φ.map_target hy
    have h2 : ContDiffAt ℝ 2 (u ∘ φ.symm) y := by
      have h := Riemannian.LaplaceBeltramiSanity.contDiffAt_chart (k := 2)
        ((hu (φ.symm y)).of_le (WithTop.coe_le_coe.2 le_top)) hφ hs
      rwa [φ.right_inv hy] at h
    have h3 : ∀ v, fderiv ℝ (u ∘ φ.symm) y v = ∑ k, v k * fderiv ℝ (u ∘ φ.symm) y (e k) := by
      intro v
      conv_lhs => rw [← _root_.Riemannian.LeviCivita.sum_smul_single v]
      simp [e]
    have h4 : ∑ k, (∑ i, ∑ j, Riemannian.inverseMetric G y i j *
        _root_.Riemannian.christoffel G y (e i) (e j) k) * fderiv ℝ (u ∘ φ.symm) y (e k) =
        ∑ i, ∑ j, Riemannian.inverseMetric G y i j *
          fderiv ℝ (u ∘ φ.symm) y (_root_.Riemannian.christoffel G y (e i) (e j)) := by
      simp only [h3 (_root_.Riemannian.christoffel _ _ _ _), Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    refine (Riemannian.LaplaceBeltramiSanity.laplaceBeltrami_chart_independent
      ((hu (φ.symm y)).of_le (WithTop.coe_le_coe.2 le_top)) hφ hs).trans ?_
    rw [φ.right_inv hy, secondOrderOperator_const h2,
      Riemannian.LaplacianSanity.laplacian_eq_sum_inverseMetric]
    simp only [Riemannian.hessian, mul_sub, Finset.sum_sub_distrib, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, zero_mul, add_zero]
    rw [h4, sub_eq_add_neg]

/-- The second derivative is elliptic on the line. -/
theorem isEllipticFamily_line : IsEllipticFamily (n := 1) (M := EuclideanSpace ℝ (Fin 1)) univ
    fun _ => Laplacian.laplacian := by
  intro φ hφ
  rw [chartedSpaceSelf_atlas] at hφ
  subst hφ
  refine ⟨fun _ _ => 1, 0, 0, fun _ _ => contDiffOn_const, fun _ => contDiffOn_const,
    contDiffOn_const, fun t _ y _ => ⟨Matrix.PosDef.one, fun u hu => ?_⟩⟩
  exact (secondOrderOperator_eq_laplacian
    (hu.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).symm

/-- The carré du champ of an elliptic operator is positive where the differential is not zero. -/
theorem carreDuChamp_pos_of_isEllipticFamily {J : Set ℝ} {L : ℝ → (M → ℝ) → M → ℝ}
    (hL : IsEllipticFamily (n := n) J L) {t : ℝ} (ht : t ∈ J) {u : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {x : M} (h0 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x ≠ 0) :
    0 < carreDuChamp (L t) u u x := by
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨a, b, c, -, -, -, h⟩ := hL φ hφ
  obtain ⟨hpos, h⟩ := h t ht (φ x) (φ.map_source hx)
  rw [φ.left_inv hx] at h
  have h1 : carreDuChamp (L t) u u x = carreDuChamp (secondOrderOperator
      (fun i _ => EuclideanSpace.single i 1) (a t) (b t) (c t)) (u ∘ φ.symm) (u ∘ φ.symm)
      (φ x) := by
    rw [carreDuChamp, carreDuChamp, h u hu, h _ (hu.mul hu), h 1 contMDiff_const,
      Function.comp_apply, φ.left_inv hx]
    rfl
  have h2 : ContDiffAt ℝ 2 (u ∘ φ.symm) (φ x) :=
    Riemannian.LaplaceBeltramiSanity.contDiffAt_chart (k := 2)
      ((hu x).of_le (WithTop.coe_le_coe.2 le_top)) hφ hx
  have h3 : fderiv ℝ (u ∘ φ.symm) (φ x) ≠ 0 := by
    rw [((hu.mdifferentiable (by simp)) x).mfderiv] at h0
    simp [chartAt_self_eq] at h0
    exact h0
  have h4 : (fun i => fderiv ℝ (u ∘ φ.symm) (φ x) (EuclideanSpace.single i 1)) ≠ 0 := by
    intro h
    refine h3 (ContinuousLinearMap.ext fun v => ?_)
    rw [← _root_.Riemannian.LeviCivita.sum_smul_single v]
    simp [fun i => congrFun h i]
  rw [h1, carreDuChamp_secondOrderOperator (fun i => differentiableAt_const _) hpos.isHermitian h2
    h2]
  refine (hpos.dotProduct_mulVec_pos h4).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem contDiff_coordinate_sq : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2 :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2

/-- The value at `0` of an operator of second order on the square of the coordinate of the line. -/
theorem secondOrderOperator_coordinate_sq (a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) (c : EuclideanSpace ℝ (Fin 1) → ℝ) :
    secondOrderOperator (fun i _ => EuclideanSpace.single i 1) a b c
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2) 0 = 2 * a 0 0 0 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : p (EuclideanSpace.single 0 1) = 1 := by simp [p]
  have h : ∀ y, fderiv ℝ (fun x => p x ^ 2) y = (2 * p y) • p := fun y => by
    simpa using ((p.hasFDerivAt (x := y)).pow 2).fderiv
  change secondOrderOperator _ a b c (fun x => p x ^ 2) 0 = _
  simp [secondOrderOperator, h, hp, fderiv_const_mul p.differentiableAt, mul_comm]

theorem laplacian_coordinate_sq :
    Laplacian.laplacian (fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2) 0 = 2 := by
  rw [← secondOrderOperator_eq_laplacian
    (contDiff_coordinate_sq.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt]
  exact (secondOrderOperator_coordinate_sq ..).trans (by simp)

/-- The values at `0` of an elliptic family on the square of the coordinate of the line are positive
and depend continuously on the time. -/
theorem continuous_of_isEllipticFamily
    {L : ℝ → (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hL : IsEllipticFamily (n := 1) univ L) :
    (∀ t, 0 < L t (fun x => x 0 ^ 2) 0) ∧ Continuous fun t => L t (fun x => x 0 ^ 2) 0 := by
  obtain ⟨a, b, c, ha, -, -, h⟩ := hL (.refl _) (by simp)
  have h1 : ∀ t, L t (fun x => x 0 ^ 2) 0 = 2 * a t 0 0 0 := fun t =>
    ((h t (mem_univ t) 0 (mem_univ _)).2 _ contDiff_coordinate_sq.contMDiff).trans
      (secondOrderOperator_coordinate_sq ..)
  simp only [h1]
  refine ⟨fun t => mul_pos two_pos (h t (mem_univ t) 0 (mem_univ _)).1.diag_pos, ?_⟩
  have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) => a p.1 p.2 0 0 := by
    simpa using (ha 0 0).continuousOn
  exact continuous_const.mul (h2.comp (Continuous.prodMk_left 0))

/-- The operator `-d²/dx²` of the line is not elliptic. -/
theorem not_isEllipticFamily_neg : ¬ IsEllipticFamily (n := 1) (M := EuclideanSpace ℝ (Fin 1)) univ
    fun _ u x => -Laplacian.laplacian u x := fun h => by
  have h1 := (continuous_of_isEllipticFamily h).1 0
  rw [laplacian_coordinate_sq] at h1
  norm_num at h1

/-- The operators `d²/dx²` for the times `t ≤ 0` and `2 d²/dx²` for the later ones do not form an
elliptic family: the coefficient jumps. -/
theorem not_isEllipticFamily_jump : ¬ IsEllipticFamily (n := 1) (M := EuclideanSpace ℝ (Fin 1)) univ
    fun t u x => (if t ≤ 0 then 1 else 2) * Laplacian.laplacian u x := fun h => by
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 3)
    (continuous_of_isEllipticFamily h).2 ⟨0, by norm_num [laplacian_coordinate_sq]⟩
    ⟨1, by norm_num [laplacian_coordinate_sq]⟩
  dsimp only at ht
  rw [laplacian_coordinate_sq] at ht
  split_ifs at ht <;> norm_num at ht

/-- A solution is smooth in time and space in every chart. -/
theorem isParabolicSolution_iff_chart {L : ℝ → (M → ℝ) → M → ℝ} {J : Set ℝ} {u : ℝ → M → ℝ} :
    IsParabolicSolution (𝓡 n) L J u ↔ (∀ φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 (φ.symm p.2)) (J ×ˢ φ.target)) ∧
      ∀ t ∈ J, ∀ x, HasDerivWithinAt (fun s => u s x) (L t (u t) x) J t :=
  and_congr_left' contMDiffOn_time_iff

/-- The function `e⁻ᵗ sin x` solves the heat equation on the line. -/
theorem isParabolicSolution_heat : IsParabolicSolution 𝓘(ℝ, ℝ) (fun _ v => deriv (deriv v)) univ
    fun t x => Real.exp (-t) * Real.sin x := by
  constructor
  · refine (contMDiffOn_time_iff (E := ℝ) (u := fun t x : ℝ => Real.exp (-t) * Real.sin x)).2
      fun φ hφ => ?_
    rw [chartedSpaceSelf_atlas] at hφ
    subst hφ
    exact ((Real.contDiff_exp.comp contDiff_fst.neg).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn
  · intro t _ x
    have h1 : deriv (fun x => Real.exp (-t) * Real.sin x) = fun x => Real.exp (-t) * Real.cos x :=
      funext fun x => ((Real.hasDerivAt_sin x).const_mul _).deriv
    simp only [h1]
    rw [((Real.hasDerivAt_cos x).const_mul _).deriv]
    have h2 : HasDerivAt (fun s => Real.exp (-s) * Real.sin x)
        (Real.exp (-t) * -1 * Real.sin x) t := ((hasDerivAt_neg t).exp).mul_const _
    rw [mul_neg, ← neg_mul, ← mul_neg_one]
    exact h2.hasDerivWithinAt

/-- An equation whose coefficient depends on the time: the function `exp(-t² / 2) sin x` solves
`∂u/∂t = t ∂²u/∂x²` for the positive times. -/
theorem isParabolicSolution_time : IsParabolicSolution 𝓘(ℝ, ℝ)
    (fun t v x => t * deriv (deriv v) x) (Ioi 0) fun t x => Real.exp (-t ^ 2 / 2) * Real.sin x := by
  constructor
  · refine (contMDiffOn_time_iff (E := ℝ)
      (u := fun t x : ℝ => Real.exp (-t ^ 2 / 2) * Real.sin x)).2 fun φ hφ => ?_
    rw [chartedSpaceSelf_atlas] at hφ
    subst hφ
    exact ((Real.contDiff_exp.comp ((contDiff_fst.pow 2).neg.div_const 2)).mul
      (Real.contDiff_sin.comp contDiff_snd)).contDiffOn
  · intro t _ x
    have h1 : deriv (fun x => Real.exp (-t ^ 2 / 2) * Real.sin x) =
        fun x => Real.exp (-t ^ 2 / 2) * Real.cos x :=
      funext fun x => ((Real.hasDerivAt_sin x).const_mul _).deriv
    simp only [h1]
    rw [((Real.hasDerivAt_cos x).const_mul _).deriv]
    have h2 := ((((hasDerivAt_id' t).pow 2).neg.div_const 2).exp.mul_const (Real.sin x))
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp
    ring

/-- The function `eᵗ sin x` does not solve the heat equation on the line. -/
theorem not_isParabolicSolution_heat : ¬ IsParabolicSolution 𝓘(ℝ, ℝ)
    (fun _ v => deriv (deriv v)) univ fun t x => Real.exp t * Real.sin x := by
  rintro ⟨-, h⟩
  have h1 : deriv (fun x => Real.exp 0 * Real.sin x) = fun x => Real.exp 0 * Real.cos x :=
    funext fun x => ((Real.hasDerivAt_sin x).const_mul _).deriv
  have h2 := h 0 (mem_univ _) (Real.pi / 2)
  simp only [h1] at h2
  rw [((Real.hasDerivAt_cos _).const_mul _).deriv, hasDerivWithinAt_univ] at h2
  have h3 := h2.unique ((Real.hasDerivAt_exp 0).mul_const _)
  norm_num at h3

/-- A function that is not smooth in space is no solution, not even of the equation `∂u/∂t = 0`. -/
theorem not_isParabolicSolution_abs :
    ¬ IsParabolicSolution 𝓘(ℝ, ℝ) (fun _ _ _ => 0) univ fun _ x => |x| := by
  rintro ⟨h, -⟩
  have h1 := (contMDiffOn_time_iff (E := ℝ) (u := fun _ x : ℝ => |x|)).1 h (.refl ℝ) (by simp)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => |p.2| := by simpa [contDiffOn_univ] using h1
  exact not_differentiableAt_abs_zero
    ((h2.comp (contDiff_prodMk_right (0 : ℝ))).differentiable (by simp) 0)

end Published3
