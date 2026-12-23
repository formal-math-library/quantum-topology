/-
Tests for the inner product of differential forms.
-/
import Canon.Lemmas.Checks.HodgeStar
import Canon.Lemmas.Links3.Manifold.EuclideanInner
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Published3.Manifold.Codifferential
import Canon.Published3.Manifold.FormInner

/-!
# Tests for `Published3.formInner`

The inner product is symmetric.  On a closed manifold it is positive definite on smooth forms, and
the codifferential is the adjoint of the exterior derivative.  On Euclidean space it is the inner
product of the coefficients of the forms.
-/

namespace Published3

open Module Manifold
open scoped Manifold ContDiff Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k l : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product with the star on vectors of a tangent space. -/
theorem wedgeForms_hodgeStar_apply (h : k + l = finrank ℝ E)
    (α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M)
    (v : Fin (k + l) → TangentSpace I x) :
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    haveI : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
    wedgeForms α (hodgeStar g o l β) x v =
      Checks.HodgeStar.formInner (α x) (β x) * (o.toFun x).volumeFormL h v := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have hw := congrArg (fun w : TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℝ => w v)
    (Checks.HodgeStar.wedge_hodgeStar (o.toFun x) h (α x) (β x))
  refine Eq.trans ?_ hw
  exact (CechDeRham.wedgeAt_apply (E := E) (α x) (hodgeStar g o l β x) v).trans
      (CechDeRham.wedgeAt_apply (α x) (hodgeStar g o l β x) v).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product of a form with its star is not negative on positive bases. -/
theorem wedgeForms_hodgeStar_self_nonneg (hE : 0 < finrank ℝ E) (h : k + l = finrank ℝ E)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M)
    (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hv : v.orientation = o.toFun x) :
    0 ≤ wedgeForms α (hodgeStar g o l α) x fun i => v (Fin.cast h i) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  rw [wedgeForms_hodgeStar_apply h]
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => mul_self_nonneg _)) ?_
  show 0 ≤ (o.toFun x).volumeForm v
  let b := (o.toFun x).finOrthonormalBasis hE rfl
  have hb : b.toBasis.orientation = o.toFun x := (o.toFun x).finOrthonormalBasis_orientation hE rfl
  rw [(o.toFun x).volumeForm_robust b hb]
  exact ((Basis.orientation_eq_iff_det_pos b.toBasis v).1 (hb.trans hv.symm)).le

omit [MeasurableSpace E] [BorelSpace E] in
/-- A form whose product with its star vanishes is zero. -/
theorem eq_zero_of_wedgeForms_hodgeStar_self (hE : 0 < finrank ℝ E) (h : k + l = finrank ℝ E)
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h0 : wedgeForms α (hodgeStar g o l α) = 0) :
    α = 0 := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  let b := (o.toFun x).finOrthonormalBasis hE rfl
  have h2 := wedgeForms_hodgeStar_apply (g := g) (o := o) h α α x (b ∘ Fin.cast h)
  rw [h0] at h2
  refine Checks.HodgeStar.eq_zero_of_formInner_self ((mul_eq_zero.1 h2.symm).resolve_right ?_)
  show (o.toFun x).volumeForm b ≠ 0
  rw [(o.toFun x).volumeForm_robust b ((o.toFun x).finOrthonormalBasis_orientation hE rfl),
    ← OrthonormalBasis.coe_toBasis, Basis.det_self]
  exact one_ne_zero

variable [T2Space M] [SigmaCompactSpace M]

/-- Property. The inner product is symmetric. -/
theorem formInner_comm (α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    formInner g o α β = formInner g o β α := by
  by_cases h : k + (finrank ℝ E - k) = finrank ℝ E
  · refine congrArg (integral I o) (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
    rw [wedgeForms_hodgeStar_apply h, wedgeForms_hodgeStar_apply h]
    simp only [Checks.HodgeStar.formInner, mul_comm]
  · simp [formInner, integral, h]

/-- Property. On a compact manifold of positive dimension the inner product of a form with itself is
not negative. -/
theorem formInner_self_nonneg [CompactSpace M] (hE : 0 < finrank ℝ E)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : 0 ≤ formInner g o α α := by
  by_cases h : k + (finrank ℝ E - k) = finrank ℝ E
  · exact integral_nonneg_of_nonneg o hE h (wedgeForms_hodgeStar_self_nonneg hE h α)
  · simp [formInner, integral, h]

end General

section Closed

variable {n k : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- Property. On a closed manifold a smooth form orthogonal to itself is zero. -/
theorem eq_zero_of_formInner_self_eq_zero {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 n) α) (h0 : formInner g o α α = 0) : α = 0 := by
  by_cases h : k + (finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) =
      finrank ℝ (EuclideanSpace ℝ (Fin n))
  · have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp [NeZero.pos]
    exact eq_zero_of_wedgeForms_hodgeStar_self hE h (eq_zero_of_integral_eq_zero o hE h
      (wedgeForms_hodgeStar_self_nonneg hE h α)
      (WedgeAlgebra.isSmoothForm_wedgeForms hα (hα.hodgeStar _)).continuousInCharts h0)
  · rw [finrank_euclideanSpace_fin] at h
    exact eq_zero_of_lt (by omega) α

/-- Property. On a closed manifold the codifferential is the adjoint of the exterior derivative. -/
theorem formInner_extDeriv {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hβ : IsSmoothForm (𝓡 n) β) :
    formInner g o (Manifold.extDeriv (𝓡 n) α) β = formInner g o α (codifferential g o β) := by
  rw [formInner, formInner, codifferential, finrank_euclideanSpace_fin]
  by_cases hk : k + 1 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    have hd : k + m + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1 + m))) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have h1 := integral_extDeriv_wedgeForms o hd hα (hβ.hodgeStar (g := g) (o := o) m)
    rw [integral_extDeriv_eq_zero o hd (WedgeAlgebra.isSmoothForm_wedgeForms hα
      (hβ.hodgeStar (g := g) (o := o) m))] at h1
    have h2 : ∀ (c : ℝ) (γ : (x : M) → TangentSpace (𝓡 (k + 1 + m)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ),
        integral (𝓡 (k + 1 + m)) o (wedgeForms α (c • γ)) =
          c * integral (𝓡 (k + 1 + m)) o (wedgeForms α γ) := fun c γ => by
      rw [show wedgeForms α (c • γ) = c • wedgeForms α γ from
        funext fun _ => WedgeAlgebra.wedgeAt_smul_right _ _ _,
        integral_smul_top o (by omega), smul_eq_mul]
    rw [show k + 1 + m - (k + 1) = m by omega, show k + 1 + m - k = m + 1 by omega, map_smul,
      hodgeStar_hodgeStar (by omega), smul_smul, h2, ← pow_add,
      show (k + 1 + m) * k + 1 + (m + 1) * k = k * (k + 1) + 2 * (m * k) + (k + 1) by ring, pow_add,
      pow_add, (Nat.even_mul_succ_self k).neg_one_pow, (even_two_mul _).neg_one_pow]
    linear_combination -h1
  · have h0 : (-1 : ℝ) ^ (n * k + 1) • hodgeStar g o k (Manifold.extDeriv (𝓡 n)
        (hodgeStar g o (n - (k + 1)) (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ))) =
          0 := codiff_zero k
    have h1 : ∀ (p q : ℕ) (γ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ), integral (𝓡 n) o
        (wedgeForms γ (0 : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)) = 0 := fun p q γ => by
      rw [show wedgeForms γ 0 = (0 : ℝ) • wedgeForms γ 0 from funext fun x =>
        (congrArg (wedgeAt _) (zero_smul ℝ _).symm).trans (WedgeAlgebra.wedgeAt_smul_right 0 _ 0)]
      by_cases h : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n))
      · rw [integral_smul_top o h, zero_smul]
      · exact dif_neg h
    rw [eq_zero_of_lt (not_le.1 hk) β, h0, map_zero, map_zero, h1, h1]

end Closed

/-- Value. On Euclidean space the inner product of two smooth forms, the first of compact support,
is the integral of the sum of the products of their coefficients.  The sum is written over all
tuples of indices, where each set of indices appears `k!` times. -/
theorem formInner_euclidean {k l : ℕ} [NeZero (k + l)]
    {α β : EuclideanSpace ℝ (Fin (k + l)) → EuclideanSpace ℝ (Fin (k + l)) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport α) :
    formInner (I := 𝓡 (k + l)) (Riemannian.flatMetric _) (Manifold.Orientation.euclidean (k + l))
        α β =
      ∫ x, (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (k + l),
        α x (fun i => EuclideanSpace.single (f i) 1) *
          β x (fun i => EuclideanSpace.single (f i) 1) := by
  refine Eq.trans ?_ (EuclideanInner.integral_wedgeForms_hodgeStar hα hβ hc)
  unfold formInner
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel_left]

end Published3
