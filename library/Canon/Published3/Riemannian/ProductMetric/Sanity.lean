/-
Tests for the product of two Riemannian metrics.
-/
import Canon.Lemmas.Links3.Riemannian.ProductMetric
import Canon.Published3.Riemannian.ProductMetric
import Canon.Published3.Riemannian.WarpedMetric
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Tests for product metrics

* The two factors are orthogonal, and each keeps its own metric.
* The Christoffel symbols of the product are the pairs of those of the factors, and a plane spanned
  by a tangent vector of each factor has curvature zero.
* The product of two Euclidean spaces is the Euclidean product.
* The metric `dr² + f(r)² dμ² + dλ²` on three-space is the product of the metric `dr² + f(r)² dμ²`
  on the plane and of a line.
* A metric on the line with a coefficient that depends on the point, times a line.
-/

namespace Published3.Riemannian

open _root_.Riemannian (christoffel sectionalCurvature)

section General

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ} {L : V ≃L[ℝ] E × F}

/-- The factors are orthogonal. -/
theorem productMetric_mixed (x a : E) (s b : F) :
    productMetric g h (.refl ℝ (E × F)) (x, s) (a, 0) (0, b) = 0 := by
  simp [productMetric_apply]

/-- The first factor keeps its metric. -/
theorem productMetric_left (x a a' : E) (s : F) :
    productMetric g h (.refl ℝ (E × F)) (x, s) (a, 0) (a', 0) = g x a a' := by
  simp [productMetric_apply]

/-- The second factor keeps its metric. -/
theorem productMetric_right (x : E) (s b b' : F) :
    productMetric g h (.refl ℝ (E × F)) (x, s) (0, b) (0, b') = h s b b' := by
  simp [productMetric_apply]

/-- The product of two positive definite metrics is positive definite. -/
theorem productMetric_pos (hg : ∀ x a, a ≠ 0 → 0 < g x a a) (hh : ∀ s b, b ≠ 0 → 0 < h s b b)
    (y v : V) (hv : v ≠ 0) : 0 < productMetric g h L y v v := by
  have hL : L v ≠ 0 := (map_ne_zero_iff L L.injective).2 hv
  have h1 : ∀ x a, 0 ≤ g x a a := fun x a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hg x a ha).le
  have h2 : ∀ s b, 0 ≤ h s b b := fun s b => by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · exact (hh s b hb).le
  rw [productMetric_apply]
  by_cases ha : (L v).1 = 0
  · exact add_pos_of_nonneg_of_pos (h1 _ _) (hh _ _ fun hb => hL (Prod.ext ha hb))
  · exact add_pos_of_pos_of_nonneg (hg _ _ ha) (h2 _ _)

/-- The Christoffel symbols of the product are the pairs of those of the factors. -/
theorem christoffel_pair (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgs : ∀ z u v, g z u v = g z v u) (hhs : ∀ z u v, h z u v = h z v u)
    (hgi : ∀ z, (g z).IsInvertible) (hhi : ∀ z, (h z).IsInvertible) (y u v : V) :
    L (christoffel (productMetric g h L) y u v) =
      (christoffel g (L y).1 (L u).1 (L v).1, christoffel h (L y).2 (L u).2 (L v).2) :=
  christoffel_productMetric (hg _) (hh _) hgs hhs (hgi _) (hhi _) u v

/-- A plane spanned by a tangent vector of each factor has curvature zero. -/
theorem sectionalCurvature_mixed (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgs : ∀ z u v, g z u v = g z v u) (hhs : ∀ z u v, h z u v = h z v u)
    (hgi : ∀ z, (g z).IsInvertible) (hhi : ∀ z, (h z).IsInvertible) (x a : E) (s b : F) :
    sectionalCurvature (productMetric g h (.refl ℝ (E × F))) (x, s) (a, 0) (0, b) = 0 :=
  sectionalCurvature_productMetric_eq_zero hg hh hgs hhs hgi hhi rfl rfl

end General

/-- The product of two Euclidean spaces is the Euclidean product. -/
theorem productMetric_euclidean {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (y u v : WithLp 2 (E × F)) :
    productMetric (fun _ => innerSL ℝ) (fun _ => innerSL ℝ)
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F) y u v = inner ℝ u v := by
  rw [productMetric_apply, WithLp.prod_inner_apply]
  rfl

/-- The metric `dr² + f(r)² dμ² + dλ²` is the product of the metric `dr² + f(r)² dμ²` and a line. -/
theorem exists_productMetric_eq_warpedMetric (f : ℝ → ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
      (∀ y, L y = (!₂[y 0, y 1], y 2)) ∧
      ∀ g : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        (∀ x u v, g x u v = u 0 * v 0 + f (x 0) ^ 2 * (u 1 * v 1)) →
          productMetric g (fun _ => innerSL ℝ) L = warpedMetric f fun _ => 1 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    { toFun := fun y => (!₂[y 0, y 1], y 2)
      map_add' := fun y z => by ext i <;> [fin_cases i; skip] <;> simp
      map_smul' := fun c y => by ext i <;> [fin_cases i; skip] <;> simp
      invFun := fun p => !₂[p.1 0, p.1 1, p.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext i <;> [fin_cases i; skip] <;> rfl }
  refine ⟨e.toContinuousLinearEquiv, fun y => rfl, fun g hg => ?_⟩
  ext y u v
  rw [productMetric_apply, hg, innerSL_apply_apply]
  simp [warpedMetric, e]
  ring

/-- The metric `(1 + x²) dx² + ds²` on the product of two lines. -/
theorem productMetric_line (x s a b : ℝ) :
    productMetric (fun z : ℝ => (1 + z ^ 2) • ContinuousLinearMap.mul ℝ ℝ)
      (fun _ => ContinuousLinearMap.mul ℝ ℝ) (.refl ℝ (ℝ × ℝ)) (x, s) (a, b) (a, b) =
      (1 + x ^ 2) * a ^ 2 + b ^ 2 := by
  simp [productMetric_apply]
  ring

end Published3.Riemannian
