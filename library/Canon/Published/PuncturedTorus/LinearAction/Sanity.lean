/-
Tests for the linear action on the once-punctured torus.
-/
import Canon.Published.PuncturedTorus.LinearAction
import Canon.Published2.PuncturedTorusSkein

/-!
# Tests for the linear action on the once-punctured torus

* In angle coordinates the diffeomorphism of a matrix is the linear map of the matrix, and the two
  standard generators of `SL(2, ℤ)` have their usual formulas.
* The diffeomorphisms compose as the matrices multiply, preserve orientations, and carry the link
  labelled by the pair of integers `v` to the link labelled by `γ v`.
* They induce the action of `SL(2, ℤ)` on the skein algebra.
-/

namespace Published.PuncturedTorus

namespace LinearActionSanity

open scoped Manifold ContDiff MatrixGroups

open Skein Surface

/-- Value. The diffeomorphism of a matrix in coordinates. -/
theorem coe_linearDiffeomorph (γ : SL(2, ℤ)) (x : puncturedTorus) :
    (linearDiffeomorph γ x : Circle × Circle) =
      (x.1.1 ^ γ 0 0 * x.1.2 ^ γ 0 1, x.1.1 ^ γ 1 0 * x.1.2 ^ γ 1 1) :=
  rfl

/-- Value. In angle coordinates the diffeomorphism of a matrix is the linear map of the matrix. -/
theorem linearDiffeomorph_exp (γ : SL(2, ℤ)) (s t : ℝ)
    (h : (Circle.exp s, Circle.exp t) ∈ puncturedTorus) :
    (linearDiffeomorph γ ⟨(Circle.exp s, Circle.exp t), h⟩ : Circle × Circle) =
      (Circle.exp (γ 0 0 * s + γ 0 1 * t), Circle.exp (γ 1 0 * s + γ 1 1 * t)) := by
  simp [coe_linearDiffeomorph, Circle.exp_add, Circle.exp_intCast_mul]

/-- Example. The generator `T`, with rows `(1, 1)` and `(0, 1)`, gives the shear
`(z, w) ↦ (z w, w)`. -/
theorem linearDiffeomorph_T (x : puncturedTorus) :
    (linearDiffeomorph ModularGroup.T x : Circle × Circle) = (x.1.1 * x.1.2, x.1.2) := by
  simp [coe_linearDiffeomorph, ModularGroup.coe_T]

/-- Example. The generator `S`, with rows `(0, -1)` and `(1, 0)`, gives the quarter turn
`(z, w) ↦ (w⁻¹, z)`. -/
theorem linearDiffeomorph_S (x : puncturedTorus) :
    (linearDiffeomorph ModularGroup.S x : Circle × Circle) = (x.1.2⁻¹, x.1.1) := by
  simp [coe_linearDiffeomorph, ModularGroup.coe_S]

/-- Property. The diffeomorphism of a product of matrices is the composite of the
diffeomorphisms. -/
theorem linearDiffeomorph_mul (γ δ : SL(2, ℤ)) :
    (linearDiffeomorph (γ * δ) : puncturedTorus → puncturedTorus) =
      linearDiffeomorph γ ∘ linearDiffeomorph δ :=
  funext (linearMap_mul γ δ)

/-- The action of a matrix on pairs of integers, written as columns. -/
abbrev act (γ : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (γ 0 0 * v.1 + γ 0 1 * v.2, γ 1 0 * v.1 + γ 1 1 * v.2)

/-- The determinant of a matrix of `SL(2, ℤ)`, written out. -/
theorem det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← Matrix.det_fin_two, γ.det_coe]

/-- The inverse matrix undoes the action on pairs of integers. -/
theorem act_inv_act (γ : SL(2, ℤ)) (v : ℤ × ℤ) : act γ⁻¹ (act γ v) = v := by
  simp only [act, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val]
  refine Prod.ext ?_ ?_
  · linear_combination v.1 * det_eq γ
  · linear_combination v.2 * det_eq γ

/-- The diffeomorphism of `γ` carries the points of the link labelled `v` to points of the link
labelled `γ v`. -/
theorem linearDiffeomorph_mem_puncturedTorusMulticurve (γ : SL(2, ℤ)) {v : ℤ × ℤ}
    {x : puncturedTorus} (hx : x ∈ puncturedTorusMulticurve v) :
    linearDiffeomorph γ x ∈ puncturedTorusMulticurve (act γ v) := by
  obtain ⟨⟨z, w⟩, hzw⟩ := x
  change z ^ v.2 = -w ^ v.1 at hx
  change (z ^ γ 0 0 * w ^ γ 0 1) ^ (γ 1 0 * v.1 + γ 1 1 * v.2) =
    -(z ^ γ 1 0 * w ^ γ 1 1) ^ (γ 0 0 * v.1 + γ 0 1 * v.2)
  have h1 : γ 0 0 * (γ 1 0 * v.1 + γ 1 1 * v.2) =
      v.2 + γ 1 0 * (γ 0 0 * v.1 + γ 0 1 * v.2) := by linear_combination v.2 * det_eq γ
  have h2 : γ 1 1 * (γ 0 0 * v.1 + γ 0 1 * v.2) =
      v.1 + γ 0 1 * (γ 1 0 * v.1 + γ 1 1 * v.2) := by linear_combination v.1 * det_eq γ
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, h1, h2, zpow_add,
    zpow_add, hx, neg_mul, neg_mul]
  congr 1
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- Property. The diffeomorphism of `γ` carries the link labelled `v` onto the link labelled `γ v`:
a curve of slope `(p, q)` goes to a curve of slope `γ (p, q)`. -/
theorem image_puncturedTorusMulticurve (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    linearDiffeomorph γ '' puncturedTorusMulticurve v = puncturedTorusMulticurve (act γ v) := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact linearDiffeomorph_mem_puncturedTorusMulticurve γ hx
  · refine ⟨linearDiffeomorph γ⁻¹ y, ?_, (linearDiffeomorph γ).apply_symm_apply y⟩
    rw [← act_inv_act γ v]
    exact linearDiffeomorph_mem_puncturedTorusMulticurve γ⁻¹ hy

/-- Property. The diffeomorphisms preserve every orientation of the once-punctured torus. -/
theorem preserves_linearDiffeomorph
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) (γ : SL(2, ℤ)) :
    o.Preserves o (linearDiffeomorph γ) :=
  Punctured.linDiffeomorph_preserves o (det_eq γ)

/-- **The skein algebra.** The action of `SL(2, ℤ)` on the skein algebra of the once-punctured torus
is induced by these diffeomorphisms: the class of a framed link goes to the class of its image under
`(x, t) ↦ (γ x, t)`. -/
theorem linearAction_mk (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus) (R : Type*)
    [CommRing R] (A : Rˣ) (γ : SL(2, ℤ))
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (puncturedTorus × ℝ)) :
    Published2.PuncturedTorusSkein.linearAction o R A γ
        (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R A (L.map (Prod.map (linearDiffeomorph γ) id)) :=
  SkeinModule.map_prodMap_id_mk (linearDiffeomorph γ).contMDiff (linearDiffeomorph γ).injective
    (preserves_linearDiffeomorph o γ) L

end LinearActionSanity

end Published.PuncturedTorus
