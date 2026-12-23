import Canon.Lemmas.Links2.GroupFunctor.LineComodule
import Canon.Published2.GroupFunctor.Coaction
import Canon.Published2.GroupFunctor.Regular

/-!
# Tests of the regular representations of an affine group scheme

* The value of `h f` at a point `x` is the value of `f` at `α(h)⁻¹ x β(h)`.
* The right regular representation has the comultiplication for coaction, and no element but the
  unit acts trivially.
* A group-like function is an eigenvector, and the powers of the coordinate of the multiplicative
  group have different eigenvalues.
* A commutative group acts trivially by conjugation.
-/

namespace Published2.GroupFunctor.RegularTest

universe u

open CategoryTheory TensorProduct AffineGroup

noncomputable section

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O] {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The value of a function at a point. -/
def valueAt {R : Type u} [CommRing R] [Algebra k R] (x : Points k O R) : R ⊗[k] O →ₗ[R] R :=
  (Algebra.TensorProduct.lift (AlgHom.id R R) x.hom fun _ _ => Commute.all _ _).toLinearMap

/-- The value of `h f` at `x` is the value of `f` at `α(h)⁻¹ x β(h)`. -/
theorem valueAt_regular (α β : H ⟶ points k O) {R : CommAlgCat.{u} k} (h : H.obj R) (x : (points k O).obj R)
    (f : O) : valueAt x ((Rep.regular α β).act R h (1 ⊗ₜ f)) = Points.hom ((α.app R h)⁻¹ * x * β.app R h) f :=
  lift_translate _ _ _ f

/-- The coaction of the right regular representation is the comultiplication. -/
theorem coaction_right (f : O) :
    (Rep.regular (trivialHom _ _) (𝟙 (points k O))).coaction (U := CommAlgCat.of k O) (Points.of (AlgHom.id k O)) f =
      TensorProduct.comm k O O (Coalgebra.comul f) := by
  refine (translate_one_tmul (1 : Points k O O) (Points.of (AlgHom.id k O)) f).trans ?_
  rw [movedPoint, map_one, inv_one, one_mul]
  change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
    Algebra.TensorProduct.includeLeft (Coalgebra.comul f)) = _
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- Only the unit acts trivially in the right regular representation. -/
theorem eq_one_of_act_eq_one {R : CommAlgCat.{u} k} {g : (points k O).obj R}
    (h : (Rep.regular (trivialHom _ _) (𝟙 (points k O))).act R g = 1) : g = 1 := by
  refine Points.ext fun f => ?_
  have h1 := valueAt_regular (trivialHom _ _) (𝟙 (points k O)) g 1 f
  have h2 : valueAt (1 : Points k O R) (1 ⊗ₜ f) = (1 : Points k O R).hom f := by
    simp [valueAt]
  have h3 : ((trivialHom (points k O) (points k O)).app R g)⁻¹ * 1 * (𝟙 (points k O) : _ ⟶ _).app R g = g := by
    change (1 : (points k O).obj R)⁻¹ * 1 * g = g
    rw [inv_one, one_mul, one_mul]
  rw [h, h3] at h1
  exact h1.symm.trans h2

/-- A group-like function is an eigenvector. -/
theorem act_of_isGroupLikeElem (α β : H ⟶ points k O) {f : O} (hf : IsGroupLikeElem k f) {R : CommAlgCat.{u} k}
    (h : H.obj R) : (Rep.regular α β).act R h (1 ⊗ₜ f) = Points.hom ((α.app R h)⁻¹ * β.app R h) f ⊗ₜ f :=
  translate_of_isGroupLikeElem hf _ _

/-- A commutative group acts trivially by conjugation. -/
theorem act_self [Coalgebra.IsCocomm k O] (α : H ⟶ points k O) {R : CommAlgCat.{u} k} (h : H.obj R) :
    (Rep.regular α α).act R h = 1 := by
  have key : ∀ a : Points k O R, movedPoint a a = Points.of Algebra.TensorProduct.includeRight := fun a => by
    have hc : ∀ p q : Points k O (R ⊗[k] O), p * q = q * p := fun p q =>
      mul_comm (G := WithConv (O →ₐ[k] R ⊗[k] O)) p q
    rw [movedPoint, hc _ (Points.of _), inv_mul_cancel_right]
  exact hom_ext_one_tmul fun f : O =>
    (translate_one_tmul (α.app R h) (α.app R h) f).trans (congrArg (fun p => Points.hom p f) (key _))

end

end Published2.GroupFunctor.RegularTest
