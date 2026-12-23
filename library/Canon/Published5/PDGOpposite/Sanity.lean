/-
Tests for opposite p-DG algebras.
-/
import Canon.Lemmas.PDG.Fixture
import Canon.Published5.PDGOpposite

/-!
# Tests for opposite p-DG algebras

Products are reversed, degrees and differentials stay.  The opposite of the opposite is the algebra,
and the algebra is a left module over its opposite by right multiplication.  For matrices the
opposite product differs from the product.
-/

noncomputable section

open MulOpposite

namespace Published5.PDG

open _root_.PDG

namespace OppositeSanity

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ)

/-- Value. In the opposite algebra products are reversed, and degrees and differentials stay. -/
theorem opposite_values (a b : A.carrier) (i : ℤ) :
    (show (opposite A).carrier from op a) * (show (opposite A).carrier from op b) = op (b * a) ∧
      (opposite A).d (op a) = op (A.d a) ∧ (op a ∈ (opposite A).grading i ↔ a ∈ A.grading i) :=
  ⟨rfl, rfl, fun ⟨_, h, e⟩ => op_injective e ▸ h, fun h => ⟨a, h, rfl⟩⟩

/-- Property. The opposite of the opposite is the algebra. -/
theorem opposite_opposite : ∃ e : A.carrier ≃ₐ[k] (opposite (opposite A)).carrier,
    (∀ a, e (A.d a) = (opposite (opposite A)).d (e a)) ∧
      ∀ i a, e a ∈ (opposite (opposite A)).grading i ↔ a ∈ A.grading i :=
  ⟨AlgEquiv.opOp k A.carrier, fun _ => rfl, fun i a =>
    (opposite_values (opposite A) (op a) (op a) i).2.2.trans (opposite_values A a a i).2.2⟩

/-- Example. By right multiplication the algebra is a left module over its opposite. -/
theorem exists_rightRegular : ∃ (V : Mod (opposite A)) (e : A.carrier ≃ₗ[k] V.carrier),
    (∀ a b, e (a * b) = (show (opposite A).carrier from op b) • e a) ∧
      (∀ a, e (A.d a) = V.d (e a)) ∧ ∀ i a, e a ∈ V.grading i ↔ a ∈ A.grading i :=
  ⟨{ carrier := A.carrier
     isModule := inferInstanceAs (_root_.Module A.carrierᵐᵒᵖ A.carrier)
     isScalarTower := inferInstanceAs (IsScalarTower k A.carrierᵐᵒᵖ A.carrier)
     grading := A.grading
     d := A.d
     isInternal := A.isPDGAlgebra.isInternal
     smul_mem := by
       rintro i j _ a ⟨b, hb, rfl⟩ ha
       exact add_comm j i ▸ A.isPDGAlgebra.graded.mul_mem ha hb
     map_mem := A.isPDGAlgebra.map_mem
     leibniz := fun b a => (A.isPDGAlgebra.leibniz a b.unop).trans (add_comm _ _)
     pow_eq_zero := A.isPDGAlgebra.pow_eq_zero }, LinearEquiv.refl k A.carrier, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => Iff.rfl⟩

open Fixture in
/-- Example. In the opposite of the matrices of size two the product of the first and the second off
diagonal unit is the second diagonal unit, not the first. -/
theorem opposite_matAlg :
    (show (opposite matAlg).carrier from op (Matrix.single 0 1 1 : M₂)) *
        (show (opposite matAlg).carrier from op (Matrix.single 1 0 1 : M₂)) =
          op (Matrix.single 1 1 1 : M₂) ∧
      (Matrix.single 0 1 1 : M₂) * Matrix.single 1 0 1 ≠ Matrix.single 1 1 1 := by
  refine ⟨congrArg op (by simp), fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp at this

end OppositeSanity

end Published5.PDG

end
