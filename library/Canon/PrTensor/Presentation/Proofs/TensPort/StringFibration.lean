import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreNerve
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Isofibration
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# The ends of an edge in the space of strings

Where isomorphisms of the two vertices of an edge lift, restriction of strings on an edge to its
vertices is a joint isofibration.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram



variable {P : TensorMoritaDiagram.{w}}

/-- Over one point, restriction to the two vertices of an edge is an isofibration. -/
theorem IsSegalDiagram.isJointIsofibration_endsA (h : P.IsSegalDiagram) {b : ℕ} :
    IsJointIsofibration fun i : Fin 2 ↦ P.restrA 1 (SimplexCategory.δ i) b := by
  intro x w e
  obtain ⟨x', u, hu⟩ := h.exists_lift x w e
  refine ⟨x', u, fun i ↦ ⟨(hu i).1, ?_⟩⟩
  have key : ∀ {C : Type w} [Category.{w} C] {a b b' : C} (p : a ⟶ b) (q : a ⟶ b') (hb : b = b'),
      HEq p q → p ≫ eqToHom hb = q := by
    rintro C _ a b _ p q rfl hpq
    exact (Category.comp_id p).trans (eq_of_heq hpq)
  exact key _ _ _ (hu i).2

variable (P) in
/-- A map of spaces of strings is the map of nerves of the restriction functor and the operator
on chains. -/
theorem stringSpace_level_map (m : ℕ) {k k' : MultiSimplex 3} (f : k' ⟶ k) :
    (P.stringSpace.level m).map f.op =
      coreNerve.{w}.map (X := (P.obj (SegalGamma.mk m, op (k 0), op (k 1)), op (k 2)))
        (Y := (P.obj (SegalGamma.mk m, op (k' 0), op (k' 1)), op (k' 2)))
        (P.map (X := (SegalGamma.mk m, op (k 0), op (k 1)))
          (Y := (SegalGamma.mk m, op (k' 0), op (k' 1))) (𝟙 _, (f 0).op, (f 1).op), (f 2).op) :=
  rfl

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
