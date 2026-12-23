import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Reverse
import Mathlib.Analysis.Complex.Basic

/-!
# The sesquilinear form of the universal construction

If reversing a closed bordism conjugates the invariant, gluing a bordism to the reverse of another
is linear in the first and conjugate linear in the second on vectors.
-/

noncomputable section

open scoped ComplexConjugate

namespace Canon.bhmvSpace

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface}

/-- A sesquilinear form on vectors computes the invariant of two bordisms glued, the second
reversed. -/
theorem exists_form
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hconj : ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ W.reverse = conj (θ W)) :
    ∃ B : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S →ₗ⋆[ℂ] ℂ,
      ∀ x y, B (vector θ x) (vector θ y) = θ (x.comp y.reverse) := by
  let g : LinkedBordism ExtendedSurface.empty S → (bhmvSpace θ S →ₗ⋆[ℂ] ℂ) := fun x =>
    (starLinearEquiv ℂ (A := ℂ)).toLinearMap.comp (evaluate θ x.reverse)
  have hg : ∀ x y, g x (vector θ y) = evaluate θ y.reverse (vector θ x) := fun x y => by
    show conj (evaluate θ x.reverse (vector θ y)) = _
    rw [evaluate_vector, evaluate_vector]
    rw [← hconj]
    exact hθ ((y.reverse_comp x.reverse).trans (x.reverse_reverse.comp (.refl _)))
  let G := Finsupp.linearCombination ℂ g
  have hG : ∀ (z : LinkedBordism ExtendedSurface.empty S →₀ ℂ) y,
      G z (vector θ y) = evaluate θ y.reverse (Submodule.Quotient.mk z) := by
    intro z y
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact (map_zero _).symm
    | add z z' h h' =>
      rw [map_add, LinearMap.add_apply, h, h']
      exact (map_add (evaluate θ y.reverse) _ _).symm
    | single x r =>
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply, hg]
      refine (map_smul _ r (vector θ x)).symm.trans (congrArg _ ?_)
      refine (Submodule.Quotient.mk_smul _ r (Finsupp.single x (1 : ℂ))).symm.trans ?_
      rw [Finsupp.smul_single', mul_one]
  refine ⟨Submodule.liftQ _ G fun z hz => hom_ext fun y => ?_, fun x y => ?_⟩
  · rw [hG, (Submodule.Quotient.mk_eq_zero _).2 hz]
    exact map_zero _
  · exact (hG (Finsupp.single x 1) y).trans (evaluate_vector _ x)

end Canon.bhmvSpace

end
