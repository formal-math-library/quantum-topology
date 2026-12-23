/-
Odd Khovanov complexes of mutant diagrams: statement.
-/
import Canon.Diagram.PlaneConnected
import Canon.Diagram.Presents
import Canon.Khovanov.Odd.SignAssignment
import Canon.StandardForms.OddMutation

/-!
# Odd Khovanov complexes do not change under mutation of a connected diagram

The fuller form of Bloom's theorem: the complexes of two connected mutant diagrams are
isomorphic with both gradings.
-/

open Diagram OddKhovanov

namespace StandardForms.OddMutation

/-- **Connected mutant diagrams have isomorphic odd Khovanov complexes.**  Let a connected
oriented diagram `D` in the plane become a connected diagram `D'` by a Conway mutation.  For the
codes of the two diagrams, any arrows and, on each, any sign assignment of type X or of type Y,
there is a `ℤ`-linear bijection of the chain groups which carries each bidegree `(i, j)` onto the
same bidegree and commutes with the differentials; so the odd Khovanov homologies are isomorphic
in every bidegree.

Catalogue: qt-thm-w-std-bloom-odd-khovanov-homology-is-unchanged-by-conw

See more: bloom-odd-khovanov-homology p.1
Convention: each diagram is read through any code that presents it; bidegrees normalised by the numbers of positive and negative crossings; type X or Y may differ between the two diagrams. -/
theorem exists_chainEquiv_of_isMutationAlong {n n' : ℕ} (D : PlaneDiagram n)
    (D' : PlaneDiagram n') (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : Fin 3)
    (hD : D.IsConnected) (hD' : D'.IsConnected) (h : IsMutationAlong D D' φ k)
    (P P' : PD) (o : P.Orientation) (o' : P'.Orientation)
    (hP : P.Presents o D) (hP' : P'.Presents o' D')
    (a : Arrows P) (a' : Arrows P') (ε : OddKhovanov.Edge P → ℤˣ)
    (ε' : OddKhovanov.Edge P' → ℤˣ)
    (hε : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε)
    (hε' : IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε') :
    (∃ e : ChainGroup ℤ P ≃ₗ[ℤ] ChainGroup ℤ P',
      (∀ i j : ℤ, (chainPiece ℤ P o i j).map e.toLinearMap = chainPiece ℤ P' o' i j) ∧
        e.toLinearMap ∘ₗ differential ℤ a ε = differential ℤ a' ε' ∘ₗ e.toLinearMap) ∧
      ∀ i j : ℤ,
        Nonempty (homology ℤ P o a ε i j ≃+ homology ℤ P' o' a' ε' i j) :=
  sorry

end StandardForms.OddMutation
