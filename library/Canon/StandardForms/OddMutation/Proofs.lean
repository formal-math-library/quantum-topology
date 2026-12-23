/-
Odd Khovanov complexes of mutant diagrams: proof.
-/
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.Khovanov.Odd.TypeAssignments
import Canon.Lemmas.StandardForms.OddMutation.ChainEquiv
import Canon.Lemmas.StandardForms.OddMutation.ConnectedCase
import Canon.Lemmas.StandardForms.OddMutation.NormalForm
import Canon.StandardForms.OddMutation.Statements

/-!
# Proof of the invariance of odd Khovanov complexes under mutation

The homologies are isomorphic and the chain groups have the same ranks; complexes of free
abelian groups of finite rank with these two properties are isomorphic.
-/

open Diagram OddKhovanov
open scoped Manifold

namespace StandardForms.OddMutation

/-- Two diagrams with one code are connected together. -/
theorem isConnected_of_presents {n m : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
    {E : PlaneDiagram m} (hP : P.Presents o D) (hQ : P.Presents o E) (hD : D.IsConnected) :
    E.IsConnected :=
  (PD.Presents.numPieces_add_loops_eq_one_iff hQ).1
    ((PD.Presents.numPieces_add_loops_eq_one_iff hP).2 hD)

/-- **Connected mutant diagrams have isomorphic odd Khovanov complexes**, proved.

Route: an isotopy of the plane, which keeps the codes, moves the mutation to the unit disc
(`StandardForms.OddMutation.exists_normalForm`), where the two diagrams are the projections of a
turned pair of links (`StandardForms.OddMutation.exists_turnedPair`).  The homologies are then
isomorphic (`Knot.TurnedPair.nonempty_oddHomologyEquiv`), and cut at the wall corresponding
states have equally many circles, so the chain groups have equal ranks
(`StandardForms.OddMutation.finrank_chainPiece_eq_of_isConnected`).  Departure: instead of
identifying the complexes of the two diagrams through linking matrices of surgery links, as the
source does, the isomorphism of complexes is deduced from that of homology and the ranks, as
complexes of free abelian groups of finite rank are determined by these
(`StandardForms.OddMutation.exists_chainEquiv`). -/
theorem exists_chainEquiv_of_isMutationAlong_proved {n n' : ℕ} (D : PlaneDiagram n)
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
        Nonempty (homology ℤ P o a ε i j ≃+ homology ℤ P' o' a' ε' i j) := by
  obtain ⟨D₀, D₀', h₀, hP₀, hP₀'⟩ := exists_normalForm h hP hP'
  obtain ⟨L, L', hL, hL', ⟨hM⟩⟩ := exists_turnedPair h₀
  have hε₁ := isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε
  have hε₂ := isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε'
  have hH : ∀ i j : ℤ, Nonempty (homology ℤ P o a ε i j ≃+ homology ℤ P' o' a' ε' i j) :=
    fun i j =>
      (hM.nonempty_oddHomologyEquiv (Knot.Link.IsotopicB.refl _) (Knot.Link.IsotopicB.refl _) ℤ
        ⟨L, Knot.Link.IsotopicB.refl _, hP₀.isDiagramOf hL⟩
        ⟨L', Knot.Link.IsotopicB.refl _, hP₀'.isDiagramOf hL'⟩ hε₁ hε₂ i j).map
        LinearEquiv.toAddEquiv
  refine ⟨exists_chainEquiv hε₁ hε₂ (fun i j => ?_) hH, hH⟩
  exact finrank_chainPiece_eq_of_isConnected hM hL hL' hP₀ hP₀'
    (isConnected_of_presents hP hP₀ hD) (isConnected_of_presents hP' hP₀' hD') i j

end StandardForms.OddMutation
