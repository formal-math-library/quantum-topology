import Canon.Topology.PiecewiseLinear.Spine

/-!
# The Matveev–Piergallini theorem for special spines: statement

Special spines of one compact 3-manifold with at least two vertices differ by 2–3 and 3–2 moves.
-/

open Geometry.SimplicialComplex

namespace Matveev

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- The Matveev–Piergallini theorem: two special spines of a compact connected 3-manifold, each
with at least two vertices, are connected by a finite sequence of 2–3 and 3–2 moves through
special spines of the manifold, up to PL homeomorphism.

Catalogue: qt-thm-w-matveevpiergallini-theorem-special-spines-with-a
First proved or stated (we believe): Matveev (1987), Transformations of special spines and the Zeeman conjecture [closed manifolds with one ball removed]; Piergallini (1988), Standard moves for standard polyhedra and spines [same case, independently]; Amendola (2005), A calculus for ideal triangulations of three-manifolds with embedded arcs [general case]. -/
theorem exists_spineMoves {M : Geometry.SimplicialComplex ℝ E}
    (hM : M.IsCombinatorialManifoldWithBoundary 3) (hc : IsConnected M.space) {p q : ℕ}
    {P : Geometry.SimplicialComplex ℝ (Fin p → ℝ)} {Q : Geometry.SimplicialComplex ℝ (Fin q → ℝ)}
    (hP : IsSpecialSpine M P) (hQ : IsSpecialSpine M Q)
    (hP2 : (spineVertices P.space).Nontrivial) (hQ2 : (spineVertices Q.space).Nontrivial) :
    ∃ R : Σ m : ℕ, Geometry.SimplicialComplex ℝ (Fin m → ℝ),
      Relation.ReflTransGen
        (fun X Y : Σ m : ℕ, Geometry.SimplicialComplex ℝ (Fin m → ℝ) =>
          IsSpecialSpine M Y.2 ∧ (IsSpineMoveTwoThree X.2 Y.2 ∨ IsSpineMoveThreeTwo X.2 Y.2))
        ⟨p, P⟩ R ∧
      Nonempty (PLEquiv R.2 Q) :=
  sorry

end Matveev
