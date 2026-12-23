import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The Matveev–Piergallini theorem for ideal triangulations: statement

Ideal triangulations with at least two tetrahedra of one manifold differ by 2–3 and 3–2 moves.
-/

open scoped Manifold

namespace Matveev

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The Matveev–Piergallini theorem for ideal triangulations of a compact connected 3-manifold
with nonempty boundary: the gluing that a 2–3 or 3–2 move makes from an ideal triangulation is
again an ideal triangulation of the manifold, and two ideal triangulations, each with at least two
tetrahedra, are connected by finitely many such moves through ideal triangulations of the
manifold, up to combinatorial isomorphism.

Catalogue: qt-thm-w-matveevpiergallini-theorem-for-ideal-triangulati
First proved or stated (we believe): Matveev (1987), Transformations of special spines and the Zeeman conjecture [closed manifolds, one vertex]; Piergallini (1988), Standard moves for standard polyhedra and spines [same case, independently]; Amendola (2005), A calculus for ideal triangulations of three-manifolds with embedded arcs [general case]. -/
theorem exists_idealMoves (hb : ((𝓡∂ 3).boundary M).Nonempty) :
    (∀ (A : CollapsedIdealTriangulation M) (m : ℕ) (L : TetrahedralGluing (Fin m)),
      A.gluing.IsTwoThreeMove L ∨ L.IsTwoThreeMove A.gluing →
        ∃ B : CollapsedIdealTriangulation M, B.gluing.IsIso L) ∧
    ∀ T T' : CollapsedIdealTriangulation M, 2 ≤ T.n → 2 ≤ T'.n →
      ∃ S : CollapsedIdealTriangulation M,
        Relation.ReflTransGen
          (fun A B : CollapsedIdealTriangulation M =>
            A.gluing.IsTwoThreeMove B.gluing ∨ B.gluing.IsTwoThreeMove A.gluing) T S ∧
        S.gluing.IsIso T'.gluing :=
  sorry

end Matveev
