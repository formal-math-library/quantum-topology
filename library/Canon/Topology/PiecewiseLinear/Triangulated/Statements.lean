import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Pachner's theorem: statements

Two triangulations of closed PL manifolds give PL homeomorphic manifolds exactly when they are
related by bistellar moves and a simplicial isomorphism.
-/

open Geometry.SimplicialComplex PreAbstractSimplicialComplex

namespace Pachner

universe u v w x

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {F : Type x} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
  {V : Type u} [DecidableEq V] {W : Type v} [DecidableEq W]

/-- Bistellar moves, their inverses and simplicial isomorphisms preserve the PL type: if
triangulations `K` of `M` and `L` of `N` are joined by such a chain, then the closed PL manifolds
`M` and `N` are PL homeomorphic.

Catalogue: qt-thm-w-bistellar-moves-and-simplicial-isomorphisms-pres
First proved or stated (we believe): Standard. -/
theorem nonempty_plEquiv_of_bistellar_chain {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (hK : K.IsClosedCombinatorialManifold n) (hL : L.IsClosedCombinatorialManifold n)
    {M : Geometry.SimplicialComplex ℝ E} {N : Geometry.SimplicialComplex ℝ F}
    (hM : M.IsCombinatorialManifold n) (hN : N.IsCombinatorialManifold n)
    (φ : K.PLTriangulation M) (ψ : L.PLTriangulation N)
    (h : ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (fun X Y =>
        IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K' ∧
      IsIsomorphic K' L) :
    Nonempty (PLEquiv M N) :=
  sorry

/-- Pachner's theorem for closed manifolds: triangulations of PL homeomorphic closed PL
`n`-manifolds are related by a finite sequence of bistellar moves followed by a simplicial
isomorphism.  The vertices are taken in an infinite type, so that a move has new vertices to use.

Catalogue: qt-thm-w-pachner-s-theorem-on-bistellar-moves-for-closed
First proved or stated (we believe): Pachner (1987), Konstruktionsmethoden und das kombinatorische Homöomorphieproblem für Triangulationen kompakter semilinearer Mannigfaltigkeiten. -/
theorem exists_bistellar_chain_of_plEquiv {n : ℕ} [Infinite V]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {M : Geometry.SimplicialComplex ℝ E} {N : Geometry.SimplicialComplex ℝ F}
    (hM : M.IsCombinatorialManifold n) (hN : N.IsCombinatorialManifold n)
    (φ : K.PLTriangulation M) (ψ : L.PLTriangulation N)
    (h : Nonempty (PLEquiv M N)) :
    ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (IsBistellarMoveOfDim n) K K' ∧ IsIsomorphic K' L :=
  sorry

end Pachner
