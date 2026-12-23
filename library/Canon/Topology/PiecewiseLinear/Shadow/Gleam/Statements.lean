/-
Gleams of shadows of 4-manifolds.
-/
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Gleams induced by a shadow

The gleam of a region of a shadow does not depend on the line field and is congruent to half the
number of Möbius circles of the region modulo `1`; the shadow with its gleams determines the
4-manifold.

## Main statements

* `Geometry.SimplicialComplex.gleam_eq_and_exists_plEquiv`: well-definedness, parity and
  reconstruction.
-/

namespace Geometry.SimplicialComplex

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- **Gleams of a shadow** (Turaev).  Let the compact oriented PL 4-manifold `W` collapse onto a
simple polyhedron `X` without boundary, locally flat in its interior.

(1) Every region has a line field as in the definition of the gleam; all of them give the same
gleam, which differs from half the number `z` of Möbius circles by an integer.

(2) If `W'` collapses onto a locally flat copy of `X` in its interior with the same gleam on each
region, an orientation-preserving PL homeomorphism `W → W'` extends the identification of the two
copies; it maps `∂W` onto `∂W'`, which is therefore determined by the gleams.

Catalogue: qt-thm-w-gleams-induced-by-a-4-dimensional-shadow-and-the
Convention: manifolds are combinatorial manifolds with boundary in real normed spaces; the copy of `X` in `W'` is given by a PL homeomorphism of triangulations of the two polyhedra, and "identity on X" is read through it.
First proved or stated (we believe): Turaev (1991), Topology of shadows [preprint]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem gleam_eq_and_exists_plEquiv (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X) :
    (∀ x ∈ discPoints X, Nonempty (RegionLineField ω X (regionAt X x)) ∧
      ∀ L L' : RegionLineField ω X (regionAt X x),
        L.gleam = L'.gleam ∧ ∃ k : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = k) ∧
    ∀ (W' : SimplicialComplex ℝ F) (ω' : W'.Orientation 4) (T : SimplicialComplex ℝ E)
      (T' : SimplicialComplex ℝ F) (e : PLEquiv T T'),
      W'.IsCombinatorialManifoldWithBoundary 4 → T.space = X →
      IsFlatSimpleSubpolyhedron T'.space W'.space → PolyhedronCollapses W'.space T'.space →
      (∀ (x : T.space), (x : E) ∈ discPoints X →
        ∀ (L : RegionLineField ω X (regionAt X x))
          (L' : RegionLineField ω' T'.space (regionAt T'.space (e.toEquiv x))),
          L.gleam = L'.gleam) →
      ∃ Φ : PLEquiv W W', ω.IsPreservedBy ω' Φ ∧
        (∀ (x : T.space) (hx : (x : E) ∈ W.space), (Φ.toEquiv ⟨x, hx⟩ : F) = e.toEquiv x) ∧
        ∀ w : W.space,
          (w : E) ∈ (W.boundary 4).space ↔ (Φ.toEquiv w : F) ∈ (W'.boundary 4).space := sorry

end Geometry.SimplicialComplex
