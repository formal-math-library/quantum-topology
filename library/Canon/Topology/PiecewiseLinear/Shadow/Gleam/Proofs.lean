/-
Gleams of shadows of 4-manifolds: the proof.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Final
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.RegionGleam
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Statements

/-!
# Gleams induced by a shadow: proof

## Main results

* `Geometry.SimplicialComplex.gleam_eq_and_exists_plEquiv_proved`.
-/

noncomputable section

namespace Geometry.SimplicialComplex

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- The gleams of a shadow are well defined, of known parity, and determine the 4-manifold.

Route: the source refers to Turaev, *Quantum invariants of knots and 3-manifolds*. Everything is
proved in the spans of the vertices (`HandleCalculus.lineField_of_finiteDimensional`,
`HandleCalculus.exists_plEquiv_of_finiteDimensional`). Line fields exist
(`HandleCalculus.LineField.nonempty_regionLineField`); on one cut-open surface the turnings of two
of them cancel side by side (`HandleCalculus.LineField.gleam_eq`), and those of one add up to the
boundary swaps modulo full turns (`HandleCalculus.LineField.exists_gleam_sub_mobiusCount`). For the
reconstruction both manifolds are, up to a PL homeomorphism fixed on the shadow, second derived
neighbourhoods of it (`HandleCalculus.exists_bijOn_derivedNhd_of_collapses`,
`HandleCalculus.exists_bijOn_of_nhd`). Departure: in place of disc bundles over the regions, the
map is built block by block over the dual cells, first those of vertices and edges
(`HandleCalculus.exists_isLowExtension`), and is corrected by moves at edges
(`HandleCalculus.exists_blockExtends_move`); on the last triangle of each region the turning left
is a multiple of the difference of two gleams, hence zero
(`HandleCalculus.exists_last_blockExtends`). -/
theorem gleam_eq_and_exists_plEquiv_proved (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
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
          (w : E) ∈ (W.boundary 4).space ↔ (Φ.toEquiv w : F) ∈ (W'.boundary 4).space :=
  ⟨HandleCalculus.nonempty_and_gleam_eq W ω hW X hX hWX,
    HandleCalculus.exists_plEquiv_of_gleam W ω hW X hX hWX⟩

end Geometry.SimplicialComplex

end
