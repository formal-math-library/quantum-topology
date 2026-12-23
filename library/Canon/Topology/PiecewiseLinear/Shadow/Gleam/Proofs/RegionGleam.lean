/-
Existence, independence and parity of the gleams of regions.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Existence
import Canon.Lemmas.HandleCalculus.LineField.Proofs.GleamParity
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# The gleams of the regions

In any normed space every region of a shadow has line fields, and they all have one gleam, which
is half the number of Möbius circles up to an integer.

## Main results

* `HandleCalculus.nonempty_and_gleam_eq`: existence, independence and parity.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex

namespace HandleCalculus

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Gleams of regions.**  Line fields exist, and their gleam is one, of the parity of the
Möbius circles. -/
theorem nonempty_and_gleam_eq (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X) :
    ∀ x ∈ discPoints X, Nonempty (RegionLineField ω X (regionAt X x)) ∧
      ∀ L L' : RegionLineField ω X (regionAt X x),
        L.gleam = L'.gleam ∧ ∃ k : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = k :=
  fun _ hx ↦ lineField_of_finiteDimensional (fun _ ω hW _ hX _ _ hx ↦
    ⟨LineField.nonempty_regionLineField ω hW hX hx,
      fun L L' ↦ ⟨LineField.gleam_eq hW hX L L',
        LineField.exists_gleam_sub_mobiusCount hW hX L⟩⟩) W ω hW hX hWX hx

end HandleCalculus

end
