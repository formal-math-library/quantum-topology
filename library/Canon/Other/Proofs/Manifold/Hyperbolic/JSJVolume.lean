import Canon.Other.Proofs.Manifold.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Canon.Other.Proofs.Manifold.JSJ

/-!
# Simplicial volume through the geometric decomposition

For an orientable irreducible three-manifold cut along its tori into Seifert fibred and hyperbolic
pieces, the simplicial volume is the total hyperbolic volume of the hyperbolic pieces, measured in
units of the volume of the regular ideal tetrahedron.
-/

noncomputable section

namespace Canon

/-- The space `M` has total hyperbolic volume `v`: along some minimal geometric decomposition
into finitely many pieces, `v` is the sum of the hyperbolic volumes of the interiors of the
hyperbolic pieces, each Seifert fibred piece contributing nothing.

-/
def HasJSJVolume (M : Type*) [TopologicalSpace M] (v : ℝ) : Prop :=
  ∃ T : Set (Set M), IsMinimalGeometricDecomposition T ∧
    ∃ (pieces : Finset (Set M)) (vol : Set M → ℝ), ↑pieces = decompositionPieces T ∧
      (∀ P ∈ pieces, IsSeifertFibred P → vol P = 0) ∧
      (∀ P ∈ pieces, ¬IsSeifertFibred P → HasHyperbolicVolume (manifoldInterior 3 P) (vol P)) ∧
      v = ∑ P ∈ pieces, vol P

/-- The space `M` has simplicial volume (Gromov norm) `s`: the regular ideal tetrahedron volume
`v₃` times `s` is the total hyperbolic volume of the hyperbolic pieces of the geometric
decomposition.

-/
def HasSimplicialVolume (M : Type*) [TopologicalSpace M] (s : ℝ) : Prop :=
  HasJSJVolume M (regularIdealTetrahedronVolume * s)

end Canon
