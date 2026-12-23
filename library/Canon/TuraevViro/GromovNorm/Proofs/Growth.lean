/-
The growth of the Turaev–Viro invariants is bounded by the simplicial volume.
-/
import Canon.TuraevViro.GromovNorm.Statements
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.FromHyperbolisation

/-!
# The Gromov norm bounds the growth of the Turaev–Viro invariants

The bound holds given the hyperbolisation of atoroidal pieces, which is proved.

* `TuraevViro.exists_upperGrowthRate_le_mul_simplicialVolume_proved`
-/

open scoped Manifold

noncomputable section

namespace TuraevViro

/-- The growth of the Turaev–Viro invariants is bounded by a universal multiple of the simplicial
volume.

Route: the proof of Theorem 1.1 of Detcherry and Kalfagianni.  Cut along spheres and tori, a
manifold has at most the sum of the rates of its pieces, by Proposition 7.1
(`TuraevViro.componentsBound`, `TuraevViro.sumBound`) and Theorem 5.2 (`TuraevViro.cutTorusBound`),
and at least the sum of their norms, the half of Theorem 2.2 that the proof needs
(`TuraevViro.Assembly.sum_simplicialVolume_summands_le`,
`TuraevViro.Assembly.sum_simplicialVolume_pieces_le`).  Seifert pieces have rates at most zero,
Theorem 6.2 (`TuraevViro.seifertBound`).  Hyperbolic ones have a volume proportional to the norm
(`Manifold3.volume_eq_v3_mul_simplicialVolume_proved`) and rates at most proportional to the volume
(`TuraevViro.exists_hyperbolicBound`): off a link few tetrahedra suffice, Thurston's Theorem 2.4,
and their number bounds the rates, Theorem 1.3 with a larger constant
(`TuraevViro.Drilled.upperGrowthRate_le_card`), which do not grow when the link is filled in again,
Corollary 5.3 (`TuraevViro.norm_invariantOdd_le_of_boundaryTori`).  The source quotes
geometrisation; here the pieces (`TuraevViro.Assembly.decompositionExists_of_geometrisation`) come
from the hyperbolisation of atoroidal ones (`Manifold3.seifert_or_finiteVolume_of_isAtoroidal`), the
trichotomy of closed manifolds by the flow with surgery
(`Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_supply`) and elliptisation
(`Riemannian.poincare_and_elliptisation_proved`). -/
theorem exists_upperGrowthRate_le_mul_simplicialVolume_proved :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanHalfSpace 3) M] (k : ℕ) (_ : Manifold3.BoundaryTori M k)
        (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
        (T : GluedTetrahedra M),
        T.upperGrowthRate ≤ ((C * TopManifold.simplicialVolume μ : ℝ) : EReal) :=
  Assembly.exists_upperGrowthRate_le_mul_simplicialVolume_of_hyperbolisation
    Manifold3.seifert_or_finiteVolume_of_isAtoroidal

end TuraevViro

end
