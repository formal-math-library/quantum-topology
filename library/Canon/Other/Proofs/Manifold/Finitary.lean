import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Sets.Opens

/-!
# Finitary topological manifolds

A topological `n`-manifold is finitary when it has a finite good cover by copies of `ℝⁿ`.
-/

open TopologicalSpace

namespace Canon

/-- A finitary `n`-manifold: a Hausdorff space with a finite open cover such that every non-empty
intersection of members of the cover is homeomorphic to `ℝⁿ`, so in particular every non-empty
member is.


-/
def IsFinitaryManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  T2Space M ∧ ∃ (ι : Type) (_ : Fintype ι) (U : ι → Opens M), (⨆ i, U i) = ⊤ ∧
    ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens M) : Set M).Nonempty →
      Nonempty (((s.inf U : Opens M) : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))

end Canon
