import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product

/-!
# Path classes in a power of a space

The map of powers given by a map of index sets sends the path class of a family to that of the
reindexed family.
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X] {I J : Type*}

/-- A map of index sets sends a product of path classes to the reindexed product. -/
theorem map_pi_reindex (f : J → I) {a b : I → X} (γ : ∀ i, Path.Homotopic.Quotient (a i) (b i)) :
    (Path.Homotopic.pi γ).map ⟨fun y ↦ y ∘ f, by fun_prop⟩ =
      Path.Homotopic.pi (as := a ∘ f) (bs := b ∘ f) (fun j ↦ γ (f j)) := by
  rw [← Path.Homotopic.pi_proj ((Path.Homotopic.pi γ).map _)]
  congr 1
  funext j
  rw [← Path.Homotopic.proj_pi (f j) γ]
  induction Path.Homotopic.pi γ using Path.Homotopic.Quotient.ind with | mk p => rfl

end Canon

end
