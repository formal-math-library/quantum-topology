/-
The diffeomorphisms of a manifold that are the identity near a subset.
-/
import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms that are the identity near a subset

## Main definitions

* `Published2.diffeoGroupNear o A`: the group of the orientation-preserving diffeomorphisms of an
  oriented manifold that restrict to the identity near the subset `A`.
-/

open scoped Manifold ContDiff Topology

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The group `Diff⁺(M; A)` of the orientation-preserving diffeomorphisms of an oriented manifold
`M` that restrict to the **identity near** the subset `A`, that is, on some neighbourhood of `A`.

See more: gmtw-homotopy-type-cobordism p.21
Convention: for any subset, such as a simple closed curve in a surface, where the source takes the boundary of `M`; other boundary points may move. A diffeomorphism is a homeomorphism that is smooth with smooth inverse. -/
def diffeoGroupNear (o : Manifold.Orientation I M) (A : Set M) : Subgroup (M ≃ₜ M) where
  carrier := {f | f ∈ Surface.orientationPreserving o ∧ ∀ᶠ x in 𝓝ˢ A, f x = x}
  one_mem' := ⟨one_mem _, .of_forall fun _ => rfl⟩
  mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1, by
    filter_upwards [hf.2, hg.2] with x hfx hgx
    exact (congrArg f hgx).trans hfx⟩
  inv_mem' := fun {f} hf => ⟨inv_mem hf.1, by
    filter_upwards [hf.2] with x hfx
    exact f.symm_apply_eq.2 hfx.symm⟩

end Published2
