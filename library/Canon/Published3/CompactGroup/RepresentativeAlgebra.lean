import Canon.Lie.Complexification
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.ContinuousMap.Star

/-!
# The algebra of representative functions

A continuous complex function on a topological group is representative if its translates span a
finite-dimensional space (`IsRepresentativeFunction`). These functions form a star subalgebra of
the continuous functions: the translates of a sum, a product or a conjugate lie in the sum, the
product or the conjugate of the spaces of translates.

## Main definition

* `Published3.representativeAlgebra G`: the algebra of representative functions on `G`.
-/

namespace Published3

/-- A continuous function is representative if its translates lie in a finite-dimensional space. -/
theorem isRepresentativeFunction_of_forall_mem {G : Type*} [Group G] [TopologicalSpace G]
    {f : G → ℂ} (hf : Continuous f) {S : Submodule ℂ (G → ℂ)} (hS : S.FG)
    (h : ∀ g, (fun x => f (x * g)) ∈ S) : IsRepresentativeFunction f := by
  have := Module.Finite.iff_fg.2 hS
  exact ⟨hf, Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 h))⟩

/-- The **algebra of representative functions** on the topological group `G`: the star subalgebra
of the continuous functions `f : G → ℂ` whose translates span a finite-dimensional space.

Original citation: Bröcker, tom Dieck, Representations of Compact Lie Groups.
See more: standard notion (Bavuma, Russo and Stevenson, A note on the Peter-Weyl theorem, arXiv:2603.07105,
Definition 2.11; Casselman, Compact groups as algebraic groups) -/
def representativeAlgebra (G : Type*) [Group G] [TopologicalSpace G] :
    StarSubalgebra ℂ C(G, ℂ) where
  carrier := {f | IsRepresentativeFunction f}
  mul_mem' {f g} hf hg := isRepresentativeFunction_of_forall_mem (f * g).continuous
    (Submodule.FG.mul (Module.Finite.iff_fg.1 hf.2) (Module.Finite.iff_fg.1 hg.2)) fun x =>
      Submodule.mul_mem_mul (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨x, rfl⟩)
  add_mem' {f g} hf hg := isRepresentativeFunction_of_forall_mem (f + g).continuous
    (Submodule.FG.sup (Module.Finite.iff_fg.1 hf.2) (Module.Finite.iff_fg.1 hg.2)) fun x =>
      Submodule.add_mem_sup (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨x, rfl⟩)
  algebraMap_mem' c := isRepresentativeFunction_of_forall_mem (algebraMap ℂ C(G, ℂ) c).continuous
    (Submodule.fg_span_singleton fun _ => c) fun _ => Submodule.mem_span_singleton_self _
  star_mem' {f} hf := isRepresentativeFunction_of_forall_mem (star f).continuous
    (Submodule.FG.map (starLinearEquiv ℂ : (G → ℂ) ≃ₗ⋆[ℂ] (G → ℂ)).toLinearMap
      (Module.Finite.iff_fg.1 hf.2)) fun x =>
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)

end Published3
