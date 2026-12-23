import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.FiberBundle.Basic

/-!
# Bundle maps

A bundle map between real vector bundles, over possibly different spaces, is a continuous map of
the total spaces that carries every fibre by a linear isomorphism onto a fibre.  Such a map
identifies the first bundle with the pullback of the second one along a map of base spaces.

## Main definitions

* `Published2.StructuredBordism.IsBundleMap Φ`: `Φ` is a bundle map.
-/

open Bundle

namespace Published2.StructuredBordism

variable {X X' F F' : Type*} {E : X → Type*} {E' : X' → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]

/-- The map `Φ` from the total space of the real vector bundle `E` to that of `E'` is a **bundle
map**: it is continuous, and it carries the fibre of `E` over any point `x` by a linear isomorphism
onto the fibre of `E'` over some point `y`.

See more: gmtw-homotopy-type-cobordism p.19 -/
def IsBundleMap (Φ : TotalSpace F E → TotalSpace F' E') : Prop :=
  Continuous Φ ∧ ∀ x, ∃ (y : X') (e : E x ≃ₗ[ℝ] E' y), ∀ v, Φ ⟨x, v⟩ = ⟨y, e v⟩

end Published2.StructuredBordism
