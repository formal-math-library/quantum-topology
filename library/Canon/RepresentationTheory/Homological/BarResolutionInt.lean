/-
The bar resolution of the integers as a trivial module over a group.
-/
import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# The bar resolution of `ℤ` over a group

For a group `G`, the bar resolution of the trivial `G`-module `ℤ` is the resolution by the free
`ℤ[G]`-modules `P i = ℤ[G ^ (i + 1)]` on which `G` acts through the first coordinate. It is the
case `k = ℤ` of Mathlib's `Rep.barResolution`, which is written with `P i` as the finitely
supported functions `G ^ i →₀ ℤ[G]`: the tuple `(g₀, g₁, …, gᵢ)` is the function supported at
`(g₁, …, gᵢ)` with value the basis element `g₀` of `ℤ[G]`.

## Main definitions

* `Rep.barResolutionInt G`: the bar resolution of `ℤ` over `G`.
-/

namespace Rep

/-- The bar resolution of `ℤ` as a trivial module over a group `G`: the projective resolution
`⋯ ⟶ P 2 ⟶ P 1 ⟶ P 0 ⟶ ℤ` of the trivial representation of `G` on `ℤ`, where `P i` is the
free abelian group on the tuples `(g₀, g₁, …, gᵢ)` of elements of `G`, the group acts by
`g • (g₀, g₁, …, gᵢ) = (g * g₀, g₁, …, gᵢ)`, the differential `P i ⟶ P (i - 1)` is
`(g₀, …, gᵢ) ↦ (g₀ * g₁, g₂, …, gᵢ) - (g₀, g₁ * g₂, …, gᵢ) + ⋯ +
(-1) ^ (i - 1) • (g₀, …, gᵢ₋₁ * gᵢ) + (-1) ^ i • (g₀, …, gᵢ₋₁)`, and the augmentation
`P 0 ⟶ ℤ` sends every `(g₀)` to `1`. It is Mathlib's `Rep.barResolution` over the ring `ℤ`,
where the tuple `(g₀, g₁, …, gᵢ)` is written
`Finsupp.single (g₁, …, gᵢ) (MonoidAlgebra.single g₀ 1)`.

See more: egno-tensor-categories p.24
See more: egno-tensor-categories p.24 -/
noncomputable abbrev barResolutionInt (G : Type) [Group G] :
    CategoryTheory.ProjectiveResolution (Rep.trivial ℤ G ℤ) :=
  Rep.barResolution ℤ G

end Rep
