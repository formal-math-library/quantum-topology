/-
Restriction of cones over a diagram along a map of the indexing simplicial sets.
-/
import Canon.InfinityCat.OverSlice

/-!
# Restriction of cones over a diagram

The cones over a diagram `p : K ⟶ C` of simplicial sets are the objects of the alternative slice
`C^{/p}`, which is `InfinityCat.altSliceOver p`.  A map `i : L ⟶ K` restricts them to cones over the
diagram `i ≫ p`.

## Main definitions

* `Published3.ConeSlice.restrict i p`: restriction of cones along `i : L ⟶ K`.
-/

universe u

namespace Published3.ConeSlice

open CategoryTheory MonoidalCategory Simplicial InfinityCat

variable {K L C : SSet.{u}}

/-- The map `C^{/p} ⟶ C^{/(i ≫ p)}` of slices that is restriction along a map `i : L ⟶ K` of the
indexing simplicial sets: it keeps the cone point of a cone over `p : K ⟶ C` and those of its legs
that end at the image of `i`.  An `n`-simplex of `C^{/p}` is a map from the alternative join of
`Δ[n]` and `K` to `C` that is `p` on `K`; it is composed with the map of joins that `i` gives.

See more: lurie-htt p.260 -/
noncomputable def restrict (i : L ⟶ K) (p : K ⟶ C) : altSliceOver p ⟶ altSliceOver (i ≫ p) where
  app n := ↾fun s ↦ ⟨⟨(SSet.stdSimplex.obj n.unop ◁ i) ▷ Δ[1] ≫ s.1.1, s.1.2⟩, by
    rw [SSet.ι₀_comp_assoc, s.2.1]
    rfl, by
    rw [SSet.ι₁_comp_assoc, s.2.2]
    rfl⟩
  naturality _ _ _ := rfl

end Published3.ConeSlice
