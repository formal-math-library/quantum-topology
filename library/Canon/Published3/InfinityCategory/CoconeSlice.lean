/-
The infinity-category of cocones under a diagram: cone points, objects and functoriality.
-/
import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Cocones under a diagram

The cocones under a diagram `p : K ⟶ C` of simplicial sets are the objects of the alternative
slice `C^{p/}`, which is `InfinityCat.altSlice p`.  This file names its projection to `C`, the
object that a natural transformation from `p` to a constant diagram gives, and the maps that come
from a map out of `C` and from a map into `K`.

## Main definitions

* `Published3.CoconeSlice.apex p`: the projection `C^{p/} ⟶ C` to the cone point.
* `Published3.CoconeSlice.ofHomotopy H`: the cocone of a natural transformation `H` from `p` to the
  constant diagram at `x`.
* `Published3.CoconeSlice.map F p`: composition of cocones with `F : C ⟶ D`.
* `Published3.CoconeSlice.restrict i p`: restriction of cocones along `i : L ⟶ K`.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace Published3.CoconeSlice

variable {K L C D : SSet.{u}}

/-- The projection `C^{p/} ⟶ C` from the cocones under a diagram `p : K ⟶ C` to `C`: it sends a
cocone to its cone point.  An `n`-simplex of `C^{p/}` is a map from the alternative join of `K`
and `Δ[n]` to `C` that is `p` on `K`, and it goes to the `n`-simplex that this map is on `Δ[n]`.

See more: lurie-htt p.259 -/
noncomputable def apex (p : K ⟶ C) : altSlice p ⟶ C :=
  altSlice.forget p

/-- The cocone under `p : K ⟶ C` with cone point `x` that is given by a natural transformation
`H` from `p` to the constant diagram at `x`, as an object of `C^{p/}`.  The transformation is a
map from the product of `K` and `Δ[1]` to `C`, which is `p` over the vertex `0` of `Δ[1]` and
constant at `x` over the vertex `1`.

See more: lurie-htt p.259 ; lurie-htt p.257 -/
noncomputable def ofHomotopy {p : K ⟶ C} {x : C _⦋0⦌} (H : SSet.Homotopy p (SSet.const x)) :
    (altSlice p) _⦋0⦌ :=
  altSlice.coconeVertexOf H.h x H.h₀ H.h₁

/-- The map `C^{p/} ⟶ D^{(p ≫ F)/}` of slices that is composition with a map `F : C ⟶ D`: it sends a
cocone under `p` with cone point `x` to its image under `F`, a cocone under `p ≫ F` with cone point
`F x`.

See more: lurie-htt p.259 -/
noncomputable def map (F : C ⟶ D) (p : K ⟶ C) : altSlice p ⟶ altSlice (p ≫ F) :=
  altSlice.postcomp F rfl

/-- The map `C^{p/} ⟶ C^{(i ≫ p)/}` of slices that is restriction along a map `i : L ⟶ K` of the
indexing simplicial sets: it keeps the cone point of a cocone under `p` and those of its legs that
start at the image of `i`.

See more: lurie-htt p.259 -/
noncomputable def restrict (i : L ⟶ K) (p : K ⟶ C) : altSlice p ⟶ altSlice (i ≫ p) :=
  altSlice.restrict i p

end Published3.CoconeSlice
