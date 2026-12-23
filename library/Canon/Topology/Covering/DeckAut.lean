import Canon.Topology.Covering.Deck

/-!
# The deck transformation group of a connected covering

For a connected covering `f : T₀ → T`, an object `(T₀, f)` of the category `Cov(T)` of connected
coverings of `T`, the group `Aut(T₀/T)` of deck transformations of `f` is the automorphism group
of `(T₀, f)` in `Cov(T)`.

## Main definitions

* `TopCat.Covering.DeckAut P`: the group `Aut(T₀/T)` of deck transformations of the connected
  covering `P = (T₀, f)` of `T`.
-/

universe u

open CategoryTheory

namespace TopCat.Covering

/-- The group `Aut(T₀/T)` of deck transformations of a connected covering `f : T₀ → T`, given as
an object `P = (T₀, f)` of the category `Cov(T)` of connected coverings of `T`: the automorphism
group of `P` in `Cov(T)`.  Here `Cov(T)` is the full subcategory of the spaces over `T` whose
structure map is a covering map with connected total space, with the continuous maps over `T`
as morphisms.  The elements of the group are the continuous maps `g : T₀ → T₀` with `f ∘ g = f`
that have an inverse `T₀ → T₀` with the same property; the product is composition of maps,
`(g * g') x = g (g' x)`, and the unit is the identity of `T₀`.

The source takes for `T` a space of the homotopy type of the classifying space `BH` of a finite
abelian group `H`.  It then identifies the group with `H / H₀`, where `H₀` is the image of the
fundamental group of `T₀`, and lets it act on the lift of the covering over an orbispace; the
definition of the group uses neither.

See more: lurie-ec3 p.158
Convention: for every covering with connected total space of any space `T`, not only of a `T` of the homotopy type of `BH`; the identification with `H/H₀` and the action on the lift over an orbispace are assertions about this group, not part of it; `(g * g') x = g (g' x)`. -/
abbrev DeckAut {T : TopCat.{u}} (P : (isConnectedCovering T).FullSubcategory) : Type u :=
  Aut P

end TopCat.Covering
