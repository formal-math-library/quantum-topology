import Canon.Homfly.SkeinCategory

/-!
# The functor from framed tangles to the framed HOMFLY-PT skein category

## Main definitions

* `Published2.HomflySkeinCategory.tangleFunctor`: the functor that sends a framed tangle to its
  class in the skein category.
-/

noncomputable section

namespace Published2.HomflySkeinCategory

open CategoryTheory Homfly TangleB

variable {k : Type*} [Field k]

/-- The **canonical functor** from the category of framed oriented tangles to the framed HOMFLY-PT
skein category: it keeps the sign words and sends a framed tangle to its class modulo the skein
relations.

Original citation: Turaev, The Yang–Baxter equation and invariants of links.
See more: standard notion (Brundan, Representations of the oriented skein category, arXiv:1712.08953, Section
1.1 (after Turaev, 1988): the functor from framed tangles to their classes modulo the skein
relations)
See more: blanchet-hecke-algebras-modular p.4
Convention: sign words stand for the discs with framed points of the source, whose category has the classes of framed links in the cylinder as its morphisms. -/
def tangleFunctor (x v : kˣ) (z δ : k) : FT ⥤ SkeinCategory k x v z δ where
  obj u := SkeinCategory.obj x v z δ u
  map T := SkeinCategory.mk x v z δ T
  map_id u := (skeinTensorIdeal k x v z δ).quotientFunctor.map_id (wordObj k u)
  map_comp {u w y} S T := (congrArg (skeinTensorIdeal k x v z δ).quotientFunctor.map
    (FreeLinear.single_comp_single (X := wordObj k u) (Y := wordObj k w) (Z := wordObj k y) S
      T).symm).trans ((skeinTensorIdeal k x v z δ).quotientFunctor.map_comp _ _)

end Published2.HomflySkeinCategory
