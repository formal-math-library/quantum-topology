import Canon.Lemmas.Links2.CoherentPower.Families

/-!
# Homotopy coherent transformations out of a product with a simplicial set

The product of a diagram `F` of simplicial sets with a simplicial set `K` is the tensor of `F` with
`K` for the spaces of homotopy coherent transformations: a transformation out of `F × K` is a map
from `K` to the transformations out of `F`.

## Main definitions

* `Published2.CoherentPower.tensorIso F G K`: the isomorphism that says so.
-/

universe u

open CategoryTheory MonoidalCategory HigherCat

namespace Published2.CoherentPower

/-- The tensor isomorphism for the spaces of homotopy coherent transformations between diagrams of
simplicial sets: the space of the transformations out of the product of `F` with a simplicial set
`K` is the simplicial set of maps from `K` to the space of the transformations out of `F`.

See more: standard textbooks -/
def tensorIso {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    coherentNat (F ⊗ (Functor.const D).obj K) G ≅ (ihom K).obj (coherentNat F G) where
  hom := MonoidalClosed.curry (coherentNat.ofFamily (toParameter (coherentNat.universal _ G))
    (isCoherent_toParameter (coherentNat.universal_isCoherent _ G)))
  inv := coherentNat.ofFamily
    (ofParameter ((coherentNat.universal F G).comap ((ihom.ev K).app (coherentNat F G))))
    (isCoherent_ofParameter ((coherentNat.universal_isCoherent F G).comap _))
  hom_inv_id := by
    refine coherentNat.hom_ext_universal ?_
    rw [CoherentFamily.comap_comp, universal_comap_ofFamily, comap_ofParameter,
      ← CoherentFamily.comap_comp, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      universal_comap_ofFamily]
    rfl
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective (coherentNat.hom_ext_universal ?_)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      CoherentFamily.comap_comp, universal_comap_ofFamily, comap_toParameter,
      universal_comap_ofFamily, MonoidalClosed.uncurry_id_eq_ev]
    rfl

end Published2.CoherentPower
