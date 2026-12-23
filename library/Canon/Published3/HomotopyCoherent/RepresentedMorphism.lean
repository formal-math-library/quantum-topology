import Canon.HigherCat.CoherentNat
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Morphisms represented by homotopy coherent natural transformations

The homotopy category of diagrams of simplicial sets on a small category is the localisation at the
levelwise weak homotopy equivalences. A homotopy coherent natural transformation represents a
morphism of it. By Vogt's theorem, for a target diagram of Kan complexes, the morphisms are in this
way the homotopy classes of homotopy coherent natural transformations.

## Main definitions

* `Published3.RepresentsMorphism L c m`: the homotopy class `c` represents the morphism `m`.
-/

universe u

open CategoryTheory HigherCat

namespace Published3

variable {D : Type} [SmallCategory D] {H : Type*} [Category* H]

/-- Let `L` be the localisation of the category of diagrams of simplicial sets on `D` at the
levelwise weak homotopy equivalences. A homotopy class `c` of homotopy coherent natural
transformations from `F` to `G` **represents** a morphism `m` from `L F` to `L G` if there are a
levelwise weak homotopy equivalence `r` from `G` to a diagram `G'` and a natural transformation `f`
from `F` to `G'` such that `c` followed by `r` is the homotopy class of `f` and `m` followed by
`L r` is `L f`.

See more: standard notion (the correspondence in Vogt's theorem; Cordier–Porter, Vogt's theorem on categories of homotopy coherent diagrams)
Convention: written down for every functor `L` and all diagrams, but meant for the localisation `L` and a diagram `G` of Kan complexes, where classes and morphisms correspond one to one. -/
def RepresentsMorphism (L : (D ⥤ SSet.{u}) ⥤ H) {F G : D ⥤ SSet.{u}}
    (c : SSet.π₀ (coherentNat F G)) (m : L.obj F ⟶ L.obj G) : Prop :=
  ∃ (G' : D ⥤ SSet.{u}) (r : G ⟶ G') (f : F ⟶ G'), (∀ d, IsWeakEquivalence (r.app d)) ∧
    SSet.mapπ₀ (coherentNat.postcomp F r) c = SSet.π₀.mk (coherentNat.ofNatTrans f) ∧
      m ≫ L.map r = L.map f

end Published3
