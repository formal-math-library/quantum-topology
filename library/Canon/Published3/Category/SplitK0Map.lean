import Canon.Lemmas.KTheory.SplitK0

/-!
# Functoriality of the split Grothendieck group

An additive functor sends isomorphisms `X ≅ Y ⊞ Z` to isomorphisms `F X ≅ F Y ⊞ F Z`, so it
induces a homomorphism of split Grothendieck groups. An additive equivalence of a category with
itself induces an automorphism.

## Main definitions

* `Published3.splitK0Map F`: the homomorphism `[X] ↦ [F X]` induced by an additive functor `F`.
* `Published3.splitK0Aut e`: the automorphism `[X] ↦ [e X]` induced by an additive
  self-equivalence `e`.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits KTheory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The homomorphism `K₀(C) → K₀(D)` of split Grothendieck groups induced by an additive functor
`F` from the additive category `C` to the additive category `D`: it sends the class `[X]` of an
object `X` of `C` to the class `[F X]`.

See more: standard textbooks -/
def splitK0Map {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] : SplitK0 C →+ SplitK0 D :=
  SplitK0.map F

/-- The automorphism of the split Grothendieck group `K₀(C)` induced by an additive equivalence
`e` of the additive category `C` with itself: it sends the class `[X]` of an object to the class
`[e X]`, and its inverse is induced by the quasi-inverse of `e`.

See more: standard textbooks -/
def splitK0Aut (e : C ≌ C) [e.functor.Additive] : SplitK0 C ≃+ SplitK0 C :=
  AddMonoidHom.toAddEquiv (SplitK0.map e.functor) (SplitK0.map e.inverse)
    ((SplitK0.map_comp _ _).symm.trans ((SplitK0.map_congr e.unitIso.symm).trans SplitK0.map_id))
    ((SplitK0.map_comp _ _).symm.trans ((SplitK0.map_congr e.counitIso).trans SplitK0.map_id))

end Published3
