/-
Basic data of a pivotal category.
-/
import Canon.ModifiedTrace
import Canon.TensorCat.Pivotal

/-!
# Basic data

The graphs from which modified 6j-symbols are made have edges coloured by simple objects `V i`,
one of each class, and reversing an edge replaces `i` by `i*`. Basic data identify `V i` with the
dual of `V i*`, in such a way that the pairing of `V i*` with `V i` is the same from both sides.

## Main definitions

* `FurtherTheory.BasicData k V`: basic data on the family of objects `V`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

/-- *Basic data* on a family of objects `V i` of a `k`-linear pivotal category: the objects are
simple, different ones have no non-zero morphisms between them, and there are an involution
`i ↦ i*` of the indices and isomorphisms `w_i` from `V i` to the dual of `V i*` for which the two
pairings of `V i*` with `V i`, one by `w_{i*}` and the evaluation of `V i`, the other by `w_i` and
the evaluation of `V i*` on the right, are equal for every `i`.

See more: gpt-modified-6j-symbols p.5 -/
structure BasicData (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {I : Type*}
    (V : I → C) where
  /-- The involution `i ↦ i*`. -/
  star : I → I
  /-- It is an involution. -/
  star_star : ∀ i, star (star i) = i
  /-- The objects are simple. -/
  isSimple : ∀ i, ModifiedTrace.IsSimple k (V i)
  /-- There is no non-zero morphism between two different ones. -/
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0
  /-- The isomorphism `w_i` from `V i` to the dual of `V j`, where `j = i*`. -/
  iso : ∀ i j, star i = j → (V i ≅ ((V j)ᘁ : C))
  /-- The two pairings of `V j` with `V i`, where `j = i*`, are equal. -/
  pairing_eq : ∀ i j (h : star i = j) (h' : star j = i),
    (iso j i h').hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) =
      V j ◁ (iso i j h).hom ≫
        (PivotalCategoryB.pivotalIso (V j)).hom ▷ ((V j)ᘁ : C) ≫
          ε_ ((V j)ᘁ : C) (((V j)ᘁ : C)ᘁ : C)

end FurtherTheory
