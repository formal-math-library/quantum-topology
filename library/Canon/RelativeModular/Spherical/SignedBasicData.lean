/-
Basic data with signs of a pivotal category.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.ModifiedTrace

/-!
# Basic data with signs

Modified 6j-symbols are made from graphs whose edges are coloured by simple objects `V i`, one of
each class, and reversing an edge replaces `i` by `i*`. This needs isomorphisms of `V i` with the
dual of `V i*` for which the pairing of `V i*` with `V i` is the same from both sides. On an object
that is isomorphic to its own dual the two pairings agree up to a sign, whatever the isomorphism:
the second Frobenius–Schur indicator of the object. Where it is `-1` they are opposite. With these
signs such isomorphisms exist for every family of simple objects that is closed under duals.

## Main definitions

* `FurtherTheory.indicatorSign k V`: the sign of an object.
* `FurtherTheory.SignedBasicData k V star`: basic data on the family of objects `V`, for the
  involution `star` of its indices.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

open Classical in
/-- The sign of an object: its second Frobenius–Schur indicator where this is a sign, and `1` where
it is zero, as for a simple object that is not isomorphic to its own dual. -/
noncomputable def indicatorSign (V : C) : ℤˣ :=
  if FrobeniusSchur.indicator k 2 V = 0 ∨ FrobeniusSchur.indicator k 2 V = 1 then 1 else -1

/-- *Basic data with signs* on a family of objects `V i` of a `k`-linear pivotal category, for an
involution `i ↦ i*` of the indices: the objects are simple, different ones have no non-zero
morphisms between them, and there are isomorphisms `w_i` from `V i` to the dual of `V i*` such that
the two pairings of `V i*` with `V i` are equal, one by `w_{i*}` and the evaluation of `V i`, the
other by `w_i` and the evaluation of `V i*` on the right. Only if `V i` is isomorphic to its own
dual and has the Frobenius–Schur indicator `-1`, so that no isomorphism gives equal pairings, are
they opposite instead.

See more: gpt-modified-6j-symbols p.5
See more: snyder-tingley-half-twist p.16
Convention: the source is the case that all signs are `1`, and they are for every family that has its basic data; the sign `-1` of an object with the Frobenius–Schur indicator `-1` is a default outside the source's domain. -/
structure SignedBasicData {I : Type*} (V : I → C) (star : I → I) where
  /-- The map `i ↦ i*` is an involution. -/
  star_star : ∀ i, star (star i) = i
  /-- The objects are simple. -/
  isSimple : ∀ i, ModifiedTrace.IsSimple k (V i)
  /-- There is no non-zero morphism between two different ones. -/
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0
  /-- The isomorphism `w_i` from `V i` to the dual of `V j`, where `j = i*`. -/
  iso : ∀ i j, star i = j → (V i ≅ ((V j)ᘁ : C))
  /-- The two pairings of `V j` with `V i`, where `j = i*`, are equal up to the sign of `V i`. -/
  pairing_eq : ∀ i j (h : star i = j) (h' : star j = i),
    (iso j i h').hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) =
      indicatorSign k (V i) • (V j ◁ (iso i j h).hom ≫
        (PivotalCategoryB.pivotalIso (V j)).hom ▷ ((V j)ᘁ : C) ≫
          ε_ ((V j)ᘁ : C) (((V j)ᘁ : C)ᘁ : C))

end FurtherTheory
