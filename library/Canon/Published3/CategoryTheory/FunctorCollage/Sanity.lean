import Canon.Published3.CategoryTheory.FunctorCollage
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the collage of a functor

* the objects of the collage are those of `C` and `B`, both are full subcategories, the arrows from
  `c` to `b` are the arrows `q c ⟶ b`, and there are none from `B` to `C`;
* the collage of the functor from a category to a point adds a terminal object to the category;
* values: the arrows from `C` to `B` for a homomorphism of groups and for the identity of a discrete
  category with two objects.
-/

namespace Published3

universe v u

open CategoryTheory

namespace FunctorCollage

section General

variable {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B] (q : C ⥤ B)

/-- Property. The objects of the collage are those of `C` and those of `B`. -/
theorem bijective_sumElim_obj :
    Function.Bijective (Sum.elim (inclLeft q).obj (inclRight q).obj) := by
  refine ⟨?_, ?_⟩
  · rintro (c | b) (c' | b') h <;> cases h <;> rfl
  · rintro (c | b)
    exacts [⟨.inl c, rfl⟩, ⟨.inr b, rfl⟩]

/-- Property. The category `C` is a full subcategory of the collage. -/
theorem bijective_inclLeft_map (c c' : C) :
    Function.Bijective ((inclLeft q).map : (c ⟶ c') → ((inclLeft q).obj c ⟶ (inclLeft q).obj c')) :=
  Function.bijective_id

/-- Property. The category `B` is a full subcategory of the collage. -/
theorem bijective_inclRight_map (b b' : B) :
    Function.Bijective
      ((inclRight q).map : (b ⟶ b') → ((inclRight q).obj b ⟶ (inclRight q).obj b')) :=
  Function.bijective_id

/-- Property. The arrows from an object `c` of `C` to an object `b` of `B` are the arrows `q c ⟶ b`.
They are composed with arrows of `B`, and with arrows of `C` to which `q` has been applied. -/
theorem exists_equiv_hom :
    ∃ e : ∀ (c : C) (b : B), (q.obj c ⟶ b) ≃ ((inclLeft q).obj c ⟶ (inclRight q).obj b),
      ∀ {c c' : C} {b b' : B} (f : c' ⟶ c) (m : q.obj c ⟶ b) (g : b ⟶ b'),
        (inclLeft q).map f ≫ e c b m ≫ (inclRight q).map g = e c' b' (q.map f ≫ m ≫ g) :=
  ⟨fun _ _ => Equiv.refl _, fun _ _ _ => rfl⟩

/-- Property. There are no arrows from an object of `B` to an object of `C`. -/
theorem isEmpty_hom (b : B) (c : C) : IsEmpty ((inclRight q).obj b ⟶ (inclLeft q).obj c) :=
  inferInstanceAs (IsEmpty PEmpty)

end General

/-- Value. For the identity of the discrete category with the objects `true` and `false` the collage
has exactly one arrow from the left `true` to the right `true`, and none to the right `false`. -/
theorem hom_discrete :
    Nonempty (Unique ((inclLeft (𝟭 (Discrete Bool))).obj ⟨true⟩ ⟶ (inclRight _).obj ⟨true⟩)) ∧
      IsEmpty ((inclLeft (𝟭 (Discrete Bool))).obj ⟨true⟩ ⟶ (inclRight _).obj ⟨false⟩) :=
  ⟨⟨⟨⟨𝟙 (⟨true⟩ : Discrete Bool)⟩,
      fun m => Subsingleton.elim (α := (⟨true⟩ : Discrete Bool) ⟶ ⟨true⟩) m _⟩⟩,
    ⟨fun m => Bool.noConfusion
      (Discrete.eq_of_hom (X := (⟨true⟩ : Discrete Bool)) (Y := ⟨false⟩) m)⟩⟩

/-- Value. A homomorphism from a group `G` to the group `ℤ/3` is a functor between categories with
one object. Its collage has three arrows from the object of `G` to the object of `ℤ/3`. -/
theorem card_hom_singleObj {G : Type} [Group G] (f : G →* Multiplicative (ZMod 3)) :
    Nat.card ((inclLeft (SingleObj.mapHom _ _ f)).obj (SingleObj.star G) ⟶
      (inclRight _).obj (SingleObj.star _)) = 3 :=
  Nat.card_zmod 3

/-- Example. In the collage of the functor from a category to a point, the point is a terminal
object: the collage adds a terminal object to the category. -/
theorem nonempty_isTerminal (C : Type u) [SmallCategory C] :
    Nonempty (Limits.IsTerminal
      ((inclRight ((Functor.const C).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1}))).obj ⟨⟨⟩⟩)) := by
  let u : Unique ((⟨⟨⟩⟩ : Discrete PUnit.{u + 1}) ⟶ ⟨⟨⟩⟩) :=
    ⟨⟨𝟙 _⟩, fun m => Subsingleton.elim m _⟩
  have h : ∀ X : FunctorCollage ((Functor.const C).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})),
      Nonempty (Unique (X ⟶ (inclRight _).obj ⟨⟨⟩⟩)) := by
    rintro (c | ⟨⟨⟩⟩)
    exacts [⟨u⟩, ⟨u⟩]
  have := fun X => (h X).some
  exact ⟨Limits.IsTerminal.ofUnique _⟩

end FunctorCollage

end Published3
