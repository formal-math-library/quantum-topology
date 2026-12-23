import Canon.AlgebraicTopology.Quasicategory.Correspondence

/-!
# The collage of a functor

The collage, or cograph, of a functor `q : C ⥤ B` joins `C` and `B` to one category: besides the
arrows of `C` and those of `B` it has, from an object `c` of `C` to an object `b` of `B`, the arrows
`q c ⟶ b` of `B`. It is the collage of the distributor `(c, b) ↦ Hom_B (q c, b)`.

## Main definitions

* `Published3.FunctorCollage q`: the collage of `q`, a category, with the inclusions
  `Published3.FunctorCollage.inclLeft q` of `C` and `Published3.FunctorCollage.inclRight q` of `B`.
-/

universe v u

namespace Published3

open CategoryTheory

/-- The collage of a functor `q : C ⥤ B`: the category whose objects are those of `C` and those of
`B`. The arrows between two objects of `C`, or between two objects of `B`, are those of `C` or `B`;
an arrow from `c` in `C` to `b` in `B` is an arrow `q c ⟶ b` of `B`, which is composed with arrows
of `B` and, after `q` has been applied to them, with arrows of `C`; there are no arrows from `B` to
`C`.

See more: standard notion (the cograph of a functor, also called its mapping cylinder)
See more: lurie-htt p.114 ; entries p.116
Convention: for ordinary categories `C` and `B` of the same size, as the collage of the distributor `(c, b) ↦ Hom_B (q c, b)`. -/
def FunctorCollage {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B] (q : C ⥤ B) :
    Type u :=
  Distributor.Collage (C := C) (D := B) q.toProfunctorRev

namespace FunctorCollage

variable {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B] (q : C ⥤ B)

/-- The arrows of the collage and their composition. -/
instance : Category.{v} (FunctorCollage q) :=
  Distributor.Collage.category

/-- The inclusion of the source `C` of `q : C ⥤ B` into the collage of `q`. -/
def inclLeft : C ⥤ FunctorCollage q :=
  (Distributor.collage _).inl

/-- The inclusion of the target `B` of `q : C ⥤ B` into the collage of `q`. -/
def inclRight : B ⥤ FunctorCollage q :=
  (Distributor.collage _).inr

end FunctorCollage

end Published3
