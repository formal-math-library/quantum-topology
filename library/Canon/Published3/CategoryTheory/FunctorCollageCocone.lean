import Canon.Published3.CategoryTheory.FunctorCollage
import Mathlib.CategoryTheory.Comma.Basic

/-!
# The universal property of the collage of a functor

The collage of a functor `q : C ⥤ B` contains `C` and `B`, and an arrow from `c` to `q c` for every
object `c` of `C`. Functors out of the collage are given by functors `F` on `C` and `G` on `B` with
a natural transformation `F ⟶ q ⋙ G`: the collage is the oplax colimit of `q`.

## Main definitions

* `Published3.FunctorCollage.Cocone q E`: the triples of functors `F : C ⥤ E` and `G : B ⥤ E` with a
  natural transformation `F ⟶ q ⋙ G`.
* `Published3.FunctorCollage.cocone q`: the inclusions of `C` and `B` into the collage of `q`, with
  the arrows `c ⟶ q c`.
* `Published3.FunctorCollage.desc s`: the functor out of the collage given by such a triple `s`.
* `Published3.FunctorCollage.map f g α`: the functor between the collages of two functors given by a
  square of functors.
-/

universe v v₃ u u₃

namespace Published3.FunctorCollage

open CategoryTheory

variable {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B]

/-- The oplax cocones on a functor `q : C ⥤ B` with vertex a category `E`: the triples `s` of a
functor `s.left : C ⥤ E`, a functor `s.right : B ⥤ E` and a natural transformation `s.hom` from
`s.left` to `q` followed by `s.right`. -/
abbrev Cocone (q : C ⥤ B) (E : Type u₃) [Category.{v₃} E] :=
  Comma (𝟭 (C ⥤ E)) ((Functor.whiskeringLeft C B E).obj q)

/-- The inclusions of `C` and of `B` into the collage of a functor `q : C ⥤ B`, with the natural
transformation from the inclusion of `C` to `q` followed by the inclusion of `B` whose component at
`c` is the arrow from `c` to `q c` given by the identity of `q c`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.579; Riehl, Verity (2022), Elements of ∞-Category Theory, p.580.
See more: Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, Proposition 3.3.5
(edges χ_a: proof of Lemma 3.3.4); Loregian–Riehl, Categorical notions of fibration,
arXiv:1806.06129, Definition 4.3.1; Ahrens–North–Shulman–Tsementzis, The Univalence Principle,
arXiv:2102.06275
Convention: for ordinary categories. -/
def cocone (q : C ⥤ B) : Cocone q (FunctorCollage q) where
  left := inclLeft q
  right := inclRight q
  hom :=
    { app := fun c => (𝟙 (q.obj c) : q.obj c ⟶ q.obj c)
      naturality := fun _ _ f =>
        ((Category.comp_id (q.map f)).trans (Category.id_comp (q.map f)).symm :) }

/-- The functor out of the collage of `q : C ⥤ B` given by functors `F` on `C` and `G` on `B` and a
natural transformation `τ` from `F` to `q` followed by `G`. It is `F` on `C` and `G` on `B`, and it
sends the arrow from `c` to `b` given by `m : q c ⟶ b` to the composite of `τ` at `c` and `G m`.

See more: standard notion (R. Street, Fibrations in bicategories) -/
def desc {q : C ⥤ B} {E : Type u₃} [Category.{v₃} E] (s : Cocone q E) : FunctorCollage q ⥤ E where
  obj
    | .inl c => s.left.obj c
    | .inr b => s.right.obj b
  map {X Y} m := match X, Y, m with
    | .inl _, .inl _, f => s.left.map f
    | .inr _, .inr _, g => s.right.map g
    | .inl c, .inr _, m => s.hom.app c ≫ s.right.map m
  map_id := by
    rintro (c | b)
    · exact s.left.map_id c
    · exact s.right.map_id b
  map_comp := by
    have left : ∀ {c c' : C} {b : B} (f : c ⟶ c') (m : q.obj c' ⟶ b),
        s.hom.app c ≫ s.right.map (q.map f ≫ m) =
          s.left.map f ≫ s.hom.app c' ≫ s.right.map m := fun f m => by
      rw [s.right.map_comp]
      exact (s.hom.naturality_assoc f _).symm
    have right : ∀ {c : C} {b b' : B} (m : q.obj c ⟶ b) (g : b ⟶ b'),
        s.hom.app c ≫ s.right.map (m ≫ g) = (s.hom.app c ≫ s.right.map m) ≫ s.right.map g :=
      fun m g => by rw [s.right.map_comp, Category.assoc]
    rintro (_ | _) (_ | _) (_ | _) m n
    exacts [s.left.map_comp m n, left m n, PEmpty.elim n, right m n, PEmpty.elim m, PEmpty.elim m,
      PEmpty.elim n, s.right.map_comp m n]

/-- The functor from the collage of `q : C ⥤ B` to the collage of `q' : C' ⥤ B'` induced by functors
`f : C ⥤ C'` and `g : B ⥤ B'` with a natural transformation `α` from `f` followed by `q'` to `q`
followed by `g`, for example by a commuting square of functors. It is `f` on `C` and `g` on `B`, and
it sends the arrow given by `m : q c ⟶ b` to the arrow given by the composite of `α` at `c` and
`g m`.

See more: standard textbooks -/
def map {q : C ⥤ B} {C' : Type u₃} [Category.{v₃} C'] {B' : Type u₃} [Category.{v₃} B']
    {q' : C' ⥤ B'} (f : C ⥤ C') (g : B ⥤ B') (α : f ⋙ q' ⟶ q ⋙ g) :
    FunctorCollage q ⥤ FunctorCollage q' :=
  desc
    { left := f ⋙ (cocone q').left
      right := g ⋙ (cocone q').right
      hom := Functor.whiskerLeft f (cocone q').hom ≫ Functor.whiskerRight α (cocone q').right }

end Published3.FunctorCollage
