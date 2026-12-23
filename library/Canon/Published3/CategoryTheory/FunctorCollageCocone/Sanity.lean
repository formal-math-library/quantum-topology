import Canon.Published3.CategoryTheory.FunctorCollageCocone
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests of the universal property of the collage of a functor

* every arrow from `c` to an object of `B` factors uniquely through the arrow `c ⟶ q c`;
* the functor given by an oplax cocone restricts to the cocone, and it is the only one that does;
* the functor induced by a square restricts to the sides of the square, and it respects identities
  and the pasting of squares;
* a value: the functor to the category of types given by the doubling of integers.
-/

namespace Published3.FunctorCollage

universe v v₃ u u₃

open CategoryTheory

section General

variable {C : Type u} [Category.{v} C] {B : Type u} [Category.{v} B] {q : C ⥤ B}
  {E : Type u₃} [Category.{v₃} E]

/-- Property. Every arrow from an object `c` of `C` to an object `b` of `B` factors through the
arrow from `c` to `q c`, by exactly one arrow of `B`. -/
theorem existsUnique_hom_comp (c : C) (b : B)
    (m : (cocone q).left.obj c ⟶ (cocone q).right.obj b) :
    ∃! g : q.obj c ⟶ b, (cocone q).hom.app c ≫ (cocone q).right.map g = m :=
  ⟨m, Category.id_comp (obj := B) m,
    fun g h => (Category.id_comp (obj := B) g).symm.trans h⟩

/-- Property. The functor given by a cocone restricts to the functor of the cocone on `C`. -/
theorem left_comp_desc (s : Cocone q E) : (cocone q).left ⋙ desc s = s.left :=
  rfl

/-- Property. The functor given by a cocone restricts to the functor of the cocone on `B`. -/
theorem right_comp_desc (s : Cocone q E) : (cocone q).right ⋙ desc s = s.right :=
  rfl

/-- Property. The functor given by a cocone sends the arrows `c ⟶ q c` to the natural transformation
of the cocone. -/
theorem whiskerRight_hom_desc (s : Cocone q E) :
    Functor.whiskerRight (cocone q).hom (desc s) = s.hom := by
  ext c
  exact (congrArg (s.hom.app c ≫ ·) (s.right.map_id (q.obj c))).trans (Category.comp_id _)

/-- Property. Every functor out of the collage is given by its restrictions to `C` and `B` and its
values at the arrows `c ⟶ q c`. -/
theorem desc_restrict (H : FunctorCollage q ⥤ E) :
    desc { left := (cocone q).left ⋙ H
           right := (cocone q).right ⋙ H
           hom := Functor.whiskerRight (cocone q).hom H } = H := by
  refine Functor.hext (by rintro (_ | _) <;> rfl) ?_
  rintro (c | b) (c' | b') m
  · rfl
  · refine heq_of_eq ((H.map_comp ((cocone q).hom.app c) ((cocone q).right.map m)).symm.trans ?_)
    exact congrArg H.map (Category.id_comp (obj := B) m)
  · exact PEmpty.elim m
  · rfl

/-- Property. The functor induced by a square restricts to the sides of the square. -/
theorem left_comp_map {C' : Type u₃} [Category.{v₃} C'] {B' : Type u₃} [Category.{v₃} B']
    {q' : C' ⥤ B'} (f : C ⥤ C') (g : B ⥤ B') (α : f ⋙ q' ⟶ q ⋙ g) :
    (cocone q).left ⋙ map f g α = f ⋙ (cocone q').left ∧
      (cocone q).right ⋙ map f g α = g ⋙ (cocone q').right :=
  ⟨rfl, rfl⟩

/-- Property. The functor induced by a square sends the arrow `c ⟶ q c` to the arrow
`f c ⟶ q' (f c)` followed by the natural transformation `q' (f c) ⟶ g (q c)` of the square. -/
theorem map_hom_app {C' : Type u₃} [Category.{v₃} C'] {B' : Type u₃} [Category.{v₃} B']
    {q' : C' ⥤ B'} (f : C ⥤ C') (g : B ⥤ B') (α : f ⋙ q' ⟶ q ⋙ g) (c : C) :
    (map f g α).map ((cocone q).hom.app c) =
      (cocone q').hom.app (f.obj c) ≫ (cocone q').right.map (α.app c) :=
  NatTrans.congr_app (whiskerRight_hom_desc _) c

/-- Property. For a square of functors that commutes, the induced functor sends the arrow `c ⟶ q c`
to the arrow `f c ⟶ q' (f c)`, where `q' (f c)` is the same object as `g (q c)`. -/
theorem map_eqToHom_hom_app {C' : Type u₃} [Category.{v₃} C'] {B' : Type u₃} [Category.{v₃} B']
    {q' : C' ⥤ B'} (f : C ⥤ C') (g : B ⥤ B') (h : f ⋙ q' = q ⋙ g) (c : C) :
    (map f g (eqToHom h)).map ((cocone q).hom.app c) = (cocone q').hom.app (f.obj c) ≫
      eqToHom (congrArg (cocone q').right.obj (Functor.congr_obj h c)) := by
  rw [map_hom_app, eqToHom_app, eqToHom_map]

/-- Property. The square of identities induces the identity. -/
theorem map_id : map (𝟭 C) (𝟭 B) (𝟙 q) = 𝟭 (FunctorCollage q) := by
  refine Eq.trans (congrArg desc (congrArg (Comma.mk (cocone q).left (cocone q).right) ?_))
    (desc_restrict (𝟭 (FunctorCollage q)))
  ext c
  exact (congrArg ((cocone q).hom.app c ≫ ·) ((cocone q).right.map_id (q.obj c))).trans
    (Category.comp_id _)

/-- Property. The functor induced by two squares pasted side by side is the composite of the
functors induced by the squares. -/
theorem map_comp {C' B' C'' B'' : Type u₃} [Category.{v₃} C'] [Category.{v₃} B']
    [Category.{v₃} C''] [Category.{v₃} B''] {q' : C' ⥤ B'} {q'' : C'' ⥤ B''} (f : C ⥤ C')
    (g : B ⥤ B') (α : f ⋙ q' ⟶ q ⋙ g) (f' : C' ⥤ C'') (g' : B' ⥤ B'')
    (α' : f' ⋙ q'' ⟶ q' ⋙ g') :
    map (f ⋙ f') (g ⋙ g') (Functor.whiskerLeft f α' ≫ Functor.whiskerRight α g') =
      map f g α ⋙ map f' g' α' := by
  refine Eq.trans (congrArg desc (congrArg (Comma.mk _ _) ?_))
    (desc_restrict (map f g α ⋙ map f' g' α'))
  ext c
  refine Eq.trans ?_ (congrArg (map f' g' α').map (map_hom_app f g α c)).symm
  refine Eq.trans ?_ ((map f' g' α').map_comp ((cocone q').hom.app (f.obj c))
    ((cocone q').right.map (α.app c))).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (map_hom_app f' g' α' (f.obj c))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg ((cocone q'').hom.app (f'.obj (f.obj c)) ≫ ·) ((cocone q'').right.map_comp _ _)

end General

/-- The oplax cocone on the identity of the category with one arrow given by the doubling of
integers. -/
def doubling : Cocone (𝟭 (Discrete PUnit.{1})) (Type) where
  left := (Functor.const _).obj ℤ
  right := (Functor.const _).obj ℤ
  hom := { app := fun _ => ↾ fun n : ℤ => 2 * n }

/-- Value. The functor given by the doubling of integers sends the arrow from the left object to the
right object to the doubling of integers: it takes `3` to `6`. -/
theorem desc_doubling :
    (desc doubling).map ((cocone (𝟭 (Discrete PUnit.{1}))).hom.app ⟨⟨⟩⟩) (3 : ℤ) = (6 : ℤ) :=
  rfl

end Published3.FunctorCollage
