import Canon.CobordismProgram.HalfDualizable.Sanity
import Canon.HigherCat.Adjoints.Sanity
import Canon.Lemmas.CobordismProgram.HalfDualizable.OneObject
import Canon.Lemmas.StandardForms.AnySize.RightAdjoints
import Canon.Lemmas.StandardForms.AnySize.RightAdjointsSmall

/-!
# Tests for right adjoint 1-morphisms in any universe

* For small 2-uple simplicial spaces the right adjoints are those of
  `CobordismProgram.IsRightAdjointArrow`.
* Example and non-example: among two objects `Z` and `1` with truth values as 1-morphisms and
  2-morphisms going upwards, `Z ⟶ 1` has `1 ⟶ Z` as right adjoint, and `1 ⟶ Z` has no right adjoint.
  With the 2-morphisms going downwards `Z ⟶ 1` has none.
* A unit and a counit are not enough: among lines graded by `ℕ` the line of degree `1` is not left
  adjoint to that of degree `0`; among lines graded by a monoid the right adjoint is the inverse.
* Neither triangle identity can be left out: the line and the zero space over the field with two
  elements are not adjoint, although the zero maps satisfy one of the two identities.
* In the nerve of a category with ordered hom-sets the right adjoints are the adjunctions of the order.
* In every universe the identity of an object is right adjoint to itself, maps of 2-uple simplicial
  spaces preserve right adjoints and levelwise weak equivalences reflect them.
* In a symmetric monoidal complete 2-fold Segal space right adjoints may be conjugated by isomorphisms
  of their ends, and the inverse of an isomorphism is right adjoint to it.
-/

namespace StandardForms.AnySize.RightAdjointArrowSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.monotoneSquareHo
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMap)
open CobordismProgram (lineTarget lineHom)

universe w

/-- For small 2-uple simplicial spaces the right adjoints are the small ones. -/
theorem isRightAdjointArrow_iff_small (X : NUpleSimplicialSpace.{0} 2)
    {a b : ((truncation 1 1).obj X).Obj} (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) :
    IsRightAdjointArrow X f g ↔ CobordismProgram.IsRightAdjointArrow X f g :=
  AnySize.isRightAdjointArrow_iff_small X f g

/-- **Example.** With the 2-morphisms going upwards the arrow from `Z` to the unit has the one back as
right adjoint. -/
theorem isRightAdjointArrow_target {a b : (truncTarget true).Obj} (ha : truth a = false)
    (hb : truth b = true) (f : ((truncTarget true).homSpace a b).Obj)
    (g : ((truncTarget true).homSpace b a).Obj) : IsRightAdjointArrow (target true) f g :=
  (isRightAdjointArrow_iff_small _ f g).2
    (CobordismProgram.HalfDualizableSanity.isRightAdjointArrow ha hb f g)

/-- **Non-example.** With the 2-morphisms going downwards no arrow from `Z` to the unit has a right
adjoint. -/
theorem not_isRightAdjointArrow_target {a b : (truncTarget false).Obj} (ha : truth a = false)
    (hb : truth b = true) (f : ((truncTarget false).homSpace a b).Obj)
    (g : ((truncTarget false).homSpace b a).Obj) : ¬ IsRightAdjointArrow (target false) f g :=
  fun h => CobordismProgram.HalfDualizableSanity.not_isRightAdjointArrow ha hb f g
    ((isRightAdjointArrow_iff_small _ f g).1 h)

/-- The side matters: with the 2-morphisms going upwards no arrow from the unit to `Z` has a right
adjoint. -/
theorem not_isRightAdjointArrow_target_unit {a b : (truncTarget true).Obj} (ha : truth a = true)
    (hb : truth b = false) (f : ((truncTarget true).homSpace a b).Obj)
    (g : ((truncTarget true).homSpace b a).Obj) : ¬ IsRightAdjointArrow (target true) f g :=
  fun h => CobordismProgram.HalfDualizableSanity.not_isRightAdjointArrow_up ha hb f g
    ((isRightAdjointArrow_iff_small _ f g).1 h)

/-- Among lines graded by a monoid, between any two of which there are zero maps, a line is right
adjoint to another exactly when their degrees are inverse to each other: a unit and a counit without
the triangle identities are not enough. -/
theorem isRightAdjointArrow_lineHom_iff {A : Type} [Monoid A] (x y : A) :
    IsRightAdjointArrow (lineTarget A) (lineHom x) (lineHom y) ↔ x * y = 1 ∧ y * x = 1 :=
  (isRightAdjointArrow_iff_small _ _ _).trans (CobordismProgram.isRightAdjointArrow_lineHom_iff x y)

/-- The 2-category with one object whose 1-morphisms are the line and the zero space over the field
with two elements, composed by the tensor product, and whose 2-morphisms are the linear maps. -/
noncomputable abbrev zeroLines : NUpleSimplicialSpace.{0} 2 :=
  .ofBisimplicial (0 : Fin 2) 1 zeroLineNerve

/-- Its levels with first index `0` have one point in every degree. -/
theorem zeroLines_subsingleton (k : Fin 2 → SimplexCategory) (h : (k 0).len = 0)
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((zeroLines.obj (op k)).obj d) :=
  ⟨fun _ _ => MonoidChain.eq_of_eq_zero h _ _⟩

/-- The line, for `true`, and the zero space, for `false`, as 1-morphisms. -/
noncomputable def spaceHom (p : Bool) {a b : ((truncation 1 1).obj zeroLines).Obj} :
    (((truncation 1 1).obj zeroLines).homSpace a b).Obj :=
  hoPullback.vertex (MonoidChain.ofList [⟨fun _ _ => p, fun _ _ => rfl, fun _ _ _ _ _ =>
      Bool.and_self p⟩] 1 : MonoidChain (ZeroLineChain 0) 1) (SSet.yonedaEquiv (𝟙 Δ[0]))
    (Prod.ext ((zeroLines_subsingleton _ rfl _).elim _ _)
      ((zeroLines_subsingleton _ rfl _).elim _ _))

/-- The 1-morphism `spaceHom p` is the line exactly when `p` is `true`. -/
theorem isLine_spaceHom (p : Bool) {a b : ((truncation 1 1).obj zeroLines).Obj} :
    zeroLineNerve.isLine
      (CobordismProgram.levelPoint zeroLines (spaceHom p (a := a) (b := b))) 0 1 = p := by
  change ((show MonoidChain (ZeroLineChain 0) 1 from
    (hoPullback.fst _ _).app (op ⦋0⦌) (spaceHom p)).1 0 1).val 0 0 = p
  refine (congrArg (fun c : MonoidChain (ZeroLineChain 0) 1 => (c.1 0 1).val 0 0)
    (hoPullback.fst_app_vertex ..)).trans ?_
  cases p <;> decide

/-- Neither triangle identity can be left out: the zero maps between the line and the zero space are
a unit and a counit for the two, in either order, and satisfy one of the identities, but only equal
spaces are adjoint. -/
theorem isRightAdjointArrow_spaceHom_iff {a b : ((truncation 1 1).obj zeroLines).Obj} (p q : Bool) :
    IsRightAdjointArrow zeroLines (spaceHom p (a := a) (b := b)) (spaceHom q) ↔ p = q := by
  refine (isRightAdjointArrow_iff_small _ _ _).trans
    ((CobordismProgram.isRightAdjointArrow_iff_of_subsingleton zeroLines
      (fun _ _ => zeroLines_subsingleton _ rfl _) _ _).trans
        ((isAdjointPair_zeroLineNerve_iff _ _).trans ?_))
  exact (congrArg₂ Eq (isLine_spaceHom p) (isLine_spaceHom q)).to_iff

/-- In the nerve of a category with ordered hom-sets the right adjoint classes are the adjunctions of
the order.  So the ends are fixed: an automorphism that is not the identity is not right adjoint to the
identity when the order is discrete, although a path of objects joins the two. -/
theorem isRightAdjointHom_orderedNerve_iff (C : CobordismProgram.HalfDualizableTarget.OrderedCat)
    {a b : C} (l : a ⟶ b) (r : b ⟶ a) :
    IsRightAdjointHom (CobordismProgram.HalfDualizableTarget.orderedNerve.obj C)
        ((CobordismProgram.HalfDualizableTarget.orderedHoFunctor C).map l)
        ((CobordismProgram.HalfDualizableTarget.orderedHoFunctor C).map r) ↔
      𝟙 a ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 b :=
  (isRightAdjointHom_iff_small _ _ _).trans
    (CobordismProgram.HalfDualizableSanity.isRightAdjointHom_orderedNerve_iff C l r)

variable {X Y : NUpleSimplicialSpace.{w} 2} {a b : ((truncation 1 1).obj X).Obj}
  {f : (((truncation 1 1).obj X).homSpace a b).Obj} {g : (((truncation 1 1).obj X).homSpace b a).Obj}

/-- The identity of an object is right adjoint to itself. -/
theorem isRightAdjointArrow_idHom (X : NUpleSimplicialSpace.{w} 2)
    (a : ((truncation 1 1).obj X).Obj) :
    IsRightAdjointArrow X (((truncation 1 1).obj X).idHom a) (((truncation 1 1).obj X).idHom a) :=
  AnySize.isRightAdjointArrow_idHom X a

/-- A map of 2-uple simplicial spaces preserves right adjoints. -/
theorem isRightAdjointArrow_map (φ : X ⟶ Y) (h : IsRightAdjointArrow X f g) :
    IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
      (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g) :=
  h.map φ

/-- A levelwise weak equivalence of 2-uple simplicial spaces with Kan complexes as levels reflects
right adjoints. -/
theorem isRightAdjointArrow_of_map (φ : X ⟶ Y) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hφ : ∀ M, IsWeakEquivalence (φ.app M))
    (h : IsRightAdjointArrow Y (objMap (homSpaceMap ((truncation 1 1).map φ) a b) f)
      (objMap (homSpaceMap ((truncation 1 1).map φ) b a) g)) : IsRightAdjointArrow X f g :=
  .of_map φ kX kY hφ h

/-- In a symmetric monoidal complete 2-fold Segal space right adjoints may be conjugated by
isomorphisms of their ends. -/
theorem isRightAdjointHom_conj_iso {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (hC : IsSymmetricMonoidalComplete C)
    {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
    {f : a ⟶ b} {g : b ⟶ a} (h : IsRightAdjointHom (C.obj (1 : ℕ)) f g) :
    IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) :=
  isRightAdjointHom_conj_iso_of_complete hC i j h

/-- The inverse of an isomorphism is right adjoint to it. -/
theorem isRightAdjointHom_iso {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    (hC : IsSymmetricMonoidalComplete C) {a b : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}
    (i : a ≅ b) : IsRightAdjointHom (C.obj (1 : ℕ)) i.hom i.inv :=
  AnySize.isRightAdjointHom_iso hC i

end StandardForms.AnySize.RightAdjointArrowSanity
