/-
Tests for the equivalence of braided G-crossed categories.
-/
import Canon.TensorCat.GCrossedEquivalence
import Canon.TensorCat.GCrossed.Sanity
import Canon.Lemmas.TensorCat.PointedSkelGCrossed

/-!
# Tests for the equivalence of braided G-crossed categories

* The notion in the words of its source (`iff_exists_functor`): a linear tensor functor that is
  an equivalence, with monoidal isomorphisms `η_g : F T_g ≅ T'_g F`, subject to the conditions
  on the gradings, the actions and the crossed braidings. It is the relation
  `TensorCat.BraidedGCrossed.IsEquivalent` (`iff_isEquivalent`).
* It is an equivalence relation (`refl`, `symm`, `trans`).
* For braided categories, seen as braided `G`-crossed categories concentrated in degree `1`
  with trivial action, it is braided equivalence (`concentrated_iff`).
* Examples: the action of `ℤ` on the `ℤ`-graded lines by identity functors with tensor
  structures `ε ^ (2 g a b)` is equivalent to the untwisted one; the lines with doubled degrees
  and braidings `(-1) ^ (a b)` and `1` are equivalent as soon as `-1` is a square.
* Non-examples, one for each of the three conditions and for the conditions on `η`: the
  braidings `(-1) ^ (a b)` and `1` on the `ℤ`-graded lines concentrated in degree `1` (crossed
  braiding); the lines with doubled degrees and the lines concentrated in degree `1` (grading);
  the sign-twisted and the untwisted action of the group with two elements (the `η_g` are
  monoidal); the two braidings on the lines with doubled degrees over `ℚ` (the `η_g` are
  compatible with the actions).
-/

namespace TensorCat

namespace GCrossedEquivalenceSanity

open CategoryTheory MonoidalCategory BraidedGCrossed
open Functor.OplaxMonoidal

universe w w' v v' v'' u u' u''

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- The link. The relation is `TensorCat.BraidedGCrossed.IsEquivalent`. -/
theorem iff_isEquivalent (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) :
    S.IsCrossedEquivalent S' ↔ S.IsEquivalent S' :=
  Iff.rfl

/-- The notion in the words of its source: there are a `k`-linear tensor functor `F` that is an
equivalence and sends objects of degree `g` to objects of degree `g`, and monoidal natural
isomorphisms `η_g : F T_g ≅ T'_g F`, such that
`η_{gh,X} ∘ F(γ_{g,h,X}) = γ'_{g,h,F X} ∘ T'_g(η_{h,X}) ∘ η_{g,T_h X}` and
`c'_{F X,F Y} ∘ J⁻¹_{X,Y} = (η_{g,Y} ⊗ id) ∘ J⁻¹_{T_g Y,X} ∘ F(c_{X,Y})` for `X` of degree `g`,
where `J⁻¹` is the inverse `δ` of the tensor structure of `F`. -/
theorem iff_exists_functor (S : BraidedGCrossed k G C) (S' : BraidedGCrossed k G D) :
    S.IsCrossedEquivalent S' ↔
      ∃ (F : C ⥤ D) (_ : F.Monoidal)
        (hF : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X))
        (η : ∀ g : G, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g),
        IsTensorFunctor k F ∧ F.IsEquivalence ∧
        (∀ g : G, NatTrans.IsMonoidal (η g).hom) ∧
        (∀ (g h : G) (X : C),
          (η g).hom.app ((S.action.F h).obj X) ≫ (S'.action.F g).map ((η h).hom.app X) ≫
              (S'.action.γ g h).hom.app (F.obj X) =
            F.map ((S.action.γ g h).hom.app X) ≫ (η (g * h)).hom.app X) ∧
        ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
          F.map (S.braiding g X hX Y).hom ≫ δ F ((S.action.F g).obj Y) X ≫
              (η g).hom.app Y ▷ F.obj X =
            δ F X Y ≫ (S'.braiding g (F.obj X) (hF g X hX) (F.obj Y)).hom :=
  Iff.rfl

/-- Property. Every braided `G`-crossed category is equivalent to itself. -/
theorem refl (S : BraidedGCrossed k G C) : S.IsCrossedEquivalent S :=
  IsEquivalent.refl S

/-- Property. Equivalence of braided `G`-crossed categories is symmetric. -/
theorem symm {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    (h : S.IsCrossedEquivalent S') : S'.IsCrossedEquivalent S :=
  IsEquivalent.symm h

/-- Property. Equivalence of braided `G`-crossed categories is transitive. -/
theorem trans {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    {S'' : BraidedGCrossed k G E} (h : S.IsCrossedEquivalent S')
    (h' : S'.IsCrossedEquivalent S'') : S.IsCrossedEquivalent S'' :=
  IsEquivalent.trans h h'

/-- Property. The underlying linear monoidal categories of equivalent braided `G`-crossed
categories are tensor equivalent. -/
theorem isTensorEquivalent {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    (h : S.IsCrossedEquivalent S') : IsTensorEquivalent k C D := by
  obtain ⟨F, hFm, -, -, hT, hE, -⟩ := h
  exact ⟨F, hFm, hT, hE⟩

end General

/-- Two braided categories are equivalent as braided `G`-crossed categories concentrated in
degree `1`, with trivial action, exactly when they are braided equivalent. -/
theorem concentrated_iff (k : Type w) [Field k] (G : Type w') [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C]
    (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [BraidedCategory D] :
    (concentrated k G C).IsCrossedEquivalent (concentrated k G D) ↔
      IsBraidedEquivalent k C D :=
  isEquivalent_concentrated_iff k G C D

/-- The `ℤ`-graded lines with braiding `ε ^ (a * b)` of
`Canon.Lemmas.TensorCat.PointedSkelGCrossed` are those used in the tests of braided
`G`-crossed categories. -/
theorem crossedBichar_eq (k : Type w) [Field k] (G : Type w') [Group G] (ε : kˣ) :
    PointedSkel.crossedBichar k G ε = bichar k G ε :=
  rfl

/-- The sign-twisted and the untwisted action of `Canon.Lemmas.TensorCat.PointedSkelGCrossed`
are those used in the tests of braided `G`-crossed categories. -/
theorem crossedSignTwist_eq (k : Type w) [Field k] :
    PointedSkel.crossedSignTwist k = signTwisted k ∧
      PointedSkel.crossedUntwisted k ℤˣ ℤˣ = untwisted k ℤˣ ℤˣ :=
  ⟨rfl, rfl⟩

/-- Non-example (crossed braiding). The braidings `(-1) ^ (a * b)` and `1` on the `ℤ`-graded
lines, both concentrated in degree `1` with trivial action, are not equivalent when `2 ≠ 0`,
although the identity functor respects the gradings and the actions. -/
theorem not_bichar_neg_one (k : Type w) [Field k] (G : Type w') [Group G] (h2 : (2 : k) ≠ 0) :
    ¬ (PointedSkel.crossedBichar k G (-1)).IsCrossedEquivalent
      (PointedSkel.crossedBichar k G 1) :=
  not_isEquivalent_bichar_neg_one k G h2

/-- Non-example (grading). The lines with doubled degrees and the lines concentrated in degree
`1`, with the same trivial action and the same braiding of scalar `1`, are not equivalent. -/
theorem not_doubled_bichar (k : Type w) [Field k] :
    ¬ (doubled k 1).IsCrossedEquivalent (bichar k (Multiplicative ℤ) 1) :=
  not_isEquivalent_doubled_bichar k

/-- Non-example (the isomorphisms `η_g` are monoidal). Over the rational numbers the
sign-twisted action of the group with two elements on the lines graded by itself is not
equivalent to the untwisted one, although both act by identity functors on the same braided
category. -/
theorem not_signTwisted_rat :
    ¬ (PointedSkel.crossedSignTwist ℚ).IsCrossedEquivalent
      (PointedSkel.crossedUntwisted ℚ ℤˣ ℤˣ) :=
  not_isEquivalent_signTwisted_rat

/-- Example. The action of `ℤ` on the `ℤ`-graded lines by identity functors with tensor
structures `ε ^ (2 * g * a * b)` is equivalent to the untwisted one. -/
theorem zpowTwisted_untwisted (k : Type w) [Field k] (ε : kˣ) :
    (zpowTwisted k ε).IsCrossedEquivalent
      (untwisted k (Multiplicative ℤ) (Multiplicative ℤ)) :=
  isEquivalent_zpowTwisted k ε

/-- Example. If `-1` is a square in the field, the braidings `(-1) ^ (a * b)` and `1` on the
lines with doubled degrees give equivalent braided crossed categories. -/
theorem doubled_of_mul_self_eq_neg_one (k : Type w) [Field k] (x : k) (hx : x * x = -1) :
    (doubled k (-1)).IsCrossedEquivalent (doubled k 1) :=
  isEquivalent_doubled_of_mul_self_eq_neg_one k x hx

/-- Non-example (the isomorphisms `η_g` are compatible with the actions). Over the rational
numbers, where `-1` is not a square, the braidings `(-1) ^ (a * b)` and `1` on the lines with
doubled degrees are not equivalent. -/
theorem not_doubled_rat : ¬ (doubled ℚ (-1)).IsCrossedEquivalent (doubled ℚ 1) :=
  not_isEquivalent_doubled_rat

end GCrossedEquivalenceSanity

end TensorCat
