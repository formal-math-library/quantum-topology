/-
Tests for multitensor categories.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.MultitensorCategory

/-!
# Tests for multitensor categories

* The notion is the class `TensorCat.IsMultitensor` (`iff_isMultitensor`), and the additivity
  of the tensor product follows from the other clauses (`iff_smul_whisker`). For a linear
  abelian monoidal category with a bilinear tensor product it is also the class
  `CategoryTheory.IsMultitensorCategory` of the library of definitions
  (`iff_categoryTheory_isMultitensorCategory`).
* Examples: finite-dimensional vector spaces; the vector spaces over a finite extension of the
  field; the finite-dimensional representations of a group, among them, in characteristic two,
  those of the group of order two, which are not semisimple; pairs of vector spaces, whose unit
  object is not simple; the graded vector spaces `Vec_G^ω`.
* Non-examples, one for each clause: the representations of the monoid `{0, 1}`, which are
  not rigid; the real vector spaces over the rational numbers, which are not locally finite;
  the complex representations of the group of order two with a twisted action of the scalars,
  for which the tensor product is additive but not bilinear.
* Properties: every object has a right and a left dual, and the tensor product is exact in
  each variable.
-/

namespace TensorCat

namespace MultitensorCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Link

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. Being a multitensor category is the class `TensorCat.IsMultitensor`: the
tensor product of morphisms is bilinear exactly when tensoring with an object on either side
is additive and commutes with the scalars. -/
theorem iff_isMultitensor : IsMultitensorCategory k C ↔ IsMultitensor k C := by
  constructor
  · rintro ⟨hlf, hr, hb⟩
    have hl : ∀ (a : k) (X : C) {Y Z : C} (f g : Y ⟶ Z),
        X ◁ (a • f + g) = a • X ◁ f + X ◁ g := fun a X _ _ f g => by
      simpa using (hb a (𝟙 X) (𝟙 X) f g).2
    have hr' : ∀ (a : k) {Y Z : C} (f g : Y ⟶ Z) (X : C),
        (a • f + g) ▷ X = a • f ▷ X + g ▷ X := fun a _ _ f g X => by
      simpa using (hb a f g (𝟙 X) (𝟙 X)).1
    have hl0 : ∀ (X : C) (Y Z : C), X ◁ (0 : Y ⟶ Z) = 0 := fun X Y Z => by
      have := hl 1 X (0 : Y ⟶ Z) 0
      simpa using this
    have hr0 : ∀ (Y Z : C) (X : C), (0 : Y ⟶ Z) ▷ X = 0 := fun Y Z X => by
      have := hr' 1 (0 : Y ⟶ Z) 0 X
      simpa using this
    have hadd : MonoidalPreadditive C :=
      { whiskerLeft_zero := fun {X Y Z} => hl0 X Y Z
        zero_whiskerRight := fun {X Y Z} => hr0 Y Z X
        whiskerLeft_add := fun {X Y Z} f g => by simpa using hl 1 X f g
        add_whiskerRight := fun {X Y Z} f g => by simpa using hr' 1 f g X }
    exact
      { hlf with
        rigid := hr
        monoidalPreadditiveB := hadd
        monoidalLinear :=
          { whiskerLeft_smul := fun X _ _ a f => by simpa [hl0] using hl a X f 0
            smul_whiskerRight := fun a _ _ f X => by simpa [hr0] using hr' a f 0 X } }
  · intro h
    refine ⟨h.toIsLocallyFinite, h.rigid, fun a f f' g g' => ?_⟩
    have := h.monoidalPreadditiveB
    have := h.monoidalLinear
    simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

end Link

section Namesake

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Link. For a linear abelian monoidal category whose tensor product is bilinear, the notion
is the class `CategoryTheory.IsMultitensorCategory` of the library of definitions. The first
asks for Jordan–Hölder series and for a rigid structure; the second for Artinian and
Noetherian objects and for a dual on each side of each object. -/
theorem iff_categoryTheory_isMultitensorCategory :
    IsMultitensorCategory k C ↔ CategoryTheory.IsMultitensorCategory k C := by
  rw [iff_isMultitensor]
  constructor
  · intro h
    have hlf := (BasicSanity.isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject k).1
      h.toIsLocallyFinite
    obtain ⟨hr⟩ := h.rigid
    exact
      { finiteDimensional_hom := hlf.1
        isFiniteLengthObject := fun X => ⟨(hlf.2 X).1, (hlf.2 X).2⟩
        nonempty_hasLeftDual := fun X => ⟨inferInstance⟩
        nonempty_hasRightDual := fun X => ⟨inferInstance⟩ }
  · intro h
    exact
      { (BasicSanity.isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject k).2
          ⟨fun X Y => h.finiteDimensional_hom X Y, fun X =>
            ⟨(h.isFiniteLengthObject X).isArtinianObject,
              (h.isFiniteLengthObject X).isNoetherianObject⟩⟩ with
        rigid := ⟨{ rightDual := fun X => (h.nonempty_hasRightDual X).some
                    leftDual := fun X => (h.nonempty_hasLeftDual X).some }⟩
        monoidalPreadditiveB := inferInstance
        monoidalLinear := inferInstance }

end Namesake

section General

variable {k : Type u} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property. In a rigid monoidal abelian category the tensor product is additive in each
variable, because tensoring with an object has an adjoint, tensoring with its dual. So a
locally finite rigid monoidal linear category is a multitensor category exactly when tensoring
with an object on either side commutes with the scalars. -/
theorem iff_smul_whisker :
    IsMultitensorCategory k C ↔ IsLocallyFinite k C ∧ Nonempty (RigidCategory C) ∧
      (∀ (a : k) (X : C) {Y Z : C} (f : Y ⟶ Z), X ◁ (a • f) = a • (X ◁ f)) ∧
      ∀ (a : k) {Y Z : C} (f : Y ⟶ Z) (X : C), (a • f) ▷ X = a • (f ▷ X) :=
  (iff_isMultitensor k).trans BasicSanity.isMultitensor_iff_smul_whisker

/-- Property. In a multitensor category every object has a right dual and a left dual. -/
theorem exists_rightDual_and_leftDual (h : IsMultitensorCategory k C) (X : C) :
    (∃ Y : C, Nonempty (ExactPairing X Y)) ∧ ∃ Y : C, Nonempty (ExactPairing Y X) :=
  haveI := (iff_isMultitensor k).1 h
  ⟨BasicSanity.exists_rightDual (k := k) X, BasicSanity.exists_leftDual (k := k) X⟩

/-- Property. In a multitensor category the tensor product is exact in each variable:
tensoring with an object on either side preserves finite limits and finite colimits. -/
theorem tensor_biexact (h : IsMultitensorCategory k C) (X : C) :
    (PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)) ∧
      PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X) :=
  haveI := (iff_isMultitensor k).1 h
  BasicSanity.tensor_biexact (k := k) X

end General

section Examples

variable (k : Type u) [Field k]

/-- Example. The category of finite-dimensional vector spaces over a field is a multitensor
category. -/
theorem fgModuleCat : IsMultitensorCategory k (FGModuleCat.{u} k) :=
  (iff_isMultitensor k).2 BasicSanity.isMultitensor_fgModuleCat

/-- Example. For a finite field extension `K / k`, such as the complex numbers over the real
numbers, the finite-dimensional vector spaces over `K` are a multitensor category over `k`;
the endomorphisms of its unit object are `K`. -/
theorem fgModuleCat_of_finite (K : Type u) [Field K] [Algebra k K] [Module.Finite k K] :
    IsMultitensorCategory k (FGModuleCat.{u} K) :=
  (iff_isMultitensor k).2 (BasicSanity.isMultitensor_fgModuleCat_of_finite k K)

/-- Example. The finite-dimensional representations of a group over a field form a
multitensor category. -/
theorem fdRep (G : Type v) [Group G] : IsMultitensorCategory k (FDRep k G) :=
  (iff_isMultitensor k).2 (BasicSanity.isTensor_fdRep k G).toIsMultitensor

/-- Example. Over a field of characteristic two, the finite-dimensional representations of
the group of order two are a multitensor category that is not semisimple: semisimplicity is not
part of the notion. -/
theorem fdRep_cyclicTwo [CharP k 2] :
    IsMultitensorCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  ⟨fdRep k _, BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

/-- Example. Pairs of finite-dimensional vector spaces, with the componentwise tensor
product, are a multitensor category; its unit object `(k, k)` is not simple. -/
theorem pairFGModuleCat :
    IsMultitensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) :=
  ⟨(iff_isMultitensor k).2 (BasicSanity.isMultifusion_pairFGModuleCat k).toIsMultitensor,
    pairFGModuleCat_not_simple_unit⟩

/-- Example. For every group `G` and every 3-cocycle `ω` on `G` with values in `kˣ`, the
category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces with associator twisted by
`ω` is a multitensor category. -/
theorem vecG {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsMultitensorCategory k (VecG k ω) :=
  (iff_isMultitensor k).2 (BasicSanity.isTensor_vecG k ω).toIsMultitensor

/-- Non-example. The finite-dimensional representations of the monoid `{0, 1}` under
multiplication are a locally finite linear abelian monoidal category whose tensor product is
bilinear, but they are not a multitensor category: the line on which `0` acts by zero has no
dual. -/
theorem not_fdRep_monoid :
    IsLocallyFinite k (FDRep k (ZMod 2)) ∧ MonoidalLinear k (FDRep k (ZMod 2)) ∧
      ¬ IsMultitensorCategory k (FDRep k (ZMod 2)) :=
  ⟨{ abelian := ⟨inferInstance, rfl⟩
     finite_hom := fun _ _ => inferInstance
     hasFiniteLength := fdRep_induction_simple_extension k (ZMod 2) .zero .step },
    inferInstance, fun h => fdRep_zmod_two_not_rigid k h.2.1⟩

/-- Non-example. The finite-dimensional real vector spaces are a rigid monoidal abelian
category with a tensor product that is bilinear over the rational numbers, but they are not a
multitensor category over the rational numbers, because they are not locally finite over
them: the endomorphisms of the line are the real numbers. -/
theorem not_rat_real :
    Nonempty (RigidCategory (FGModuleCat.{0} ℝ)) ∧ MonoidalLinear ℚ (FGModuleCat.{0} ℝ) ∧
      ¬ IsMultitensorCategory ℚ (FGModuleCat.{0} ℝ) :=
  ⟨BasicSanity.not_isMultitensor_rat_real.1, BasicSanity.not_isMultitensor_rat_real.2.1,
    fun h => BasicSanity.not_isLocallyFinite_rat_real h.1⟩

/-- Non-example. Bilinearity of the tensor product does not follow from the other clauses:
there is a monoidal linear category over the complex numbers that is locally finite and
rigid, whose tensor product is additive in each variable, but which is not a multitensor
category. Such are the finite-dimensional complex representations of the group of order two,
when a complex number acts on morphisms as itself where the generator acts trivially and as
its complex conjugate where the generator acts by `-1`. -/
theorem exists_rigid_additive_not :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C),
      IsLocallyFinite ℂ C ∧ Nonempty (RigidCategory C) ∧ MonoidalPreadditive C ∧
        ¬ IsMultitensorCategory ℂ C := by
  obtain ⟨C, i1, i2, i3, i4, h1, -, h2, h3, -, h4⟩ := BasicSanity.exists_rigid_not_isMultitensor
  exact ⟨C, i1, i2, i3, i4, h1.toIsLocallyFinite, h2, h3,
    fun h => h4 ((iff_isMultitensor ℂ).1 h)⟩

end Examples

end MultitensorCategorySanity

end TensorCat
