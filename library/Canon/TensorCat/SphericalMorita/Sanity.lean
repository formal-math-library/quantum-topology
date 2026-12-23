/-
Tests for Morita equivalence of spherical fusion categories.
-/
import Canon.TensorCat.SphericalMorita
import Canon.TensorCat.ToricCode.Sanity
import Canon.Lemmas.DrinfeldCenter.BraidedEquivalentFPdim
import Canon.Lemmas.DrinfeldCenter.InheritedEquivalent
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.MoritaPairFour
import Canon.Lemmas.TensorCat.VecG.NonUnitary
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Simples
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests for Morita equivalence of spherical fusion categories

* The linear structures: when the tensor products are bilinear, as they are in fusion
  categories, the relation is braided equivalence of the two centres with the additive and
  linear structures that the library gives them, the only inherited ones.
* The relation is reflexive on spherical fusion categories, symmetric and transitive, and it
  holds between a category and itself exactly when the category is a spherical fusion
  category.
* Forms of the definition: between spherical fusion categories, an equivalence of the two
  centres whose functor is braided monoidal and linear; and the same relation for the centres
  with the reverse braidings.
* Tensor equivalent spherical fusion categories are Morita equivalent: a tensor equivalence
  induces a braided equivalence of the centres. So the relation passes along tensor
  equivalences of either category.
* Invariants, over an algebraically closed field of characteristic zero: Morita equivalent
  categories have the same Frobenius–Perron dimension; and, over any field, their centres have
  the same number of classes of simple objects.
* Examples: the vector spaces graded by a finite group, with any 3-cocycle, are Morita
  equivalent to themselves, also when the second copy carries the spherical structure twisted
  by a character with values in `{1, -1}`, for which dimensions change sign: the relation does
  not see the spherical structures, only that they exist.
* A pair that is Morita equivalent and not tensor equivalent: the complex vector spaces graded
  by `ℤ/4`, and those graded by `ℤ/2 × ℤ/2` with the cocycle `(-1) ^ (u₁ u'₂ u''₂)`.
* An example with two categories: the vector spaces graded by a finite group with the trivial
  associator and with the associator of the coboundary of a 2-cochain, such as the cocycle of
  `ℤ/3` with value `2` at the triple of generators.
* A value: the spherical fusion categories Morita equivalent to the complex vector spaces
  graded by the group with two elements are those whose centre is the toric code.
* What fails: graded vector spaces for groups of different orders, such as `ℤ/2` and `ℤ/3`;
  the vector spaces graded by an infinite group, which are spherical and not fusion, are
  Morita equivalent to nothing; and the vector spaces graded by a finite group with a pivotal
  structure twisted by a character with a value outside `{1, -1}`, which is fusion and not
  spherical, to nothing either, although its centre is that of the untwisted category.
-/

namespace TensorCat

namespace SphericalMoritaSanity

open CategoryTheory MonoidalCategory groupCohomology SphericalFusion

universe w v₁ v₂ v₃ u₁ u₂ u₃ u v

/-! ### The linear structures of the centres -/

section Linear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D]

/-- **The linear structures of the centres.** When the tensor products of `C` and `D` are
bilinear, the two categories are Morita equivalent exactly when both are spherical fusion
categories and their Drinfeld centres, with the additive and linear structures that the library
gives the centre of such a category, are braided equivalent: those structures are inherited, and
no others are. -/
theorem isMoritaEquivalent_iff_isBraidedEquivalent [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalPreadditive D] [MonoidalLinear k D] :
    IsMoritaEquivalent k C D ↔
      IsSphericalFusion k C ∧ IsSphericalFusion k D ∧
        IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) :=
  and_congr_right fun _ => and_congr_right fun _ =>
    DrinfeldCenter.exists_isInherited_isBraidedEquivalent_iff k C D

/-- **The form of the source.** Two spherical fusion categories are Morita equivalent exactly
when there is an equivalence of categories between their Drinfeld centres whose functor is
braided monoidal and `k`-linear. -/
theorem isMoritaEquivalent_iff_exists_equivalence [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsSphericalFusion k C]
    [IsSphericalFusion k D] :
    IsMoritaEquivalent k C D ↔
      ∃ (e : DrinfeldCenter C ≌ DrinfeldCenter D) (_ : e.functor.Braided),
        e.functor.Additive ∧ e.functor.Linear k :=
  ⟨fun h => (isBraidedEquivalent_iff k _ _).1 (isMoritaEquivalent_iff_isBraidedEquivalent.1 h).2.2,
    fun h => isMoritaEquivalent_iff_isBraidedEquivalent.2
      ⟨inferInstance, inferInstance, (isBraidedEquivalent_iff k _ _).2 h⟩⟩

end Linear

/-! ### The relation -/

section Relation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [RightRigidCategory E] [PivotalCategoryB E]

/-- A category is Morita equivalent to itself exactly when it is a spherical fusion category:
the relation is reflexive on spherical fusion categories and relates nothing else. -/
theorem isMoritaEquivalent_self_iff : IsMoritaEquivalent k C C ↔ IsSphericalFusion k C := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact isMoritaEquivalent_iff_isBraidedEquivalent.2 ⟨h, h, IsBraidedEquivalent.refl k _⟩

/-- Morita equivalence is symmetric. -/
theorem isMoritaEquivalent_symm (h : IsMoritaEquivalent k C D) : IsMoritaEquivalent k D C := by
  obtain ⟨hC, hD, P, L, P', L', hI, hI', hB⟩ := h
  exact ⟨hD, hC, P', L', P, L, hI', hI, hB.symm⟩

/-- Morita equivalence is transitive. -/
theorem isMoritaEquivalent_trans (h₁ : IsMoritaEquivalent k C D)
    (h₂ : IsMoritaEquivalent k D E) : IsMoritaEquivalent k C E := by
  have := h₁.1.toIsFusion
  have := h₁.2.1.toIsFusion
  have := h₂.2.1.toIsFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  exact isMoritaEquivalent_iff_isBraidedEquivalent.2 ⟨h₁.1, h₂.2.1,
    (isMoritaEquivalent_iff_isBraidedEquivalent.1 h₁).2.2.trans
      (isMoritaEquivalent_iff_isBraidedEquivalent.1 h₂).2.2⟩

end Relation

/-! ### Reversing the braidings -/

section Reverse

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]

omit [Preadditive A] [Preadditive B] in
open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A monoidal functor that is braided for two braidings is braided for the reverse
braidings. -/
theorem braided_reverse (β : BraidedCategory A) (β' : BraidedCategory B) (F : A ⥤ B)
    (h : @Functor.Braided A _ _ β B _ _ β' F) :
    Nonempty (@Functor.Braided A _ _ (@reverseBraiding A _ _ β) B _ _
      (@reverseBraiding B _ _ β') F) := by
  let _ := β
  let _ := β'
  let _ := h
  refine ⟨@Functor.Braided.mk A _ _ (reverseBraiding A) B _ _ (reverseBraiding B) F
    h.toMonoidal fun X Y => ?_⟩
  change μ F X Y ≫ F.map (β_ Y X).inv = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X
  have h1 := Functor.Braided.braided (F := F) Y X
  calc μ F X Y ≫ F.map (β_ Y X).inv
      = (β_ (F.obj Y) (F.obj X)).inv ≫
          ((β_ (F.obj Y) (F.obj X)).hom ≫ μ F X Y) ≫ F.map (β_ Y X).inv := by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (β_ (F.obj Y) (F.obj X)).inv ≫
          (μ F Y X ≫ F.map (β_ Y X).hom) ≫ F.map (β_ Y X).inv := by rw [h1]
    _ = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X := by
        rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

/-- Braided equivalence of two braided categories implies braided equivalence for the reverse
braidings, by the same functor. -/
theorem isBraidedEquivalent_reverse (β : BraidedCategory A) (β' : BraidedCategory B)
    (h : @IsBraidedEquivalent k _ A _ _ _ _ B _ _ _ _ β β') :
    @IsBraidedEquivalent k _ A _ _ _ _ B _ _ _ _ (@reverseBraiding A _ _ β)
      (@reverseBraiding B _ _ β') := by
  obtain ⟨F, hB, hF, hE⟩ := h
  obtain ⟨hB'⟩ := braided_reverse β β' F hB
  exact ⟨F, hB', ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩, hE⟩

variable
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RightRigidCategory D] [PivotalCategoryB D]

/-- **Reversing both braidings.** Morita equivalence is the same relation when the centres of
both categories carry the reverse braiding `Z ⊗ Z' ≅ Z' ⊗ Z`, the inverse of the braiding of
`Z'` and `Z`. (Inverting all half-braidings identifies the centre used here with the centre
whose half-braidings are isomorphisms `X ⊗ Z ≅ Z ⊗ X`, and the braiding of one with the reverse
braiding of the other; this identification is not formalised here.) -/
theorem isMoritaEquivalent_iff_reverseBraiding :
    IsMoritaEquivalent k C D ↔
      IsSphericalFusion k C ∧ IsSphericalFusion k D ∧
        @IsBraidedEquivalent k _ (DrinfeldCenter C) _ _ _ _ (DrinfeldCenter D) _ _ _ _
          (reverseBraiding (DrinfeldCenter C)) (reverseBraiding (DrinfeldCenter D)) := by
  rw [isMoritaEquivalent_iff_isBraidedEquivalent]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact isBraidedEquivalent_reverse _ _ h
  · exact isBraidedEquivalent_reverse (reverseBraiding (DrinfeldCenter C))
      (reverseBraiding (DrinfeldCenter D)) h

end Reverse

/-! ### Tensor equivalent categories -/

section TensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [RightRigidCategory E] [PivotalCategoryB E]

/-- **Tensor equivalent spherical fusion categories are Morita equivalent.** A tensor
equivalence `C ≌ D` induces an equivalence of the Drinfeld centres that is braided monoidal
and linear; the spherical structures of `C` and `D` need not correspond. -/
theorem isMoritaEquivalent_of_isTensorEquivalent (hC : IsSphericalFusion k C)
    (hD : IsSphericalFusion k D) (h : IsTensorEquivalent k C D) : IsMoritaEquivalent k C D := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  exact ⟨hC, hD, inferInstance, inferInstance, inferInstance, inferInstance,
    DrinfeldCenter.isInherited k C, DrinfeldCenter.isInherited k D,
    DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent (DrinfeldCenter.isInherited k C)
      (DrinfeldCenter.isInherited k D) h⟩

/-- Morita equivalence passes along a tensor equivalence of the second category. -/
theorem isMoritaEquivalent_of_isTensorEquivalent_right (h : IsMoritaEquivalent k C D)
    (hE : IsSphericalFusion k E) (hDE : IsTensorEquivalent k D E) : IsMoritaEquivalent k C E :=
  isMoritaEquivalent_trans h (isMoritaEquivalent_of_isTensorEquivalent h.2.1 hE hDE)

/-- Morita equivalence passes along a tensor equivalence of the first category. -/
theorem isMoritaEquivalent_of_isTensorEquivalent_left (h : IsMoritaEquivalent k C D)
    (hE : IsSphericalFusion k E) (hEC : IsTensorEquivalent k E C) : IsMoritaEquivalent k E D :=
  isMoritaEquivalent_trans (isMoritaEquivalent_of_isTensorEquivalent hE h.1 hEC) h

end TensorEquivalent

/-! ### Invariants -/

section Invariants

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D]

/-- **Morita equivalent categories have the same dimension.** Over an algebraically closed
field of characteristic zero, Morita equivalent spherical fusion categories have the same
Frobenius–Perron dimension: the dimension of the centre is the square of the dimension. -/
theorem FPdimCat_eq_of_isMoritaEquivalent [IsAlgClosed k] [CharZero k]
    [IsSphericalFusion k C] [IsSphericalFusion k D] (h : IsMoritaEquivalent k C D) :
    FPdimCat k C = FPdimCat k D := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  exact DrinfeldCenter.FPdimCat_eq_of_isBraidedEquivalent k
    (isMoritaEquivalent_iff_isBraidedEquivalent.1 h).2.2

/-- The Drinfeld centres of Morita equivalent categories have the same number of isomorphism
classes of simple objects. -/
theorem card_simpleClass_drinfeldCenter_eq [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalPreadditive D] [MonoidalLinear k D] (h : IsMoritaEquivalent k C D) :
    Nat.card (SimpleClass (DrinfeldCenter C)) = Nat.card (SimpleClass (DrinfeldCenter D)) := by
  obtain ⟨F, -, -, hE⟩ := (isMoritaEquivalent_iff_isBraidedEquivalent.1 h).2.2
  exact Nat.card_congr (SimpleClass.equivOfEquivalence F.asEquivalence)

end Invariants

/-! ### Graded vector spaces -/

section Graded

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- **Example.** The vector spaces graded by a finite group, with the associator of any
3-cocycle and the canonical spherical structure, are Morita equivalent to themselves. -/
theorem isMoritaEquivalent_vecG_self [Finite G] :
    IsMoritaEquivalent k (VecG k ω) (VecG k ω) :=
  isMoritaEquivalent_self_iff.2
    { toIsFusion := VecG.isFusion
      toIsSpherical := VecG.instIsSpherical }

/-- **Example: two categories.** For a finite group `G` and a 2-cochain `f` with values in
the units of `k`, the graded vector spaces with the trivial associator and those with the
associator of the coboundary of `f` are Morita equivalent: rescaling the tensor product of
lines by `f` is a tensor equivalence. -/
theorem isMoritaEquivalent_vecG_coboundaryCocycle [Finite G] (f : G → G → kˣ) :
    IsMoritaEquivalent k (VecG k (1 : mulCocycles₃ G kˣ)) (VecG k (VecG.coboundaryCocycle f)) :=
  isMoritaEquivalent_of_isTensorEquivalent
    { toIsFusion := VecG.isFusion
      toIsSpherical := VecG.instIsSpherical }
    { toIsFusion := VecG.isFusion
      toIsSpherical := VecG.instIsSpherical }
    (VecG.isTensorEquivalent_of_cohomologous (fun a b => (f a b)⁻¹) fun a b c => by
      rw [VecG.coboundaryCocycle_apply]
      change _ = (1 : kˣ) * _ * _
      rw [one_mul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)

/-- **Example: two categories, a closed case.** The complex vector spaces graded by `ℤ/3`
with the trivial associator are Morita equivalent to those with the associator of the
3-cocycle that is the coboundary of the 2-cochain with value `2` at `(1, 2)` and `1`
elsewhere; that cocycle takes the value `2` at the triple of generators. -/
theorem isMoritaEquivalent_vecG_stretchedCocycle :
    IsMoritaEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        (VecG ℂ VecG.stretchedCocycle) ∧
      (VecG.stretchedCocycle.1 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) : ℂ) = 2 :=
  ⟨isMoritaEquivalent_vecG_coboundaryCocycle VecG.stretchedCochain, VecG.stretchedCocycle_gen⟩

/-- **Two spherical structures on one category.** Let `G` be a finite group and `χ` a character
of `G`. The graded vector spaces with the canonical spherical structure are Morita equivalent
to the graded vector spaces with the pivotal structure twisted by `χ` exactly when `χ` has its
values in `{1, -1}`, that is, when the twisted structure is spherical; the dimension of the
simple object of degree `g` is then `χ g` in the second category and `1` in the first. Both
have the same Drinfeld centre, which does not involve the pivotal structure. -/
theorem isMoritaEquivalent_vecG_characterPivotal_iff [Finite G] (χ : G →* kˣ) :
    @IsMoritaEquivalent k _ (VecG k ω) _ _ _ _ _ _ (VecG k ω) _ _ _ _ _
        (VecG.characterPivotal χ) ↔
      ∀ g, χ g * χ g = 1 := by
  constructor
  · rintro ⟨-, hD, -⟩ g
    have h1 := @IsSpherical.leftTrace_eq_rightTrace _ _ _ _ (VecG.characterPivotal χ)
      hD.toIsSpherical _ (𝟙 (VecG.single k ω g))
    rw [VecG.characterPivotal_rightTrace_id_single, VecG.characterPivotal_leftTrace_id_single]
      at h1
    have h0 : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := VecG.id_unit_ne_zero ω
    have h2 := congrArg (endScalar k) h1
    rw [endScalar_smul_id k h0, endScalar_smul_id k h0] at h2
    have h3 : (χ g)⁻¹ = χ g := Units.ext h2
    calc χ g * χ g = (χ g)⁻¹ * χ g := by rw [h3]
      _ = 1 := inv_mul_cancel _
  · intro h
    exact ⟨{ toIsFusion := VecG.isFusion
             toIsSpherical := VecG.instIsSpherical },
      @IsSphericalFusion.mk k _ (VecG k ω) _ _ _ _ _ (VecG.characterPivotal χ) VecG.isFusion
        (VecG.isSpherical_characterPivotal_of_sq_eq_one χ h),
      (DrinfeldCenter.exists_isInherited_isBraidedEquivalent_iff k _ _).2
        (IsBraidedEquivalent.refl k _)⟩

/-- **Example: Morita equivalent, with different dimensions.** The rational vector spaces
graded by the group `ℤˣ = {1, -1}`, with any 3-cocycle, carry the canonical spherical
structure, in which both simple objects have dimension `1`, and the one twisted by the sign
character `ℤˣ → ℚˣ`, in which the simple object of degree `-1` has dimension `-1`. The two
spherical fusion categories are Morita equivalent. -/
theorem isMoritaEquivalent_vecG_sign (ω : mulCocycles₃ ℤˣ ℚˣ) :
    @IsMoritaEquivalent ℚ _ (VecG ℚ ω) _ _ _ _ _ _ (VecG ℚ ω) _ _ _ _ _
      (VecG.characterPivotal (Units.map (Int.castRingHom ℚ : ℤ →* ℚ))) :=
  (isMoritaEquivalent_vecG_characterPivotal_iff ω _).2 fun g => by
    rw [← map_mul, Int.units_mul_self, map_one]

/-- **Not fusion.** The vector spaces graded by an infinite group are spherical and have
infinitely many classes of simple objects: they are Morita equivalent to no category. -/
theorem not_isMoritaEquivalent_vecG_of_infinite [Infinite G]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [RightRigidCategory D] [PivotalCategoryB D] :
    ¬ IsMoritaEquivalent k (VecG k ω) D := fun h =>
  have := h.1.toIsFusion
  have : Finite (SimpleClass (VecG k ω)) := SimpleClass.finite_of_isFiniteAbelian k _
  have : Finite G := Finite.of_equiv _ (VecG.simpleClassEquiv k ω).symm
  not_finite G

/-- **Not fusion, a closed case.** The rational vector spaces graded by the infinite cyclic
group are not Morita equivalent to themselves. -/
theorem not_isMoritaEquivalent_vecG_int :
    ¬ IsMoritaEquivalent ℚ (VecG ℚ (1 : mulCocycles₃ (Multiplicative ℤ) ℚˣ))
      (VecG ℚ (1 : mulCocycles₃ (Multiplicative ℤ) ℚˣ)) :=
  not_isMoritaEquivalent_vecG_of_infinite _

/-- **Not spherical.** On the complex vector spaces graded by the group `μ₄` of fourth roots of
unity, the pivotal structure twisted by the inclusion of `μ₄` into `ℂˣ` is not spherical: the
simple object of degree `i` has the two dimensions `i` and `-i`. The graded vector spaces with
the canonical spherical structure are not Morita equivalent to this pivotal fusion category,
whose Drinfeld centre is the same. -/
theorem not_isMoritaEquivalent_vecG_rootsOfUnity :
    ¬ @IsMoritaEquivalent ℂ _ (VecG ℂ (1 : mulCocycles₃ (rootsOfUnity 4 ℂ) ℂˣ)) _ _ _ _ _ _
      (VecG ℂ (1 : mulCocycles₃ (rootsOfUnity 4 ℂ) ℂˣ)) _ _ _ _ _
      (VecG.characterPivotal (rootsOfUnity 4 ℂ).subtype) := by
  intro h
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ∈ rootsOfUnity 4 ℂ := by
    rw [mem_rootsOfUnity]
    exact Units.ext Complex.I_pow_four
  have h1 := congrArg Units.val
    ((isMoritaEquivalent_vecG_characterPivotal_iff _ _).1 h ⟨_, hI⟩)
  rw [Subgroup.subtype_apply, Units.val_mul, Units.val_mk0, Complex.I_mul_I, Units.val_one] at h1
  norm_num at h1

/-- **Groups of different orders.** Over an algebraically closed field of characteristic zero,
if the vector spaces graded by two finite groups, with any 3-cocycles, are Morita equivalent,
the groups have the same order. -/
theorem card_eq_of_isMoritaEquivalent_vecG [IsAlgClosed k] [CharZero k] [Finite G]
    {G' : Type v₁} [Group G'] [Finite G'] (ω' : mulCocycles₃ G' kˣ)
    (h : IsMoritaEquivalent k (VecG k ω) (VecG k ω')) : Nat.card G = Nat.card G' := by
  have : IsSphericalFusion k (VecG k ω) := h.1
  have : IsSphericalFusion k (VecG k ω') := h.2.1
  have h1 := FPdimCat_eq_of_isMoritaEquivalent h
  rw [VecG.FPdimCat_eq, VecG.FPdimCat_eq] at h1
  exact_mod_cast h1

/-- **Non-example.** The complex vector spaces graded by the group with two elements are not
Morita equivalent to those graded by the group with three elements. -/
theorem not_isMoritaEquivalent_vecG_zmod_two_three :
    ¬ IsMoritaEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)) := fun h => by
  have h1 := card_eq_of_isMoritaEquivalent_vecG _ _ h
  simp [Nat.card_eq_fintype_card] at h1

/-- **Morita equivalent and not tensor equivalent.** The complex vector spaces graded by `ℤ/4`
are Morita equivalent to those graded by `ℤ/2 × ℤ/2` with the associator of the cocycle
`(-1) ^ (u₁ u'₂ u''₂)`: both centres are the pointed braided category of `ℤ/4 × ℤ/4` with the
quadratic form `i ^ (a b)`. The two categories are not tensor equivalent, as their groups of
invertible objects differ. -/
theorem isMoritaEquivalent_vecG_zmod_four_not_isTensorEquivalent :
    IsMoritaEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
        (VecG ℂ VecG.MoritaPairFour.cocycle) ∧
      ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
        (VecG ℂ VecG.MoritaPairFour.cocycle) :=
  ⟨isMoritaEquivalent_iff_isBraidedEquivalent.2
      ⟨{ toIsFusion := VecG.isFusion
         toIsSpherical := VecG.instIsSpherical },
        { toIsFusion := VecG.isFusion
          toIsSpherical := VecG.instIsSpherical },
        VecG.MoritaPairFour.isBraidedEquivalent_drinfeldCenter⟩,
    VecG.MoritaPairFour.not_isTensorEquivalent⟩

end Graded

/-! ### The toric code -/

section Toric

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **A value.** The categories Morita equivalent to the complex vector spaces graded by the
group with two elements are the spherical fusion categories whose Drinfeld centre is braided
equivalent to the toric code. -/
theorem isMoritaEquivalent_vecG_zmod_two_iff :
    IsMoritaEquivalent ℂ C (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) ↔
      IsSphericalFusion ℂ C ∧ IsBraidedEquivalent ℂ (DrinfeldCenter C) ToricCode.1 := by
  rw [isMoritaEquivalent_iff_isBraidedEquivalent]
  exact ⟨fun h => ⟨h.1, h.2.2.trans
      ToricCodeSanity.toricCode_isBraidedEquivalent_drinfeldCenter.symm⟩,
    fun h => ⟨h.1, { toIsFusion := VecG.isFusion
                     toIsSpherical := VecG.instIsSpherical },
      h.2.trans ToricCodeSanity.toricCode_isBraidedEquivalent_drinfeldCenter⟩⟩

end Toric

end SphericalMoritaSanity

end TensorCat
