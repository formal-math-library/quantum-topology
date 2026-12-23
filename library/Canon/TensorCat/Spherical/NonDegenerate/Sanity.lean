import Canon.TensorCat.Spherical.NonDegenerate
import Canon.TensorCat.AdditiveSpherical.Sanity
import Canon.Lemmas.TensorCat.CharacterLines

/-!
# Tests for non-degenerate spherical categories

* Forms of the definition: the conjunction of `CategoryTheory.IsAdditiveSpherical` and
  `CategoryTheory.IsNonDegenerate`, which writes the pairing with the composite in the other
  order; the bilinear pairing `Θ(f, g) = tr (f ≫ g)` with values in the ground field is
  non-degenerate in the sense of Mathlib; one of the two halves of the condition is enough; and
  zero is the only negligible morphism.
* Properties: the spaces of morphisms from `X` to `Y` and from `Y` to `X` have the same
  dimension, an object with scalar endomorphisms has non-zero dimension, an object all of
  whose endomorphisms have trace zero is a zero object, and the quotient of an additive
  spherical category by its negligible morphisms is a non-degenerate spherical category.
* Examples: the `ℤ`-graded `ℚ`-lines with the sign pivotal structure, where
  `Θ(f, g) = (-1) ^ n f g` on the line of degree `n`; finite-dimensional vector spaces; the
  pointed category of an abelian group with the pivotal structure of a character, exactly when
  the character has the values `±1`; the discrete linear category of a group; and the
  finite-dimensional representations of a finite-dimensional involutory Hopf algebra whose
  dimension is not zero in the ground field.
* What fails: the linear category of the order of the integers is additive spherical with a
  degenerate pairing; the graded lines with the pivotal structure `2 ^ n` have a non-degenerate
  pairing and are not spherical; the discrete category with endomorphism rings `k × k` is
  spherical with a non-degenerate pairing and its unit object has too many endomorphisms.
-/

namespace CategoryTheory

namespace NonDegenerateSphericalSanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

/-! ### Forms of the definition -/

section Forms

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A non-degenerate spherical category is an additive spherical category that is
non-degenerate in the sense of `CategoryTheory.IsNonDegenerate`, the notion on which Barrett
and Westbury's theorem rests, where the pairing is written with the composite in the other
order; the two agree because the left trace is cyclic. -/
theorem isNonDegenerateSpherical_iff :
    IsNonDegenerateSpherical k C ↔ IsAdditiveSpherical k C ∧ IsNonDegenerate C :=
  and_congr_right fun _ => forall₂_congr fun X Y => and_congr
    (forall_congr' fun f => imp_congr_left (forall_congr' fun g => by rw [leftTrace_comp_comm]))
    (forall_congr' fun g => imp_congr_left (forall_congr' fun f => by rw [leftTrace_comp_comm]))

/-- The pairing may be written as `tr_L (g ∘ f)`, the left trace of an endomorphism of `X`, in
place of `tr_L (f ∘ g)`, the left trace of an endomorphism of `Y`: the source gives both. -/
theorem isNonDegenerateSpherical_iff_comp_swap :
    IsNonDegenerateSpherical k C ↔ IsAdditiveSpherical k C ∧ ∀ X Y : C,
      (∀ f : X ⟶ Y, (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) → f = 0) ∧
        (∀ g : Y ⟶ X, (∀ f : X ⟶ Y, leftTrace (f ≫ g) = 0) → g = 0) :=
  isNonDegenerateSpherical_iff k C

/-- The form of the source: an additive spherical category is a non-degenerate spherical
category exactly when, for all objects `X` and `Y`, the bilinear form `Θ(f, g) = tr (f ≫ g)`
on the morphisms `X ⟶ Y` and `Y ⟶ X`, with values in the ground field, is non-degenerate in
the sense of Mathlib. -/
theorem isNonDegenerateSpherical_iff_nondegenerate [IsAdditiveSpherical k C] :
    IsNonDegenerateSpherical k C ↔ ∀ X Y : C, ∃ Θ : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k,
      (∀ f g, Θ f g = scalarTrace k (f ≫ g)) ∧ Θ.Nondegenerate :=
  (isNonDegenerateSpherical_iff k C).trans
    ⟨fun h => (AdditiveSphericalSanity.isNonDegenerate_iff_nondegenerate k C).1 h.2, fun h =>
      ⟨inferInstance, (AdditiveSphericalSanity.isNonDegenerate_iff_nondegenerate k C).2 h⟩⟩

/-- One half of the condition is enough: an additive spherical category in which a morphism
that pairs to zero with every morphism in the opposite direction is zero is a non-degenerate
spherical category. -/
theorem isNonDegenerateSpherical_iff_left :
    IsNonDegenerateSpherical k C ↔ IsAdditiveSpherical k C ∧
      ∀ (X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, leftTrace (g ≫ f) = 0) → f = 0 :=
  ⟨fun h => ⟨h.1, fun X Y f hf => (h.2 X Y).1 f hf⟩, fun h => ⟨h.1, fun X Y =>
    ⟨h.2 X Y, fun g hg => h.2 Y X g fun f => by rw [leftTrace_comp_comm]; exact hg f⟩⟩⟩

/-- An additive spherical category is a non-degenerate spherical category exactly when zero is
its only negligible morphism. -/
theorem isNonDegenerateSpherical_iff_negligible [hC : IsAdditiveSpherical k C] :
    IsNonDegenerateSpherical k C ↔
      ∀ (X Y : C) (f : X ⟶ Y), f ∈ (TensorIdeal.negligible k C).hom X Y → f = 0 :=
  have := hC.toIsSpherical
  (isNonDegenerateSpherical_iff k C).trans
    ⟨fun h => (AdditiveSphericalSanity.isNonDegenerate_iff_negligible k C).1 h.2,
      fun h => ⟨hC, (AdditiveSphericalSanity.isNonDegenerate_iff_negligible k C).2 h⟩⟩

end Forms

/-! ### Properties -/

section Properties

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a non-degenerate spherical category the spaces of morphisms from `X` to `Y` and from
`Y` to `X` have the same dimension. -/
theorem finrank_hom_eq_finrank_hom (h : IsNonDegenerateSpherical k C) (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) :=
  have := h.1
  AdditiveSphericalSanity.finrank_hom_eq_finrank_hom k ((isNonDegenerateSpherical_iff k C).1 h).2
    X Y

/-- In a non-degenerate spherical category an object whose endomorphisms are the scalars has a
non-zero dimension. -/
theorem scalarDim_ne_zero (h : IsNonDegenerateSpherical k C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) : scalarDim k X ≠ 0 :=
  have := h.1
  AdditiveSphericalSanity.scalarDim_ne_zero k ((isNonDegenerateSpherical_iff k C).1 h).2 hX

/-- In a non-degenerate spherical category an object all of whose endomorphisms have trace
zero is a zero object. -/
theorem isZero_of_forall_leftTrace_eq_zero (h : IsNonDegenerateSpherical k C) {X : C}
    (hX : ∀ g : X ⟶ X, leftTrace g = 0) : Limits.IsZero X :=
  AdditiveSphericalSanity.isZero_of_forall_leftTrace_eq_zero
    ((isNonDegenerateSpherical_iff k C).1 h).2 hX

variable (C) in
/-- The quotient of an additive spherical category by its negligible morphisms is a
non-degenerate spherical category (Barrett and Westbury, Theorem 2.9). -/
theorem isNonDegenerateSpherical_negligible_quotient [IsAdditiveSpherical k C] :
    IsNonDegenerateSpherical k (TensorIdeal.negligible k C).Quotient :=
  (isNonDegenerateSpherical_iff k _).2
    (AdditiveSphericalSanity.isNonDegenerate_negligible_quotient k C)

end Properties

/-! ### Examples -/

section Examples

/-- The `ℤ`-graded `ℚ`-lines with the sign pivotal structure form a non-degenerate spherical
category. -/
theorem isNonDegenerateSpherical_signLines : IsNonDegenerateSpherical ℚ SignLines :=
  (isNonDegenerateSpherical_iff ℚ _).2 ⟨SignLines.isAdditiveSpherical, SignLines.isNonDegenerate⟩

/-- In the graded lines with the sign pivotal structure the pivotal isomorphism of the line of
degree `n` is the scalar `(-1) ^ n`. -/
theorem scalar_pivotalIso_signLines (x : SignLines) :
    SignLines.scalar (pivotalIso x).hom = (-1) ^ SignLines.deg x :=
  SignLines.scalar_pivotalIso_hom x

/-- The trace pairing of the graded lines with the sign pivotal structure: for morphisms `f`
and `g` in opposite directions between lines of degree `n`, `Θ(f, g) = (-1) ^ n f g`. -/
theorem scalarTrace_comp_signLines {x y : SignLines} (f : x ⟶ y) (g : y ⟶ x) :
    scalarTrace ℚ (g ≫ f) = (-1) ^ SignLines.deg y * (SignLines.scalar f * SignLines.scalar g) := by
  rw [SignLines.scalarTrace_eq, SignLines.scalar_comp, mul_comm (SignLines.scalar g)]

/-- The example with its value: the `ℤ`-graded `ℚ`-lines with the sign pivotal structure form a
non-degenerate spherical category, and its trace pairing of morphisms `f` and `g` in opposite
directions between lines of degree `n` is `Θ(f, g) = (-1) ^ n f g`. -/
theorem isNonDegenerateSpherical_signLines_and_scalarTrace :
    IsNonDegenerateSpherical ℚ SignLines ∧
      ∀ (x y : SignLines) (f : x ⟶ y) (g : y ⟶ x),
        scalarTrace ℚ (g ≫ f) =
          (-1) ^ SignLines.deg y * (SignLines.scalar f * SignLines.scalar g) :=
  ⟨isNonDegenerateSpherical_signLines, fun _ _ f g => scalarTrace_comp_signLines f g⟩

/-- The identity of the line of degree `1` pairs with itself to `-1`: the pairing is not the
product of scalars. -/
theorem scalarTrace_id_signLines_one :
    scalarTrace ℚ (𝟙 (SignLines.obj 1) ≫ 𝟙 (SignLines.obj 1)) = -1 := by
  rw [scalarTrace_comp_signLines, SignLines.scalar_id]
  change (-1 : ℚ) ^ (1 : ℤ) * (1 * 1) = -1
  norm_num

/-- Finite-dimensional vector spaces over a field form a non-degenerate spherical category. -/
theorem isNonDegenerateSpherical_fgModuleCat (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] : IsNonDegenerateSpherical K (FGModuleCat.{u} K) :=
  (isNonDegenerateSpherical_iff K _).2 ⟨fgModuleCat_isAdditiveSpherical, fgModuleCat_isNonDegenerate⟩

/-- The pointed category of an abelian group over a field, with the pivotal structure of a
character `κ`, is a non-degenerate spherical category exactly when `κ` takes the values
`±1`. -/
theorem isNonDegenerateSpherical_pointed_iff {G : Type u} {k : Type v} [AddCommGroup G] [Field k]
    (c : Bicharacter G k) (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) :
    @IsNonDegenerateSpherical k _ (Pointed c) _ _ _ (Pointed.pivotalOfCharacter κ hκ) _ _ _ _ ↔
      ∀ g, κ g * κ g = 1 :=
  ⟨fun h => (AdditiveSphericalSanity.isAdditiveSpherical_pointed_iff c κ hκ).1 h.1,
    fun h => (@isNonDegenerateSpherical_iff k _ (Pointed c) _ _ _
      (Pointed.pivotalOfCharacter κ hκ) _ _ _ _).2
      ⟨AdditiveSphericalSanity.isAdditiveSpherical_pointed c κ hκ h,
        AdditiveSphericalSanity.isNonDegenerate_pointed c κ hκ⟩⟩

/-- The discrete linear category of a group, with the ground field as endomorphisms of every
object, is a non-degenerate spherical category. -/
theorem isNonDegenerateSpherical_discrete (k : Type u) [Field k] (A : Type v) [AddGroup A] :
    IsNonDegenerateSpherical k (HomSystem.discrete k k A).Cat :=
  (isNonDegenerateSpherical_iff k _).2 ⟨AdditiveSphericalSanity.isAdditiveSpherical_homSystem k _,
    AdditiveSphericalSanity.isNonDegenerate_discrete k A⟩

/-- The finite-dimensional representations of a finite-dimensional involutory Hopf algebra
whose dimension is not zero in the ground field, with the pivotal structure of the unit
element, form a non-degenerate spherical category. -/
theorem isNonDegenerateSpherical_fdRep {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] (hS : Hopf.IsInvolutory k A)
    (hdim : (Module.finrank k A : k) ≠ 0) :
    @IsNonDegenerateSpherical k _ (Hopf.FDRep k A) _ _ _
      (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)) _ _ _ _ :=
  (@isNonDegenerateSpherical_iff k _ (Hopf.FDRep k A) _ _ _
    (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)) _ _ _ _).2
    ⟨AdditiveSphericalSanity.isAdditiveSpherical_fdRep hS,
      AdditiveSphericalSanity.isNonDegenerate_fdRep hS hdim⟩

end Examples

/-! ### What fails -/

section NonExamples

/-- The rational linear category of the order of the integers, with addition as tensor product,
is an additive spherical category whose pairing is non-degenerate on the endomorphisms of every
object, and it is not a non-degenerate spherical category: the non-zero morphism from `0` to
`1` pairs to zero with everything. -/
theorem not_isNonDegenerateSpherical_ofLE :
    IsAdditiveSpherical ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat ∧
      (∀ (X : (HomSystem.ofLE ℚ ℚ ℤ).Cat) (f : X ⟶ X), leftTrace f = 0 → f = 0) ∧
      ¬ IsNonDegenerateSpherical ℚ (HomSystem.ofLE ℚ ℚ ℤ).Cat :=
  ⟨(AdditiveSphericalSanity.not_isNonDegenerate_ofLE ℚ).1,
    fun _ f hf => HomSystem.eq_zero_of_leftTrace_eq_zero f hf,
    fun h => (AdditiveSphericalSanity.not_isNonDegenerate_ofLE ℚ).2
      ((isNonDegenerateSpherical_iff ℚ _).1 h).2⟩

/-- The `ℤ`-graded `ℚ`-lines with the pivotal structure `2 ^ n` are not a non-degenerate
spherical category, although their pairing is non-degenerate, their endomorphism rings are the
field and their morphism spaces are finite-dimensional: the two traces differ. -/
theorem not_isNonDegenerateSpherical_twoPowLines :
    IsNonDegenerate TwoPowLines ∧ ¬ IsNonDegenerateSpherical ℚ TwoPowLines :=
  ⟨TwoPowLines.isNonDegenerate, fun h => TwoPowLines.not_isSpherical h.1.toIsSpherical⟩

/-- The discrete rational category of the integers whose objects have endomorphism ring `ℚ × ℚ`
is spherical with a non-degenerate pairing and not a non-degenerate spherical category over
`ℚ`: the endomorphisms of its unit object are not the scalars. -/
theorem not_isNonDegenerateSpherical_discrete_prod :
    IsSpherical (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat ∧
      IsNonDegenerate (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat ∧
      ¬ IsNonDegenerateSpherical ℚ (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat :=
  ⟨inferInstance,
    fun _ _ => ⟨fun f hf => HomSystem.eq_zero_of_forall_leftTrace_comp_eq_zero f hf,
      fun g hg => HomSystem.eq_zero_of_forall_leftTrace_comp_eq_zero' g hg⟩,
    fun h => (AdditiveSphericalSanity.not_isAdditiveSpherical_discrete_prod ℚ ℤ).2.2 h.1⟩

end NonExamples

end NonDegenerateSphericalSanity

end CategoryTheory
