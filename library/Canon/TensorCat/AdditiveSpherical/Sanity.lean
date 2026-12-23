import Canon.TensorCat.AdditiveSpherical
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Pivotal.RigidDuals

/-!
# Tests for additive spherical categories and non-degeneracy

The tests are of four kinds, followed by an example from Hopf algebras.

* Consequences of the definitions: the ground field of an additive spherical category is the
  ring of endomorphisms of the unit object (not a finitely generated abelian group when the
  characteristic is zero), both traces take their values in it, the trace is linear, cyclic
  and multiplicative, an endomorphism and its mate have the same trace, and dual objects have
  equal dimensions. Non-degeneracy is the non-degeneracy, in the sense of Mathlib, of the
  bilinear pairing `Θ(f, g) = tr (f ≫ g)`; it forces `dim (X ⟶ Y) = dim (Y ⟶ X)` and makes
  the dimension of every object with scalar endomorphisms non-zero.  It says that zero is the
  only negligible morphism, and the quotient of an additive spherical category by its
  negligible morphisms is a non-degenerate additive spherical category (Barrett and Westbury,
  Theorem 2.9).
* Finite-dimensional vector spaces `FGModuleCat K`: a non-degenerate additive spherical
  category.
* The pointed category `TensorCat.Pointed c` of an abelian group over a field with the pivotal
  structure of a character `κ`: it is additive spherical exactly when `κ` takes the values
  `±1`, and always non-degenerate.
* The categories `H.Cat` of systems of morphism spaces: they are additive spherical when the
  morphism spaces lie in the ground field; the category of the order of the integers is
  degenerate; the discrete category with endomorphism rings `k × k` and the cone category
  with morphism spaces `k[X]` fail one condition each.

* The two encodings of the duals, left and right, give the same additive spherical categories
  and the same non-degenerate ones.

The finite-dimensional representations of an involutory Hopf algebra form an additive spherical
category, whose trace is the trace of linear maps; it is non-degenerate when the algebra is
finite-dimensional of dimension not zero in the ground field.
-/

namespace CategoryTheory

namespace AdditiveSphericalSanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

/-! ### Consequences of the definitions -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

section AdditiveSpherical

variable (C) in
/-- The ground field of an additive spherical category is the ring of endomorphisms of the unit
object, the ring that Barrett and Westbury call `F`. -/
theorem nonempty_algEquiv_end_unit [hC : IsAdditiveSpherical k C] :
    Nonempty (k ≃ₐ[k] End (𝟙_ C)) :=
  ⟨AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hC.algebraMap_bijective⟩

variable (C) in
/-- The endomorphisms of the unit object of an additive spherical category form a field. -/
theorem isField_end_unit [hC : IsAdditiveSpherical k C] : IsField (End (𝟙_ C)) :=
  MulEquiv.isField (Field.toIsField k)
    (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hC.algebraMap_bijective).symm.toMulEquiv

variable (C) in
/-- The endomorphisms of the unit object form a space of dimension one over the ground
field. -/
theorem finrank_end_unit [hC : IsAdditiveSpherical k C] :
    Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 :=
  (bijective_algebraMap_end_iff_finrank (𝟙_ C)).1 hC.algebraMap_bijective

/-- Every morphism space of an additive spherical category has a finite basis over the ground
field. -/
theorem exists_basis_hom [hC : IsAdditiveSpherical k C] (X Y : C) :
    ∃ (n : ℕ), Nonempty (Module.Basis (Fin n) k (X ⟶ Y)) :=
  have := hC.finite_hom X Y
  ⟨_, ⟨Module.finBasis k (X ⟶ Y)⟩⟩

variable (C) in
/-- Over a field of characteristic zero the endomorphisms of the unit object of an additive
spherical category are not a finitely generated abelian group, although they are a space of
dimension one over the field. So the finite generation of the Hom groups that Barrett and
Westbury ask of an additive category cannot be added to their finite dimension over the
field `F`; it is read as that finite dimension. -/
theorem not_addGroupFG_end_unit [CharZero k] [hC : IsAdditiveSpherical k C] :
    ¬ AddGroup.FG (𝟙_ C ⟶ 𝟙_ C) := by
  intro h
  have hfin : Module.Finite ℤ (End (𝟙_ C)) := Module.Finite.iff_addGroup_fg.2 h
  let e : k ≃+ End (𝟙_ C) :=
    (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hC.algebraMap_bijective).toAddEquiv
  have hk : Module.Finite ℤ k := Module.Finite.equiv e.symm.toIntLinearEquiv
  have : Algebra.IsIntegral ℤ k := Algebra.IsIntegral.of_finite ℤ k
  exact Int.not_isField
    (isField_of_isIntegral_of_isField (R := ℤ) (S := k) (algebraMap ℤ k).injective_int
      (Field.toIsField k))

omit [PivotalCategoryB C] in
/-- The duality is linear on every space of morphisms, as Barrett and Westbury ask of an additive
category: this follows from the linearity of the composition and of the tensor product. -/
theorem exists_linearMap_rightAdjointMate (X Y : C) :
    ∃ D : (X ⟶ Y) →ₗ[k] ((Yᘁ : C) ⟶ (Xᘁ : C)), ∀ f, D f = fᘁ :=
  ⟨{ toFun f := fᘁ, map_add' := rightAdjointMate_add, map_smul' := rightAdjointMate_smul k },
    fun _ => rfl⟩

/-- The left trace of an endomorphism is its scalar trace, an element of the ground field. -/
theorem leftTrace_eq_smul [hC : IsAdditiveSpherical k C] {X : C} (f : X ⟶ X) :
    leftTrace f = scalarTrace k f • 𝟙 (𝟙_ C) :=
  (endScalar_smul_id_eq hC.algebraMap_bijective (leftTrace f)).symm

/-- The right trace of an endomorphism is the same element of the ground field. -/
theorem rightTrace_eq_smul [hC : IsAdditiveSpherical k C] {X : C} (f : X ⟶ X) :
    rightTrace f = scalarTrace k f • 𝟙 (𝟙_ C) := by
  rw [← hC.leftTrace_eq_rightTrace]
  exact leftTrace_eq_smul k f

/-- The trace is additive. -/
theorem scalarTrace_add [hC : IsAdditiveSpherical k C] {X : C} (f g : X ⟶ X) :
    scalarTrace k (f + g) = scalarTrace k f + scalarTrace k g :=
  PivotalCategoryB.scalarTrace_add k hC.algebraMap_bijective f g

/-- The trace is homogeneous. -/
theorem scalarTrace_smul [hC : IsAdditiveSpherical k C] {X : C} (a : k) (f : X ⟶ X) :
    scalarTrace k (a • f) = a * scalarTrace k f :=
  PivotalCategoryB.scalarTrace_smul k hC.algebraMap_bijective a f

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing `Θ(f, g) = tr (f ≫ g)` of Barrett and Westbury, Definition 2.7, is symmetric:
it is also `tr (g ≫ f)`. -/
theorem scalarTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    scalarTrace k (f ≫ g) = scalarTrace k (g ≫ f) :=
  PivotalCategoryB.scalarTrace_comp_comm k f g

/-- The pairing `Θ(f, g) = tr (f ≫ g)` of Barrett and Westbury, Definition 2.7, is bilinear. -/
theorem exists_tracePairing [hC : IsAdditiveSpherical k C] (X Y : C) :
    ∃ Θ : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k, ∀ f g, Θ f g = scalarTrace k (f ≫ g) :=
  ⟨LinearMap.mk₂ k (fun f g => scalarTrace k (f ≫ g))
    (fun f f' g => by rw [Preadditive.add_comp, scalarTrace_add k])
    (fun a f g => by rw [Linear.smul_comp, scalarTrace_smul k, smul_eq_mul])
    (fun f g g' => by rw [Preadditive.comp_add, scalarTrace_add k])
    (fun a f g => by rw [Linear.comp_smul, scalarTrace_smul k, smul_eq_mul]), fun _ _ => rfl⟩

/-- The trace of a tensor product of two endomorphisms is the product of their traces. -/
theorem scalarTrace_tensorHom [hC : IsAdditiveSpherical k C] {X Y : C} (f : X ⟶ X)
    (g : Y ⟶ Y) :
    scalarTrace k (f ⊗ₘ g) = scalarTrace k f * scalarTrace k g := by
  have h1 : @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) f =
      scalarTrace k f • 𝟙 (𝟙_ C) := by
    rw [← leftTrace_eq]
    exact leftTrace_eq_smul k f
  have h2 := @Pivotal.RigidDuals.leftPartialTrace_tensorHom C _ _ X (Xᘁ : C) _
    (leftDualPairing X) Y Y f g
  rw [scalarTrace, leftTrace_tensor, h2, h1, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id_assoc, leftTrace_smul, endScalar_smul hC.algebraMap_bijective]
  rfl

variable (C) in
/-- The unit object has dimension `1`. -/
theorem scalarDim_unit [hC : IsAdditiveSpherical k C] : scalarDim k (𝟙_ C) = 1 :=
  PivotalCategoryB.scalarDim_unit k hC.algebraMap_bijective

/-- The dimension of a tensor product is the product of the dimensions. -/
theorem scalarDim_tensor [hC : IsAdditiveSpherical k C] (X Y : C) :
    scalarDim k (X ⊗ Y) = scalarDim k X * scalarDim k Y :=
  PivotalCategoryB.scalarDim_tensor k hC.algebraMap_bijective X Y

/-- An object and its dual have the same dimension. -/
theorem scalarDim_rightDual [hC : IsAdditiveSpherical k C] (X : C) :
    scalarDim k (Xᘁ : C) = scalarDim k X :=
  have := hC.toIsSpherical
  PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hC.algebraMap_bijective X

/-- The trace of the mate of an endomorphism, an endomorphism of the dual object, is the trace
of the endomorphism: the form `tr_L(f) = tr_L(f̂)` that Barrett and Westbury give to the
condition of being spherical. -/
theorem scalarTrace_rightAdjointMate [hC : IsAdditiveSpherical k C] {X : C} (f : X ⟶ X) :
    scalarTrace k (fᘁ) = scalarTrace k f := by
  have h : leftTrace (fᘁ) = rightTrace f :=
    Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C => pivotalIso X)
      (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) f
  rw [scalarTrace, h, ← hC.leftTrace_eq_rightTrace]
  rfl

end AdditiveSpherical

/-! ### Non-degeneracy -/

section NonDegenerate

variable (C) in
/-- The two halves of the condition are equivalent, the left trace being cyclic: a category is
non-degenerate as soon as a morphism that pairs to zero with every morphism in the opposite
direction is zero. -/
theorem isNonDegenerate_iff_left :
    IsNonDegenerate C ↔
      ∀ (X Y : C) (f : X ⟶ Y), (∀ g : Y ⟶ X, leftTrace (f ≫ g) = 0) → f = 0 :=
  ⟨fun h X Y => (h X Y).1, fun h X Y => ⟨h X Y, fun g hg => h Y X g fun f => by
    rw [leftTrace_comp_comm]
    exact hg f⟩⟩

variable (C) in
/-- In an additive spherical category, non-degeneracy is the non-degeneracy in the sense of
Mathlib of the bilinear pairings `Θ(f, g) = tr (f ≫ g)` between `X ⟶ Y` and `Y ⟶ X`, as in
Barrett and Westbury, Definition 2.8. -/
theorem isNonDegenerate_iff_nondegenerate [hC : IsAdditiveSpherical k C] :
    IsNonDegenerate C ↔ ∀ X Y : C, ∃ Θ : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k,
      (∀ f g, Θ f g = scalarTrace k (f ≫ g)) ∧ Θ.Nondegenerate := by
  have key : ∀ {X : C} (f : X ⟶ X), scalarTrace k f = 0 ↔ leftTrace f = 0 := fun f =>
    endScalar_eq_zero_iff hC.algebraMap_bijective (leftTrace f)
  constructor
  · intro h X Y
    obtain ⟨Θ, hΘ⟩ := exists_tracePairing k X Y
    refine ⟨Θ, hΘ, fun f hf => (h X Y).1 f fun g => (key _).1 ?_,
      fun g hg => (h X Y).2 g fun f => (key _).1 ?_⟩
    · rw [← hΘ]
      exact hf g
    · rw [← hΘ]
      exact hg f
  · intro h X Y
    obtain ⟨Θ, hΘ, hl, hr⟩ := h X Y
    exact ⟨fun f hf => hl f fun g => by rw [hΘ, key]; exact hf g,
      fun g hg => hr g fun f => by rw [hΘ, key]; exact hg f⟩

/-- In a non-degenerate additive spherical category the spaces of morphisms from `X` to `Y` and
from `Y` to `X` have the same dimension. -/
theorem finrank_hom_eq_finrank_hom [hC : IsAdditiveSpherical k C] (h : IsNonDegenerate C)
    (X Y : C) : Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  have hfin := hC.finite_hom
  have key : ∀ X Y : C, Module.finrank k (X ⟶ Y) ≤ Module.finrank k (Y ⟶ X) := by
    intro X Y
    obtain ⟨Θ, hΘ, hl, -⟩ := (isNonDegenerate_iff_nondegenerate k C).1 h X Y
    have hinj : Function.Injective Θ := by
      refine (injective_iff_map_eq_zero Θ).2 fun f hf => hl f fun g => ?_
      rw [hf, LinearMap.zero_apply]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
      (Subspace.dual_finrank_eq (K := k) (V := Y ⟶ X)).le
  exact le_antisymm (key X Y) (key Y X)

/-- In a non-degenerate additive spherical category an object whose endomorphisms are the
scalars has a non-zero dimension. -/
theorem scalarDim_ne_zero [hC : IsAdditiveSpherical k C] (h : IsNonDegenerate C) {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) : scalarDim k X ≠ 0 := by
  intro h0
  refine id_ne_zero_of_bijective_algebraMap hX ((h X X).1 (𝟙 X) fun g => ?_)
  obtain ⟨a, rfl⟩ := exists_smul_id_eq hX g
  rw [Category.id_comp, leftTrace_smul, leftTrace_eq_smul k (𝟙 X),
    ← scalarDim_eq_scalarTrace_id, h0, zero_smul, smul_zero]

/-- In a non-degenerate category an object all of whose endomorphisms have trace zero is a zero
object. -/
theorem isZero_of_forall_leftTrace_eq_zero (h : IsNonDegenerate C) {X : C}
    (hX : ∀ g : X ⟶ X, leftTrace g = 0) : Limits.IsZero X :=
  (Limits.IsZero.iff_id_eq_zero X).2 ((h X X).1 (𝟙 X) fun g => by
    rw [Category.id_comp]
    exact hX g)

variable (C) in
/-- A spherical category is non-degenerate exactly when zero is its only negligible morphism,
a morphism being negligible when it pairs to zero with every morphism in the opposite
direction. -/
theorem isNonDegenerate_iff_negligible [IsSpherical C] :
    IsNonDegenerate C ↔
      ∀ (X Y : C) (f : X ⟶ Y), f ∈ (TensorIdeal.negligible k C).hom X Y → f = 0 := by
  refine ⟨fun h X Y f hf => (h X Y).1 f
    ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).1 hf), fun h X Y =>
    ⟨fun f hf => h X Y f ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).2 hf),
      fun g hg => h Y X g ((TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero g).2
        fun f => by rw [leftTrace_comp_comm]; exact hg f)⟩⟩

variable (C) in
/-- The quotient of an additive spherical category by its negligible morphisms is a
non-degenerate additive spherical category (Barrett and Westbury, Theorem 2.9). -/
theorem isNonDegenerate_negligible_quotient [IsAdditiveSpherical k C] :
    IsAdditiveSpherical k (TensorIdeal.negligible k C).Quotient ∧
      IsNonDegenerate (TensorIdeal.negligible k C).Quotient :=
  ⟨IsAdditiveSpherical.negligible_quotient k C,
    IsAdditiveSpherical.negligible_quotient_isNonDegenerate k C⟩

end NonDegenerate

end General

/-! ### Finite-dimensional vector spaces -/

section Vec

/-- Finite-dimensional vector spaces over a field, with their pivotal structure, form a
non-degenerate additive spherical category: the pairing `Θ(f, g)` is the trace of the composite
linear map, and a linear map that pairs to zero with every map of rank one is zero. -/
theorem isNonDegenerate_fgModuleCat (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] :
    IsAdditiveSpherical K (FGModuleCat.{u} K) ∧ IsNonDegenerate (FGModuleCat.{u} K) :=
  ⟨fgModuleCat_isAdditiveSpherical, fgModuleCat_isNonDegenerate⟩

end Vec

/-! ### The pointed category of an abelian group -/

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The pointed category of an abelian group over a field, with the pivotal structure of a
character with values `±1`, is an additive spherical category. -/
theorem isAdditiveSpherical_pointed (h2 : ∀ g, κ g * κ g = 1) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsAdditiveSpherical k (Pointed c) :=
  @IsAdditiveSpherical.mk k _ (Pointed c) _ _ _ (Pointed.pivotalOfCharacter κ hκ) _ _ _ _
    (Pointed.isSpherical_pivotalOfCharacter κ hκ h2) (Pointed.bijective_algebraMap_end _)
    Pointed.finite_hom

/-- The pointed category with the pivotal structure of a character is additive spherical
exactly when the character takes the values `±1`. -/
theorem isAdditiveSpherical_pointed_iff :
    (let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsAdditiveSpherical k (Pointed c)) ↔ ∀ g, κ g * κ g = 1 := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  exact ⟨fun h => Pointed.mul_self_eq_one_of_isSpherical κ hκ h.toIsSpherical,
    isAdditiveSpherical_pointed c κ hκ⟩

/-- The pointed category is non-degenerate for the pivotal structure of every character. -/
theorem isNonDegenerate_pointed :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    IsNonDegenerate (Pointed c) :=
  fun _ _ => ⟨fun f hf => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero κ hκ f hf,
    fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero' κ hκ g hg⟩

end Pointed

section Characters

/-- The pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the sign character is
an additive spherical category, in which the object of degree `1` has dimension `-1`. -/
theorem isAdditiveSpherical_sign :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ (ZMod 2))
      Pointed.signCharacter Pointed.signCharacter_add
    IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ∧
      scalarDim ℚ (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) = -1 := by
  intro _
  refine ⟨isAdditiveSpherical_pointed _ _ _ Pointed.signCharacter_mul_self, ?_⟩
  rw [Pointed.scalarDim_pivotalOfCharacter]
  change ((Pointed.signCharacter 1)⁻¹ : ℚˣ) = (-1 : ℚ)
  rw [Pointed.signCharacter_one]
  norm_num

/-- The pointed category of `ℤ` over `ℚ` with the pivotal structure of the character
`n ↦ 2 ^ n` has scalar endomorphisms and finite-dimensional morphism spaces, but it is not
spherical, hence not an additive spherical category. -/
theorem not_isAdditiveSpherical_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    (∀ x : Pointed (Pointed.trivialBicharacter ℚ ℤ),
        Function.Bijective (algebraMap ℚ (End x))) ∧
      (∀ x y : Pointed (Pointed.trivialBicharacter ℚ ℤ), Module.Finite ℚ (x ⟶ y)) ∧
      ¬ IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ ℤ)) := by
  intro _
  refine ⟨Pointed.bijective_algebraMap_end, Pointed.finite_hom, fun h => ?_⟩
  exact Pointed.twoPowCharacter_one_mul_self
    (Pointed.mul_self_eq_one_of_isSpherical _ _ h.toIsSpherical 1)

end Characters

/-! ### Categories of systems of morphism spaces -/

section HomSystem

variable (k : Type u) [Field k]

/-- The category of a system of morphism spaces inside the ground field, indexed by a group,
is an additive spherical category for its standard pivotal structure. -/
theorem isAdditiveSpherical_homSystem {A : Type v} [AddGroup A] (H : HomSystem k k A) :
    IsAdditiveSpherical k H.Cat where
  algebraMap_bijective := HomSystem.bijective_algebraMap_end H _
  finite_hom := HomSystem.finite_hom H

/-- The discrete category of a group, with the ground field as endomorphisms of every object,
is non-degenerate. -/
theorem isNonDegenerate_discrete (A : Type v) [AddGroup A] :
    IsNonDegenerate (HomSystem.discrete k k A).Cat :=
  fun _ _ => ⟨fun f hf => HomSystem.eq_zero_of_forall_leftTrace_comp_eq_zero f hf,
    fun g hg => HomSystem.eq_zero_of_forall_leftTrace_comp_eq_zero' g hg⟩

/-- The linear category of the order of the integers, with addition as tensor product, is an
additive spherical category that is degenerate: the morphism from `0` to `1` pairs to zero with
everything, there being no non-zero morphism from `1` to `0`. -/
theorem not_isNonDegenerate_ofLE :
    IsAdditiveSpherical k (HomSystem.ofLE k k ℤ).Cat ∧
      ¬ IsNonDegenerate (HomSystem.ofLE k k ℤ).Cat := by
  refine ⟨isAdditiveSpherical_homSystem k _, fun h => ?_⟩
  obtain ⟨f, hf, hf'⟩ := HomSystem.exists_ne_zero_forall_leftTrace_comp_eq_zero_ofLE (k := k)
    (S := k)
  exact hf ((h _ _).1 f hf')

/-- The discrete category whose objects have endomorphism ring `k × k` is spherical with
finite-dimensional morphism spaces, but it is not an additive spherical category over `k`: the
scalars are not all the endomorphisms of the unit object. -/
theorem not_isAdditiveSpherical_discrete_prod (A : Type v) [AddGroup A] :
    IsSpherical (HomSystem.discrete k (k × k) A).Cat ∧
      (∀ X Y : (HomSystem.discrete k (k × k) A).Cat, Module.Finite k (X ⟶ Y)) ∧
      ¬ IsAdditiveSpherical k (HomSystem.discrete k (k × k) A).Cat := by
  refine ⟨inferInstance, HomSystem.finite_hom _, fun h => ?_⟩
  refine HomSystem.not_surjective_algebraMap_end_discrete (𝟙_ _) (fun hs => ?_)
    h.algebraMap_bijective.2
  obtain ⟨a, ha⟩ := hs (1, 0)
  rw [Prod.algebraMap_apply] at ha
  exact one_ne_zero ((Prod.ext_iff.1 ha).1.symm.trans (Prod.ext_iff.1 ha).2)

/-- In the discrete category whose objects have endomorphism ring `k × k` the endomorphisms of
the unit object are not a field, so that no choice of ground field makes it an additive
spherical category; compare the example of Barrett and Westbury in which `F` is not a field. -/
theorem not_isField_end_unit_discrete_prod (A : Type v) [AddGroup A] :
    ¬ IsField (End (𝟙_ (HomSystem.discrete k (k × k) A).Cat)) := by
  intro h
  let e : End (𝟙_ (HomSystem.discrete k (k × k) A).Cat) :=
    HomSystem.homMk (1, 0) (HomSystem.mem_discrete_iff.mpr fun hne => absurd rfl hne)
  have he : e ≠ 0 := fun h0 => one_ne_zero (Prod.ext_iff.1 (congrArg Subtype.val h0)).1
  obtain ⟨b, hb⟩ := h.mul_inv_cancel he
  have h1 : b.1.2 * 0 = (1 : k) := (Prod.ext_iff.1 (congrArg Subtype.val hb)).2
  rw [mul_zero] at h1
  exact zero_ne_one h1

/-- The cone category with morphism spaces `k[X]` is spherical and its objects have scalar
endomorphisms, but it is not an additive spherical category: the morphisms from `0` to `1` form
a space of infinite dimension. -/
theorem not_isAdditiveSpherical_cone_polynomial :
    IsSpherical (HomSystem.cone k (Polynomial k)).Cat ∧
      (∀ X : (HomSystem.cone k (Polynomial k)).Cat,
        Function.Bijective (algebraMap k (End X))) ∧
      ¬ IsAdditiveSpherical k (HomSystem.cone k (Polynomial k)).Cat :=
  ⟨inferInstance, HomSystem.bijective_algebraMap_end_cone, fun h =>
    HomSystem.not_finite_hom_cone Polynomial.not_finite (h.finite_hom _ _)⟩

end HomSystem

/-! ### Representations of involutory Hopf algebras -/

section HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The finite-dimensional representations of an involutory Hopf algebra over a field, with the
pivotal structure of the unit element, form an additive spherical category. -/
theorem isAdditiveSpherical_fdRep (hS : Hopf.IsInvolutory k A) :
    let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)
    IsAdditiveSpherical k (Hopf.FDRep k A) :=
  Hopf.FDRep.isAdditiveSpherical hS

/-- In the additive spherical category of the finite-dimensional representations of an involutory
Hopf algebra, the trace of an endomorphism is the trace of its linear map, and the dimension of
a representation is the dimension of its underlying vector space. -/
theorem scalarTrace_fdRep (hS : Hopf.IsInvolutory k A) :
    let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)
    IsAdditiveSpherical k (Hopf.FDRep k A) ∧
      (∀ (M : Hopf.FDRep k A) (f : M ⟶ M), scalarTrace k f = LinearMap.trace k M.V f.1) ∧
      ∀ M : Hopf.FDRep k A, scalarDim k M = (Module.finrank k M.V : k) :=
  ⟨Hopf.FDRep.isAdditiveSpherical hS, fun _ f => Hopf.FDRep.scalarTrace_one hS f,
    fun M => Hopf.FDRep.scalarDim_one hS M⟩

/-- The category of finite-dimensional representations of a finite-dimensional involutory Hopf
algebra whose dimension is not zero in the ground field is non-degenerate. -/
theorem isNonDegenerate_fdRep [Module.Finite k A] (hS : Hopf.IsInvolutory k A)
    (hdim : (Module.finrank k A : k) ≠ 0) :
    let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)
    IsNonDegenerate (Hopf.FDRep k A) := by
  obtain ⟨Λ, hΛ, -, hε⟩ := Hopf.exists_integral_of_involutive hS hdim
  exact Hopf.FDRep.isNonDegenerate hΛ hε hS

end HopfAlgebra

section RightDualsLinear

open PivotalCategory SphericalSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  [PivotalCategoryB C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The two encodings of the duals: when the two pivots agree at every object, the category is
an additive spherical category in the encoding with left duals exactly when it is one,
`CategoryTheory.IsAdditiveSpherical`, in the encoding with right duals. -/
theorem isAdditiveSpherical_iff_isAdditiveSpherical_pivotalCategoryB
    (h : ∀ A : C, PivotsAgree A) :
    PivotalCategory.IsAdditiveSpherical C k ↔ CategoryTheory.IsAdditiveSpherical k C := by
  have key : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
    funext fun c => Algebra.algebraMap_eq_smul_one c
  constructor
  · intro hs
    exact @CategoryTheory.IsAdditiveSpherical.mk k _ C _ _ _ _ _ _ _ _
      ((isSpherical_iff_isSpherical_pivotalCategoryB h).1 hs.toIsSpherical)
      (key ▸ hs.bijective_smul_id) hs.finiteDimensional_hom
  · intro hs
    exact @PivotalCategory.IsAdditiveSpherical.mk C _ _ _ _ k _ _ _ _ _
      ((isSpherical_iff_isSpherical_pivotalCategoryB h).2 hs.toIsSpherical)
      (key ▸ hs.algebraMap_bijective) hs.finite_hom

/-- The two encodings of the duals: when the two pivots agree at every object, the category is
nondegenerate in the encoding with left duals exactly when it is a non-degenerate,
`CategoryTheory.IsNonDegenerate`, additive spherical category in the encoding with right
duals. -/
theorem isNondegenerateSpherical_iff_isNonDegenerate (h : ∀ A : C, PivotsAgree A) :
    IsNondegenerateSpherical C k ↔
      CategoryTheory.IsAdditiveSpherical k C ∧ CategoryTheory.IsNonDegenerate C := by
  have e : ∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A),
      tracePairing k A B f g = PivotalCategoryB.leftTrace (f ≫ g) := fun {A B} f g =>
    leftTrace_eq_pivotalCategoryB_leftTrace (h A) (f ≫ g)
  constructor
  · intro hs
    refine ⟨(isAdditiveSpherical_iff_isAdditiveSpherical_pivotalCategoryB k h).1
      hs.toIsAdditiveSpherical, fun A B => ⟨fun f hf => (hs.nondegenerate A B).1 f fun g => ?_,
        fun g hg => (hs.nondegenerate A B).2 g fun f => ?_⟩⟩
    · rw [e]; exact hf g
    · rw [e]; exact hg f
  · rintro ⟨ha, hn⟩
    exact @IsNondegenerateSpherical.mk C _ _ _ _ k _ _ _ _ _
      ((isAdditiveSpherical_iff_isAdditiveSpherical_pivotalCategoryB k h).2 ha) fun A B =>
        ⟨fun f hf => (hn A B).1 f fun g => by rw [← e]; exact hf g,
          fun g hg => (hn A B).2 g fun f => by rw [← e]; exact hg f⟩

end RightDualsLinear

end AdditiveSphericalSanity

end CategoryTheory
