import Canon.TensorCat.Spherical.Additive
import Canon.TensorCat.AdditiveSpherical.Sanity
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.CategoryTheory.DualityFunctor

/-!
# Tests for additive spherical categories

* Forms of the definition: it is equivalent to the class `CategoryTheory.IsAdditiveSpherical`
  on which Barrett and Westbury's theorem rests; spelled out, the two traces of every
  endomorphism agree, the scalars are the endomorphisms of the unit object and the morphism
  spaces are finite-dimensional; the spherical condition may be put as `tr_L (fᘁ) = tr_L f`,
  the form with the dual morphism.
* Properties: the endomorphisms of the unit object form a field, isomorphic to the ground
  field; morphism spaces have finite bases; in characteristic zero they are not finitely
  generated abelian groups; the duality is additive and linear on morphisms; the trace is
  linear, cyclic and multiplicative on tensor products; the unit object has dimension `1`,
  dimensions multiply on tensor products and an object and its dual have the same dimension.
* Examples: the `ℤ`-graded `ℚ`-lines with the sign pivotal structure, where the endomorphisms
  of the unit object are `ℚ`, morphism spaces have dimension at most one and the line of degree
  `n` has dimension `(-1) ^ n`; finite-dimensional vector spaces; pointed categories with a
  character of values `±1`; the finite-dimensional representations of an involutory Hopf
  algebra, where the trace is the trace of linear maps.
* What fails: the graded lines with the pivotal structure `2 ^ n` (not spherical: the line of
  degree `1` has left dimension `1 / 2` and right dimension `2`); the discrete category with
  endomorphism rings `ℚ × ℚ` (the endomorphisms of the unit object are not a field); the cone
  category with morphism spaces `ℚ[X]` (a morphism space of infinite dimension).
-/

namespace CategoryTheory

namespace AdditiveSphericalCategorySanity

open MonoidalCategory TensorCat PivotalCategoryB

universe w v u

/-! ### Forms of the definition -/

section Forms

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The proposition holds exactly when the category is of the class of additive spherical
categories on which Barrett and Westbury's theorem rests. -/
theorem isAdditiveSphericalCategory_iff :
    IsAdditiveSphericalCategory k C ↔ IsAdditiveSpherical k C :=
  ⟨fun h => { toIsSpherical := h.1, algebraMap_bijective := h.2.1, finite_hom := h.2.2 },
    fun h => ⟨h.toIsSpherical, h.algebraMap_bijective, h.finite_hom⟩⟩

/-- Spelled out: the left and the right trace of every endomorphism agree, every endomorphism
of the unit object is a unique scalar, and every morphism space is finite-dimensional. -/
theorem isAdditiveSphericalCategory_iff_forall :
    IsAdditiveSphericalCategory k C ↔
      (∀ (X : C) (f : X ⟶ X), leftTrace f = rightTrace f) ∧
        Function.Bijective (algebraMap k (End (𝟙_ C))) ∧ ∀ X Y : C, Module.Finite k (X ⟶ Y) :=
  ⟨fun h => ⟨fun _ f => h.1.leftTrace_eq_rightTrace f, h.2⟩,
    fun h => ⟨⟨fun f => h.1 _ f⟩, h.2⟩⟩

/-- The spherical condition in the form with the dual morphism, `tr_L (fᘁ) = tr_L f`: the
left trace of the dual of an endomorphism is its right trace. -/
theorem isAdditiveSphericalCategory_iff_leftTrace_rightAdjointMate :
    IsAdditiveSphericalCategory k C ↔
      (∀ (X : C) (f : X ⟶ X), leftTrace (fᘁ) = leftTrace f) ∧
        Function.Bijective (algebraMap k (End (𝟙_ C))) ∧ ∀ X Y : C, Module.Finite k (X ⟶ Y) := by
  have key : ∀ (X : C) (f : X ⟶ X), leftTrace (fᘁ) = rightTrace f := fun X f =>
    Pivotal.RigidDuals.loop_left_rightAdjointMate (fun X : C => pivotalIso X)
      (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) f
  rw [isAdditiveSphericalCategory_iff_forall]
  exact and_congr_left' (forall₂_congr fun X f => by rw [key, eq_comm])

end Forms

/-! ### Properties -/

section Properties

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

variable (C) in
/-- The endomorphisms of the unit object of an additive spherical category form a field, the
field `F` of the source. -/
theorem isField_end_unit (h : IsAdditiveSphericalCategory k C) : IsField (End (𝟙_ C)) :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.isField_end_unit k C

variable (C) in
/-- The ground field is, as an algebra, the ring of endomorphisms of the unit object. -/
theorem nonempty_algEquiv_end_unit (h : IsAdditiveSphericalCategory k C) :
    Nonempty (k ≃ₐ[k] End (𝟙_ C)) :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.nonempty_algEquiv_end_unit k C

/-- Every morphism space of an additive spherical category has a finite basis over the ground
field. -/
theorem exists_basis_hom (h : IsAdditiveSphericalCategory k C) (X Y : C) :
    ∃ (n : ℕ), Nonempty (Module.Basis (Fin n) k (X ⟶ Y)) :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.exists_basis_hom k X Y

variable (C) in
/-- Over a field of characteristic zero the endomorphisms of the unit object of an additive
spherical category are not a finitely generated abelian group: finite generation of the
morphism groups cannot be asked together with a field of endomorphisms of characteristic
zero. -/
theorem not_addGroupFG_end_unit [CharZero k] (h : IsAdditiveSphericalCategory k C) :
    ¬ AddGroup.FG (𝟙_ C ⟶ 𝟙_ C) :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.not_addGroupFG_end_unit k C

omit [PivotalCategoryB C] [Linear k C] [MonoidalLinear k C] in
/-- The duality is additive on every group of morphisms; no pivotal structure is needed. -/
theorem rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ :=
  CategoryTheory.rightAdjointMate_add f g

omit [PivotalCategoryB C] in
/-- The duality is linear on every space of morphisms. -/
theorem rightAdjointMate_smul {X Y : C} (a : k) (f : X ⟶ Y) : (a • f)ᘁ = a • fᘁ :=
  CategoryTheory.rightAdjointMate_smul k a f

/-- Both traces of an endomorphism are the multiple of the identity of the unit object by one
scalar, its trace. -/
theorem leftTrace_eq_smul_and_rightTrace_eq_smul (h : IsAdditiveSphericalCategory k C) {X : C}
    (f : X ⟶ X) :
    leftTrace f = scalarTrace k f • 𝟙 (𝟙_ C) ∧ rightTrace f = scalarTrace k f • 𝟙 (𝟙_ C) :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  ⟨AdditiveSphericalSanity.leftTrace_eq_smul k f, AdditiveSphericalSanity.rightTrace_eq_smul k f⟩

/-- The trace is additive and homogeneous. -/
theorem scalarTrace_add_smul (h : IsAdditiveSphericalCategory k C) {X : C} (a : k)
    (f g : X ⟶ X) : scalarTrace k (a • f + g) = a * scalarTrace k f + scalarTrace k g := by
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  rw [AdditiveSphericalSanity.scalarTrace_add, AdditiveSphericalSanity.scalarTrace_smul]

/-- The trace of a tensor product of two endomorphisms is the product of their traces. -/
theorem scalarTrace_tensorHom (h : IsAdditiveSphericalCategory k C) {X Y : C} (f : X ⟶ X)
    (g : Y ⟶ Y) : scalarTrace k (f ⊗ₘ g) = scalarTrace k f * scalarTrace k g :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.scalarTrace_tensorHom k f g

/-- The trace of the dual of an endomorphism is the trace of the endomorphism. -/
theorem scalarTrace_rightAdjointMate (h : IsAdditiveSphericalCategory k C) {X : C}
    (f : X ⟶ X) : scalarTrace k (fᘁ) = scalarTrace k f :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.scalarTrace_rightAdjointMate k f

variable (C) in
/-- The unit object has dimension `1`. -/
theorem scalarDim_unit (h : IsAdditiveSphericalCategory k C) : scalarDim k (𝟙_ C) = 1 :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  AdditiveSphericalSanity.scalarDim_unit k C

/-- The dimension of a tensor product is the product of the dimensions, and an object and its
dual have the same dimension. -/
theorem scalarDim_tensor_and_rightDual (h : IsAdditiveSphericalCategory k C) (X Y : C) :
    scalarDim k (X ⊗ Y) = scalarDim k X * scalarDim k Y ∧
      scalarDim k (Xᘁ : C) = scalarDim k X :=
  have : IsAdditiveSpherical k C := (isAdditiveSphericalCategory_iff k C).1 h
  ⟨AdditiveSphericalSanity.scalarDim_tensor k X Y, AdditiveSphericalSanity.scalarDim_rightDual k X⟩

end Properties

/-! ### Examples -/

section Examples

/-- The `ℤ`-graded `ℚ`-lines with the sign pivotal structure form an additive spherical
category over `ℚ`. -/
theorem isAdditiveSphericalCategory_signLines : IsAdditiveSphericalCategory ℚ SignLines :=
  ⟨SignLines.isSpherical, SignLines.bijective_algebraMap_end _, SignLines.finite_hom⟩

/-- In the graded lines the endomorphisms of the unit object are the rational numbers, and
every morphism space has dimension at most one. -/
theorem finrank_hom_signLines_le_one :
    Function.Bijective (algebraMap ℚ (End (𝟙_ SignLines))) ∧
      ∀ x y : SignLines, Module.finrank ℚ (x ⟶ y) ≤ 1 := by
  refine ⟨SignLines.bijective_algebraMap_end _, fun x y => ?_⟩
  by_cases h : SignLines.deg x = SignLines.deg y
  · obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain rfl : x = y := h
    exact ((bijective_algebraMap_end_iff_finrank (k := ℚ) _).1
      (SignLines.bijective_algebraMap_end _)).le
  · have : Subsingleton (x ⟶ y) :=
      ⟨fun f g => by rw [SignLines.eq_zero_of_deg_ne f h, SignLines.eq_zero_of_deg_ne g h]⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1

/-- With the sign pivotal structure the line of degree `n` has dimension `(-1) ^ n`, and both
traces of a scalar `f` on it are `(-1) ^ n f`. -/
theorem scalarDim_signLines (x : SignLines) :
    scalarDim ℚ x = (-1) ^ SignLines.deg x ∧ ∀ f : x ⟶ x,
      leftTrace f = ((-1) ^ SignLines.deg x * SignLines.scalar f) • 𝟙 (𝟙_ SignLines) ∧
        rightTrace f = ((-1) ^ SignLines.deg x * SignLines.scalar f) • 𝟙 (𝟙_ SignLines) :=
  ⟨SignLines.scalarDim_eq x, fun f => ⟨SignLines.leftTrace_eq f, SignLines.rightTrace_eq f⟩⟩

/-- Finite-dimensional vector spaces over a field form an additive spherical category, in which
the trace of an endomorphism is the trace of the linear map. -/
theorem isAdditiveSphericalCategory_fgModuleCat (K : Type u) [Field K]
    [PivotalCategoryB (FGModuleCat.{u} K)] :
    IsAdditiveSphericalCategory K (FGModuleCat.{u} K) ∧
      ∀ (V : FGModuleCat.{u} K) (f : V ⟶ V), scalarTrace K f = LinearMap.trace K V f.hom.hom :=
  ⟨(isAdditiveSphericalCategory_iff K _).2 fgModuleCat_isAdditiveSpherical,
    fun _ f => fgModuleCat_scalarTrace f⟩

/-- The pointed category of an abelian group over a field, with the pivotal structure of a
character `κ`, is an additive spherical category exactly when `κ` takes the values `±1`. -/
theorem isAdditiveSphericalCategory_pointed_iff {G : Type u} {k : Type v} [AddCommGroup G]
    [Field k] (c : Bicharacter G k) (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) :
    @IsAdditiveSphericalCategory k _ (Pointed c) _ _ _ (Pointed.pivotalOfCharacter κ hκ)
      _ _ _ _ ↔ ∀ g, κ g * κ g = 1 :=
  (@isAdditiveSphericalCategory_iff k _ (Pointed c) _ _ _ (Pointed.pivotalOfCharacter κ hκ)
    _ _ _ _).trans (AdditiveSphericalSanity.isAdditiveSpherical_pointed_iff c κ hκ)

/-- The finite-dimensional representations of an involutory Hopf algebra over a field, with the
pivotal structure of the unit element, form an additive spherical category, in which the trace
of an endomorphism is the trace of its linear map and the dimension of a representation is the
dimension of its vector space. -/
theorem isAdditiveSphericalCategory_fdRep {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] (hS : Hopf.IsInvolutory k A) :
    @IsAdditiveSphericalCategory k _ (Hopf.FDRep k A) _ _ _
        (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)) _ _ _ _ ∧
      (∀ (M : Hopf.FDRep k A) (f : M ⟶ M),
        @scalarTrace _ _ _ _ k _ _ _ (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS))
          M f = LinearMap.trace k M.V f.1) ∧
      ∀ M : Hopf.FDRep k A,
        @scalarDim _ _ _ _ k _ _ _ (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS))
          M = (Module.finrank k M.V : k) :=
  ⟨(@isAdditiveSphericalCategory_iff k _ (Hopf.FDRep k A) _ _ _
      (Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)) _ _ _ _).2
      (AdditiveSphericalSanity.scalarTrace_fdRep hS).1,
    (AdditiveSphericalSanity.scalarTrace_fdRep hS).2⟩

end Examples

/-! ### What fails -/

section NonExamples

/-- The `ℤ`-graded `ℚ`-lines with the pivotal structure `2 ^ n` have scalar endomorphisms and
finite-dimensional morphism spaces, and they are not an additive spherical category: the two
traces differ. -/
theorem not_isAdditiveSphericalCategory_twoPowLines :
    Function.Bijective (algebraMap ℚ (End (𝟙_ TwoPowLines))) ∧
      (∀ x y : TwoPowLines, Module.Finite ℚ (x ⟶ y)) ∧
      ¬ IsAdditiveSphericalCategory ℚ TwoPowLines :=
  ⟨TwoPowLines.bijective_algebraMap_end _, TwoPowLines.finite_hom,
    fun h => TwoPowLines.not_isSpherical h.1⟩

/-- On the line of degree `1` with the pivotal structure `2 ^ n` the left trace of the identity
is `1 / 2` and its right trace is `2`. -/
theorem leftTrace_ne_rightTrace_twoPowLines :
    leftTrace (𝟙 (TwoPowLines.obj 1)) = (2⁻¹ : ℚ) • 𝟙 (𝟙_ TwoPowLines) ∧
      rightTrace (𝟙 (TwoPowLines.obj 1)) = (2 : ℚ) • 𝟙 (𝟙_ TwoPowLines) := by
  constructor
  · rw [TwoPowLines.leftTrace_eq, TwoPowLines.scalar_id]
    change (((2 : ℚ) ^ (1 : ℤ))⁻¹ * 1) • 𝟙 (𝟙_ TwoPowLines) = _
    norm_num
  · rw [TwoPowLines.rightTrace_eq, TwoPowLines.scalar_id]
    change ((1 : ℚ) * (2 : ℚ) ^ (1 : ℤ)) • 𝟙 (𝟙_ TwoPowLines) = _
    norm_num

/-- The discrete rational category of the integers whose objects have endomorphism ring `ℚ × ℚ`
is spherical, its morphism spaces are finite-dimensional and the scalars act faithfully on its
unit object, and it is not an additive spherical category over `ℚ`: the scalars are not all the
endomorphisms of the unit object. -/
theorem not_isAdditiveSphericalCategory_discrete_prod :
    IsSpherical (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat ∧
      (∀ X Y : (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat, Module.Finite ℚ (X ⟶ Y)) ∧
      Function.Injective (algebraMap ℚ (End (𝟙_ (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat))) ∧
      ¬ IsAdditiveSphericalCategory ℚ (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat :=
  ⟨inferInstance, HomSystem.finite_hom _,
    HomSystem.injective_algebraMap_end _ _ (algebraMap ℚ (ℚ × ℚ)).injective,
    fun h => (AdditiveSphericalSanity.not_isAdditiveSpherical_discrete_prod ℚ ℤ).2.2
      ((isAdditiveSphericalCategory_iff ℚ _).1 h)⟩

/-- In that category the endomorphisms of the unit object are not a field, so that no choice
of ground field makes it an additive spherical category. -/
theorem not_isField_end_unit_discrete_prod :
    ¬ IsField (End (𝟙_ (HomSystem.discrete ℚ (ℚ × ℚ) ℤ).Cat)) :=
  AdditiveSphericalSanity.not_isField_end_unit_discrete_prod ℚ ℤ

/-- The rational cone category with morphism spaces `ℚ[X]` is spherical and its objects have
scalar endomorphisms, and it is not an additive spherical category: the morphisms from `0` to
`1` form a space of infinite dimension. -/
theorem not_isAdditiveSphericalCategory_cone_polynomial :
    IsSpherical (HomSystem.cone ℚ (Polynomial ℚ)).Cat ∧
      (∀ X : (HomSystem.cone ℚ (Polynomial ℚ)).Cat,
        Function.Bijective (algebraMap ℚ (End X))) ∧
      ¬ IsAdditiveSphericalCategory ℚ (HomSystem.cone ℚ (Polynomial ℚ)).Cat :=
  ⟨inferInstance, HomSystem.bijective_algebraMap_end_cone,
    fun h => (AdditiveSphericalSanity.not_isAdditiveSpherical_cone_polynomial ℚ).2.2
      ((isAdditiveSphericalCategory_iff ℚ _).1 h)⟩

end NonExamples

end AdditiveSphericalCategorySanity

end CategoryTheory
