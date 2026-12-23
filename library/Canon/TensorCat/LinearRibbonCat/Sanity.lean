import Canon.TensorCat.LinearRibbonCat
import Canon.TensorCat.RibbonStructure
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.RibbonDualChoice
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonLaurent
import Canon.QuantumGroup.LusztigRepBraiding.Sanity

/-!
# Tests for linear ribbon categories as objects

* Laws: for every linear ribbon category the two equations of a ribbon structure hold, in the
  two orders of the double braiding; the twist is natural and is the identity on the unit
  object; the double braiding of the dual of `X` with `X`, followed by the evaluation, is the
  evaluation after `θ_X⁻²`; the tensor product and the composition of morphisms are bilinear
  over `k`.
* Link: a linear ribbon category is a linear braided monoidal category with duals together
  with a ribbon structure in the sense of `TensorCat.RibbonStructure`, and conversely; it is
  determined by its twist.
* Choice of duals: the condition on the twist holds for every exact pairing, it is unchanged
  when other right duals are chosen, and so it makes sense on a category in which duals are
  only known to exist, where it holds for some choice exactly when it holds for all.
* Examples: `Rep_q^fd(G)` with a braiding and ribbon structure of its data, among them
  `SL₂` at `q = T ^ 2`, with twist `-T ^ 3` on the vector representation, whose inverse is the
  ribbon element `-A⁻³` of the Temperley–Lieb category for `A = T`, and `SL₃` at `q = T ^ 3`;
  finite-dimensional vector spaces over a field, and every linear symmetric monoidal
  category with duals, with the trivial twist; the two super lines with the Koszul braiding
  and the twist `θ_odd = -1`; the pointed category of the bicharacter `2^(xy)` on `ℤ/3` over
  `ℤ/7` with the twist of its quadratic form, with values `1, 2, 2`, whose braiding is not
  symmetric.
* Non-examples: on the last category the trivial automorphism is not the twist of a linear
  ribbon category, nor is the quadratic form times a character of order three, which is a
  balancing transformation that does not commute with duals; on vector spaces over `ℚ` the
  multiplication by `-1` is not one either.
-/

namespace TensorCat

namespace LinearRibbonCat

open CategoryTheory MonoidalCategory Pointed

universe v w u

section Choice

variable {k : Type u} [CommRing k]

/-- The twist slides through the evaluation of any exact pairing of `X` with `Y`, whatever the
chosen dual of `X` is. -/
theorem twist_comp_evaluation_of_exactPairing (C : LinearRibbonCat.{v, w} k) (X Y : C.Obj)
    [ExactPairing X Y] :
    C.twist.hom.app Y ▷ X ≫ ε_ X Y = Y ◁ C.twist.hom.app X ≫ ε_ X Y :=
  C.isRibbon.app_whiskerRight_comp_evaluation X Y

/-- A linear ribbon category with other right duals chosen for its objects. -/
def changeDuals (C : LinearRibbonCat.{v, w} k) (r : RightRigidCategory C.Obj) :
    LinearRibbonCat.{v, w} k where
  Obj := C.Obj
  rightRigid := r
  twist := C.twist
  isRibbon := (isRibbon_congr_rightRigid r C.rightRigid C.twist).2 C.isRibbon

/-- Changing the chosen duals leaves the twist alone. -/
theorem changeDuals_twist (C : LinearRibbonCat.{v, w} k) (r : RightRigidCategory C.Obj) :
    (C.changeDuals r).twist = C.twist :=
  rfl

/-- Changing the chosen duals back gives the linear ribbon category back. -/
theorem changeDuals_changeDuals (C : LinearRibbonCat.{v, w} k) (r : RightRigidCategory C.Obj) :
    (C.changeDuals r).changeDuals C.rightRigid = C :=
  rfl

/-- The commutation of the twist with duals holds for every choice of right duals. -/
theorem twist_rightDual_of_rightRigid (C : LinearRibbonCat.{v, w} k)
    (r : RightRigidCategory C.Obj) (X : C.Obj) :
    @rightAdjointMate _ _ _ X X (r.rightDual X) (r.rightDual X) (C.twist.hom.app X) =
      C.twist.hom.app (r.rightDual X).rightDual :=
  (C.changeDuals r).isRibbon.2 X

variable (C : Type v) [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]

/-- On a braided monoidal category in which duals exist, an automorphism `θ` of the identity
functor meets the condition of a linear ribbon category for some choice of duals exactly when
it meets it for every choice, and exactly when it is a twist that slides through the evaluation
of every exact pairing. -/
theorem exists_rightRigid_isRibbon_iff (hd : ∀ X : C, ∃ Y : C, Nonempty (ExactPairing X Y))
    (θ : 𝟭 C ≅ 𝟭 C) :
    ((∃ r : RightRigidCategory C, @IsRibbon C _ _ _ r θ) ↔
        ∀ r : RightRigidCategory C, @IsRibbon C _ _ _ r θ) ∧
      ((∀ r : RightRigidCategory C, @IsRibbon C _ _ _ r θ) ↔
        IsTwist θ ∧ ∀ (X Y : C) [ExactPairing X Y],
          θ.hom.app Y ▷ X ≫ ε_ X Y = Y ◁ θ.hom.app X ≫ ε_ X Y) := by
  let r₀ : RightRigidCategory C :=
    { rightDual := fun X => { rightDual := (hd X).choose, exact := (hd X).choose_spec.some } }
  exact ⟨⟨fun ⟨r, h⟩ r' => (isRibbon_congr_rightRigid r r' θ).1 h, fun h => ⟨r₀, h r₀⟩⟩,
    ⟨fun h => (@isRibbon_iff_forall_exactPairing C _ _ _ r₀ θ).1 (h r₀),
      fun h r => (@isRibbon_iff_forall_exactPairing C _ _ _ r θ).2 h⟩⟩

end Choice

section Laws

variable {k : Type u} [CommRing k] (C : LinearRibbonCat.{v, w} k)

/-- The balancing equation: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem twist_tensor (X Y : C.Obj) :
    C.twist.hom.app (X ⊗ Y) =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ (C.twist.hom.app X ⊗ₘ C.twist.hom.app Y) :=
  C.isRibbon.1 X Y

/-- The balancing equation in the other order: `θ_{X ⊗ Y} = c_{Y,X} ∘ c_{X,Y} ∘ (θ_X ⊗ θ_Y)`. -/
theorem twist_tensor' (X Y : C.Obj) :
    C.twist.hom.app (X ⊗ Y) =
      (C.twist.hom.app X ⊗ₘ C.twist.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := by
  have h1 := BraidedCategory.braiding_naturality (C.twist.hom.app X) (C.twist.hom.app Y)
  have h2 := BraidedCategory.braiding_naturality (C.twist.hom.app Y) (C.twist.hom.app X)
  simp only [Functor.id_obj] at h1 h2
  rw [twist_tensor, ← h2, ← Category.assoc, ← h1, Category.assoc]

/-- The twist commutes with duals: `(θ_X)^* = θ_{X^*}`. -/
theorem twist_rightDual (X : C.Obj) : (C.twist.hom.app X)ᘁ = C.twist.hom.app Xᘁ :=
  C.isRibbon.2 X

/-- The twist slides through the evaluation: `ev ∘ (θ_{X^*} ⊗ id) = ev ∘ (id ⊗ θ_X)`. -/
theorem twist_whiskerRight_comp_evaluation (X : C.Obj) :
    C.twist.hom.app (Xᘁ : C.Obj) ▷ X ≫ ε_ X (Xᘁ : C.Obj) =
      (Xᘁ : C.Obj) ◁ C.twist.hom.app X ≫ ε_ X (Xᘁ : C.Obj) := by
  have h : (C.twist.hom.app X)ᘁ ▷ X ≫ ε_ X (Xᘁ : C.Obj) =
      (Xᘁ : C.Obj) ◁ C.twist.hom.app X ≫ ε_ X (Xᘁ : C.Obj) :=
    rightAdjointMate_comp_evaluation (C.twist.hom.app X)
  rwa [twist_rightDual C X] at h

/-- The double braiding of the dual of `X` with `X`, followed by the evaluation, is the
evaluation after the inverse square of the twist of `X`:
`ev ∘ c_{X,X^*} ∘ c_{X^*,X} = ev ∘ (id ⊗ θ_X⁻²)`. -/
theorem double_braiding_comp_evaluation (X : C.Obj) :
    (β_ (Xᘁ : C.Obj) X).hom ≫ (β_ X (Xᘁ : C.Obj)).hom ≫ ε_ X (Xᘁ : C.Obj) =
      (Xᘁ : C.Obj) ◁ (C.twist.inv.app X ≫ C.twist.inv.app X) ≫ ε_ X (Xᘁ : C.Obj) :=
  monodromy_comp_evaluation_of_iso X (C.twist.app X) (C.twist.app (Xᘁ : C.Obj))
    (C.isRibbon.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C.Obj))
    (twist_whiskerRight_comp_evaluation C X)

/-- The twist of the unit object is the identity. -/
theorem twist_unit : C.twist.hom.app (𝟙_ C.Obj) = 𝟙 (𝟙_ C.Obj) :=
  C.isRibbon.1.app_unit

/-- The twist is natural: `θ_Y ∘ f = f ∘ θ_X`. -/
theorem twist_naturality {X Y : C.Obj} (f : X ⟶ Y) :
    f ≫ C.twist.hom.app Y = C.twist.hom.app X ≫ f :=
  C.twist.hom.naturality f

/-- The twist of an object is invertible. -/
theorem isIso_twist (X : C.Obj) : IsIso (C.twist.hom.app X) :=
  inferInstance

/-- Composition is linear in the first morphism. -/
theorem smul_comp (r : k) {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r • f) ≫ g = r • (f ≫ g) :=
  Linear.smul_comp X Y Z r f g

/-- Composition is linear in the second morphism. -/
theorem comp_smul (r : k) {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) :=
  Linear.comp_smul X Y Z f r g

/-- The tensor product of morphisms is linear in the first morphism. -/
theorem smul_tensorHom (r : k) {X Y X' Y' : C.Obj} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- The tensor product of morphisms is linear in the second morphism. -/
theorem tensorHom_smul (r : k) {X Y X' Y' : C.Obj} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The tensor product of morphisms is additive in the first morphism. -/
theorem add_tensorHom {X Y X' Y' : C.Obj} (f f' : X ⟶ Y) (g : X' ⟶ Y') :
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g := by
  rw [tensorHom_def, tensorHom_def, tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp]

/-- The twist of a tensor product of an object with the unit object is the twist of the
object, tensored with the identity. -/
theorem twist_tensor_unit (X : C.Obj) :
    C.twist.hom.app (X ⊗ 𝟙_ C.Obj) = C.twist.hom.app X ▷ 𝟙_ C.Obj := by
  have h : (ρ_ X).hom ≫ C.twist.hom.app X = C.twist.hom.app (X ⊗ 𝟙_ C.Obj) ≫ (ρ_ X).hom :=
    C.twist.hom.naturality (ρ_ X).hom
  rw [← cancel_mono (ρ_ X).hom, ← h]
  exact (rightUnitor_naturality _).symm

end Laws

section Link

variable {k : Type u} [CommRing k]

/-- The ribbon structure, in the sense of `TensorCat.RibbonStructure`, of a linear ribbon
category. -/
def ribbonStructure (C : LinearRibbonCat.{v, w} k) : RibbonStructure C.Obj :=
  ⟨C.twist, C.isRibbon⟩

/-- The linear ribbon category of a linear braided monoidal category with duals and a ribbon
structure on it. -/
def ofRibbonStructure (C : Type v) [Category.{w} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [BraidedCategory C] (r : RibbonStructure C) : LinearRibbonCat.{v, w} k where
  Obj := C
  twist := r.twist
  isRibbon := r.isRibbon

/-- Every linear ribbon category is the one of its underlying category and its ribbon
structure. -/
theorem ofRibbonStructure_ribbonStructure (C : LinearRibbonCat.{v, w} k) :
    ofRibbonStructure C.Obj C.ribbonStructure = C :=
  rfl

/-- The ribbon structure of the linear ribbon category of a ribbon structure `r` is `r`. -/
theorem ribbonStructure_ofRibbonStructure (C : Type v) [Category.{w} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [BraidedCategory C] (r : RibbonStructure C) :
    (ofRibbonStructure (k := k) C r).ribbonStructure = r :=
  rfl

/-- Two linear ribbon categories on the same linear braided monoidal category with duals are
equal exactly when their twists are. -/
theorem ofRibbonStructure_injective (C : Type v) [Category.{w} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [BraidedCategory C] :
    Function.Injective (ofRibbonStructure (k := k) C) := fun r s h => by
  obtain ⟨θ, hθ⟩ := r
  obtain ⟨θ', hθ'⟩ := s
  have h1 : θ = θ' := by
    injection h with h1
  cases h1
  rfl

/-- The automorphisms of the identity functor that are the twist of a linear ribbon category
on a given linear braided monoidal category with duals are those with `IsRibbon θ`. -/
theorem exists_ofRibbonStructure_twist_eq_iff (C : Type v) [Category.{w} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ r : RibbonStructure C, (ofRibbonStructure (k := k) C r).twist = θ) ↔ IsRibbon θ :=
  ⟨fun ⟨r, h⟩ => h ▸ r.isRibbon, fun h => ⟨⟨θ, h⟩, rfl⟩⟩

end Link

section Symmetric

variable (k : Type u) [CommRing k] (C : Type v) [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [SymmetricCategory C]

/-- A linear symmetric monoidal category with duals is a linear ribbon category with the
trivial twist. -/
def ofSymmetric : LinearRibbonCat.{v, w} k where
  Obj := C
  twist := Iso.refl _
  isRibbon := isRibbon_refl_of_symmetric

/-- The twist of a symmetric category is the identity. -/
theorem ofSymmetric_twist_app (X : C) : (ofSymmetric k C).twist.hom.app X = 𝟙 X :=
  rfl

end Symmetric

section Vec

/-- Finite-dimensional vector spaces over a field `k`, with the exchange of the factors as
braiding and the trivial twist, form a linear ribbon category. -/
noncomputable def vec (k : Type u) [Field k] : LinearRibbonCat.{u + 1, u} k :=
  ofSymmetric k (FGModuleCat.{u} k)

/-- The objects of the example are the finite-dimensional vector spaces. -/
theorem vec_obj (k : Type u) [Field k] : (vec k).Obj = FGModuleCat.{u} k :=
  rfl

/-- The twist of a vector space is the identity. -/
theorem vec_twist_app (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    (vec k).twist.hom.app V = 𝟙 V :=
  rfl

/-- Multiplication by `-1` is an automorphism of the identity functor of the vector spaces
over `ℚ` that is not a balancing transformation, hence not the twist of a linear ribbon
category of vector spaces. -/
theorem not_exists_twist_eq_smulAut_neg_one :
    ¬ ∃ r : RibbonStructure (FGModuleCat.{0} ℚ),
      (ofRibbonStructure (k := ℚ) (FGModuleCat.{0} ℚ) r).twist =
        smulAut ℚ (FGModuleCat.{0} ℚ) (-1) := by
  rintro ⟨r, h⟩
  refine not_isTwist_smulAut (fgModuleCat_id_tensorUnit_ne_zero ℚ) (u := (-1 : ℚˣ))
    (by decide) ?_
  rw [← h]
  exact r.isRibbon.1

end Vec

section QuantumGroup

open QuantumGroup QuantumGroup.ReductiveDatum LaurentPolynomial

/-- `Rep_q^fd(G)` with a braiding and a ribbon structure for it is a linear ribbon category. -/
noncomputable def ofRepG {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
    {q : kˣ} [BraidedCategory (FreeLusztigRep G k q)]
    {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _} (h : TensorCat.IsRibbon θ) : LinearRibbonCat k where
  Obj := FreeLusztigRep G k q
  twist := θ
  isRibbon := h

/-- For every connected reductive group and data over a field in which `2 ≠ 0` and `q` is not a
root of unity, there is a linear ribbon category on the objects of `Rep_q(G)` of finite
dimension, the restriction of the structure of all of `Rep_q(G)`. -/
theorem exists_repG_field {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
    (D : RibbonDatum G k q) (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ C : LinearRibbonCat.{_, u} k, C.Obj = FreeLusztigRep G k q := by
  obtain ⟨R⟩ := LusztigRibbonData.nonempty_of_field D h2 hq
  let := R.braided
  exact ⟨ofRepG R.isRibbon, rfl⟩

/-- For every connected reductive group and data over `ℤ[T, T⁻¹]` with `q = T ^ d`, there is a
linear ribbon category on the objects of `Rep_q(G)` that are free of finite rank. -/
theorem exists_repG {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
    (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) :
    ∃ C : LinearRibbonCat.{_, 0} ℤ[T;T⁻¹], C.Obj = FreeLusztigRep G ℤ[T;T⁻¹] q := by
  obtain ⟨⟨B, θ⟩, ⟨-, hθ⟩, -⟩ := D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD
  let := B
  exact ⟨ofRepG hθ.1, rfl⟩

/-- `Rep_q^fd(SL₂)` at `q = T ^ 2` with the nonzero `φ`: the double braiding of the vector
representation with itself multiplies `v₊ ⊗ v₊` by `T ^ 2`, and its twist is `-T ^ 3`, the
inverse of the ribbon element `-A⁻³` of the Temperley–Lieb category for `A = T`. -/
theorem exists_repSL2 :
    ∃ (q : ℤ[T;T⁻¹]ˣ) (B : BraidedCategory (FreeLusztigRep sl2 ℤ[T;T⁻¹] q))
      (θ : 𝟭 (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) ≅ 𝟭 _)
      (_ : letI := B; TensorCat.IsRibbon θ),
      (q : ℤ[T;T⁻¹]) = T 2 ∧
      (B.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
        (T 1 : ℤ[T;T⁻¹]) • ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
      (θ.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
        (-T 3 : ℤ[T;T⁻¹]) • LinearMap.id ∧
      (-T 3 : ℤ[T;T⁻¹]) * (-T (-3)) = 1 := by
  obtain ⟨D, hd, hs, hf, hp⟩ := RibbonDatum.exists_sl2 ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
    (Int.castAddHom (ZMod 2))
  have hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1 := by
    rw [hs]
    rfl
  have hq : (((isUnit_T (R := ℤ) 1).unit ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by
    rw [D.val_eq_T_denom hD, hd]
  have hσ : ((D.bicharacter 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := by
    rw [RibbonDatum.bicharacter, hf, mul_one, zpow_one, hD]
  have hσi : (((D.bicharacter 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hσ, ← T_add]; exact T_zero)
  obtain ⟨⟨B, θ⟩, ⟨hB, hθ⟩, -⟩ := D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD
  refine ⟨_, B, θ, hθ.1, hq, ?_, ?_, by rw [neg_mul_neg, ← T_add]; exact T_zero⟩
  · let := B
    refine (FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector_tmul D hB).2.2.2.trans ?_
    rw [hσi, hq, ← T_add]
    rfl
  · let := B
    refine (FreeLusztigRep.IsRibbonTwist.app_sl2Vector D _ hθ).trans ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hσ, T_pow, hp]
    norm_num [ZMod.val_one]

/-- `Rep_q^fd(SL₃)` at `q = T ^ 3` is a linear ribbon category. -/
theorem exists_repSL3 :
    ∃ (q : ℤ[T;T⁻¹]ˣ) (C : LinearRibbonCat.{1, 0} ℤ[T;T⁻¹]),
      (q : ℤ[T;T⁻¹]) = T 3 ∧ C.Obj = FreeLusztigRep sl3 ℤ[T;T⁻¹] q := by
  obtain ⟨D, hd, hs, -, -⟩ := RibbonDatum.exists_sl3 ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
  have hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1 := by
    rw [hs]
    rfl
  obtain ⟨C, hC⟩ := exists_repG D hD
  exact ⟨_, C, by rw [D.val_eq_T_denom hD, hd], hC⟩

end QuantumGroup

section Super

variable (k : Type u) [Field k]

/-- The two super lines, even and odd, with the Koszul braiding and the twist of its quadratic
form. -/
def superLines : LinearRibbonCat.{0, u} k where
  Obj := Pointed (superBicharacter k)
  twist := quadraticTwist (superBicharacter k)
  isRibbon := isRibbon_quadraticTwist _

/-- The braiding of two odd lines is `-1`. -/
theorem superLines_braiding_odd :
    scalar (β_ (⟨1⟩ : Pointed (superBicharacter k)) ⟨1⟩).hom = -1 := by
  rw [scalar_braiding_hom, superBicharacter, Bicharacter.ofSign_toFun]
  simp [superSign]

/-- The twist of the odd line is `-1` and the twist of the even line is `1`. -/
theorem superLines_twist :
    scalar ((superLines k).twist.hom.app (⟨1⟩ : Pointed (superBicharacter k))) = -1 ∧
      scalar ((superLines k).twist.hom.app (⟨0⟩ : Pointed (superBicharacter k))) = 1 := by
  refine ⟨?_, ?_⟩
  · change ((superBicharacter k).quadratic 1 : k) = -1
    rw [superBicharacter, Bicharacter.ofSign_quadratic]
    simp [superSign]
  · change ((superBicharacter k).quadratic 0 : k) = 1
    rw [superBicharacter, Bicharacter.ofSign_quadratic]
    simp [superSign]

end Super

section Three

/-- The pointed category of the bicharacter `2^(xy)` on `ℤ/3` over `ℤ/7`, with the twist of
its quadratic form. -/
def pointedThree : LinearRibbonCat.{0, 0} (ZMod 7) where
  Obj := Pointed bicharThree
  twist := twistThree
  isRibbon := isRibbon_quadraticTwist bicharThree

/-- The twists of the three objects are `1`, `2`, `2`. -/
theorem pointedThree_twist :
    scalar (pointedThree.twist.hom.app (⟨0⟩ : Pointed bicharThree)) = 1 ∧
      scalar (pointedThree.twist.hom.app (⟨1⟩ : Pointed bicharThree)) = 2 ∧
      scalar (pointedThree.twist.hom.app (⟨2⟩ : Pointed bicharThree)) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The braiding of the example is not symmetric: the double braiding of the object of
degree `1` with itself is `4`. -/
theorem pointedThree_double_braiding :
    scalar ((β_ (⟨1⟩ : Pointed bicharThree) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : Pointed bicharThree) ⟨1⟩).hom)
      = 4 := by
  decide

/-- On this category the trivial automorphism is not the twist of a linear ribbon category:
the braiding is not symmetric. -/
theorem not_exists_twist_eq_refl_three :
    ¬ ∃ r : RibbonStructure (Pointed bicharThree),
      (ofRibbonStructure (k := ZMod 7) (Pointed bicharThree) r).twist =
        Iso.refl (𝟭 (Pointed bicharThree)) := by
  rintro ⟨r, h⟩
  have h0 : IsRibbon (Iso.refl (𝟭 (Pointed bicharThree))) := h ▸ r.isRibbon
  have h1 : IsTwist (autOfUnits (b := bicharThree) fun _ => (1 : (ZMod 7)ˣ)) := by
    have h2 : autOfUnits (b := bicharThree) (fun _ => (1 : (ZMod 7)ˣ)) =
        Iso.refl (𝟭 (Pointed bicharThree)) := by
      ext x
      rfl
    rw [h2]
    exact h0.1
  exact absurd ((isTwist_autOfUnits_iff (b := bicharThree) _).1 h1 1 1) (by decide)

/-- The quadratic form times the character `2^x` is a balancing transformation on this
category. -/
theorem isTwist_charTwistThree : IsTwist charTwistThree :=
  (isTwist_autOfUnits_iff _).2 (by decide)

/-- The quadratic form times the character `2^x` is not the twist of a linear ribbon category:
it does not commute with duals. -/
theorem not_exists_twist_eq_charTwistThree :
    ¬ ∃ r : RibbonStructure (Pointed bicharThree),
      (ofRibbonStructure (k := ZMod 7) (Pointed bicharThree) r).twist = charTwistThree := by
  rintro ⟨r, h⟩
  have h1 : IsRibbon charTwistThree := h ▸ r.isRibbon
  rw [charTwistThree, isRibbon_autOfUnits_iff] at h1
  exact absurd (h1.2 1) (by decide)

end Three

end LinearRibbonCat

end TensorCat
