import Canon.TensorCat.QuantumTraceOfDuals
import Canon.TensorCat.GlobalDim
import Canon.CategoryTheory.Monoidal.Rigid.QuantumTrace
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.SquaredNorm.Rescale
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.LeftDualLoop
import Canon.Lemmas.TensorCat.RepDihedral
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecTrace
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for quantum traces and squared norms from chosen duals

* The quantum trace: the endomorphism of the unit object is recovered from the scalar; the
  trace is linear in the morphism; it is not intrinsic to the morphism, for multiplying the
  evaluation of the first pairing, or the coevaluation of the second, by a nonzero scalar `c`
  multiplies every quantum trace by `c`; with the right duals of a right rigid category it is
  the quantum trace `CategoryTheory.quantumTrace` of a morphism to the double dual; in the
  category of vector spaces the quantum trace of an endomorphism `f` of `V`, for the dual
  space as left dual of `V` and `V` as left dual of the dual space, is the trace of `f`.
* The transpose: its quantum trace is the loop in which the morphism has crossed to the other
  side, and for the left duals of Mathlib it is `leftAdjointMate`.
* The squared norm: the third pairing does not matter; with the duals made from an isomorphism
  `ψ : X ≅ Xᘁᘁ` it is the scalar `TensorCat.squaredNormOf` of Drinfeld, Gelaki, Nikshych and
  Ostrik; over an algebraically closed field it is `TensorCat.squaredNorm` whatever the
  pairings and the isomorphism, so it is the same for all choices and for isomorphic objects;
  a line has squared norm `1`, a simple representation of a finite group the square of its
  dimension, the plane of the dihedral group of order six `4`. On a plane of vector spaces,
  which is not simple, the product of the two traces depends on the isomorphism.
-/

namespace TensorCat

namespace QuantumTraceOfDualsSanity

universe w v u

open CategoryTheory MonoidalCategory Module

/-! ### The quantum trace -/

section QuantumTrace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The scalar is the quantum trace as an endomorphism of the unit object: that endomorphism
is the multiple of the identity by the scalar. -/
theorem quantumTraceOfDuals_smul_id {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (a : x₂ ⟶ x) :
    quantumTraceOfDuals k p₁ p₂ a • 𝟙 (𝟙_ C) = p₂.coevaluation' ≫ a ▷ x₁ ≫ p₁.evaluation' :=
  endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) _

/-- The quantum trace is the only scalar whose multiple of the identity of the unit object is
the loop `𝟙 ⟶ x₂ ⊗ x₁ ⟶ x ⊗ x₁ ⟶ 𝟙`. -/
theorem quantumTraceOfDuals_eq_iff {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (a : x₂ ⟶ x) (c : k) :
    quantumTraceOfDuals k p₁ p₂ a = c ↔
      p₂.coevaluation' ≫ a ▷ x₁ ≫ p₁.evaluation' = c • 𝟙 (𝟙_ C) := by
  have h1 := IsTensor.unit_end (k := k) (C := C)
  constructor
  · rintro rfl
    exact (quantumTraceOfDuals_smul_id k p₁ p₂ a).symm
  · intro h
    unfold quantumTraceOfDuals
    rw [h]
    exact endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap h1) c

/-- The quantum trace is linear in the morphism. -/
theorem quantumTraceOfDuals_smul_add {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (c : k) (a b : x₂ ⟶ x) :
    quantumTraceOfDuals k p₁ p₂ (c • a + b) =
      c * quantumTraceOfDuals k p₁ p₂ a + quantumTraceOfDuals k p₁ p₂ b := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 := IsTensor.unit_end (k := k) (C := C)
  unfold quantumTraceOfDuals
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    endScalar_add h1, endScalar_smul h1]

/-- The quantum trace of the zero morphism is `0`. -/
theorem quantumTraceOfDuals_zero {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) : quantumTraceOfDuals k p₁ p₂ (0 : x₂ ⟶ x) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  unfold quantumTraceOfDuals
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  exact endScalar_zero k _

/-- A second pairing of `x₁` with `x` whose evaluation is `c` times the first one multiplies
every quantum trace by `c`. -/
theorem quantumTraceOfDuals_of_evaluation_eq_smul {x x₁ x₂ : C} (p₁ p₁' : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (c : k) (h : p₁'.evaluation' = c • p₁.evaluation')
    (a : x₂ ⟶ x) : quantumTraceOfDuals k p₁' p₂ a = c * quantumTraceOfDuals k p₁ p₂ a := by
  have h1 := IsTensor.unit_end (k := k) (C := C)
  unfold quantumTraceOfDuals
  rw [h, Linear.comp_smul, Linear.comp_smul, endScalar_smul h1]

/-- The quantum trace is not intrinsic to the morphism. For every nonzero scalar `c` the left
dual `x₁` of `x` has another pairing, with evaluation `c` times the given one, for which all
quantum traces are `c` times what they were. -/
theorem exists_exactPairing_quantumTraceOfDuals_eq_mul {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (c : k) (hc : c ≠ 0) :
    ∃ p₁' : ExactPairing x₁ x, p₁'.evaluation' = c • p₁.evaluation' ∧
      ∀ a : x₂ ⟶ x, quantumTraceOfDuals k p₁' p₂ a = c * quantumTraceOfDuals k p₁ p₂ a := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact ⟨@SquaredNorm.rescale k _ C _ _ _ _ _ _ c hc x₁ x p₁, rfl, fun a =>
    quantumTraceOfDuals_of_evaluation_eq_smul k p₁ _ p₂ c rfl a⟩

/-- The same for the coevaluation of the second pairing: for every nonzero scalar `c` the left
dual `x₂` of `x₁` has another pairing, with coevaluation `c` times the given one, for which all
quantum traces are `c` times what they were. -/
theorem exists_exactPairing_quantumTraceOfDuals_eq_mul' {x x₁ x₂ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (c : k) (hc : c ≠ 0) :
    ∃ p₂' : ExactPairing x₂ x₁, p₂'.coevaluation' = c • p₂.coevaluation' ∧
      ∀ a : x₂ ⟶ x, quantumTraceOfDuals k p₁ p₂' a = c * quantumTraceOfDuals k p₁ p₂ a := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 := IsTensor.unit_end (k := k) (C := C)
  refine ⟨@SquaredNorm.rescale k _ C _ _ _ _ _ _ c⁻¹ (inv_ne_zero hc) x₂ x₁ p₂, ?_, fun a => ?_⟩
  · change (c⁻¹)⁻¹ • p₂.coevaluation' = _
    rw [inv_inv]
  · unfold quantumTraceOfDuals
    change endScalar k (((c⁻¹)⁻¹ • p₂.coevaluation') ≫ _) = _
    rw [inv_inv, Linear.smul_comp, endScalar_smul h1]

/-- With the right duals of a right rigid category, `X` is a left dual of `Xᘁ` and `Xᘁ` is a
left dual of `Xᘁᘁ`, and the quantum trace of a morphism `a : X ⟶ Xᘁᘁ` relative to them is the
scalar of the quantum trace `CategoryTheory.quantumTrace a`. -/
theorem quantumTraceOfDuals_rightDual [RightRigidCategory C] {X : C}
    (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceOfDuals k (inferInstance : ExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C))
        (inferInstance : ExactPairing X (Xᘁ : C)) a =
      endScalar k (CategoryTheory.quantumTrace a) :=
  rfl

/-- In a right rigid category an isomorphism `ψ : X ≅ Xᘁᘁ` makes `Xᘁ` a left dual of `X`, and
`X` is a left dual of `Xᘁ`. Relative to these, the quantum trace of an endomorphism `f` of `X`
is the scalar of the quantum trace of `f ≫ ψ`. -/
theorem quantumTraceOfDuals_exactPairingCongrRight [RightRigidCategory C] {X : C}
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (f : X ⟶ X) :
    quantumTraceOfDuals k (exactPairingCongrRight ψ : ExactPairing (Xᘁ : C) X)
        (inferInstance : ExactPairing X (Xᘁ : C)) f =
      endScalar k (CategoryTheory.quantumTrace (f ≫ ψ.hom)) := by
  unfold quantumTraceOfDuals CategoryTheory.quantumTrace
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- The quantum trace of a transpose: for `f : x ⟶ x₂`, the transpose `x₃ ⟶ x₁` of `f` has
the quantum trace, relative to `x₂` and `x₃`, that is the scalar of the loop
`𝟙 ⟶ x₁ ⊗ x ⟶ x₁ ⊗ x₂ ⟶ 𝟙` with `f` on the right factor: the morphism has crossed from one
side of the loop to the other, and the third pairing has dropped out. -/
theorem quantumTraceOfDuals_transposeOfDuals {x x₁ x₂ x₃ : C} (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (p₃ : ExactPairing x₃ x₂) (f : x ⟶ x₂) :
    quantumTraceOfDuals k p₂ p₃ (transposeOfDuals p₁ p₃ f) =
      endScalar k (p₁.coevaluation' ≫ x₁ ◁ f ≫ p₂.evaluation') := by
  have key : p₃.coevaluation' ≫ transposeOfDuals p₁ p₃ f ▷ x₂ = p₁.coevaluation' ≫ x₁ ◁ f :=
    coevaluation_comp_transpose_whiskerRight p₁ p₃ f
  unfold quantumTraceOfDuals
  rw [← Category.assoc, key, Category.assoc]

/-- For the left duals `ᘁx` of a left rigid category the transpose is Mathlib's
`leftAdjointMate`: the two have the same quantum traces. -/
theorem quantumTraceOfDuals_transposeOfDuals_leftDual [LeftRigidCategory C] {x y z z' : C}
    (p₁ : ExactPairing z (ᘁx)) (p₂ : ExactPairing z' z) (f : x ⟶ y) (g : z' ⟶ (ᘁy)) :
    quantumTraceOfDuals k p₁ p₂
        (g ≫ transposeOfDuals (inferInstance : ExactPairing (ᘁx) x)
          (inferInstance : ExactPairing (ᘁy) y) f) =
      quantumTraceOfDuals k p₁ p₂ (g ≫ (ᘁf)) :=
  rfl

end QuantumTrace

/-! ### The squared norm -/

section SquaredNorm

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The squared norm without the transpose and without the third pairing: it is the product of
the scalars of the loop `𝟙 ⟶ x₂ ⊗ x₁ ⟶ x ⊗ x₁ ⟶ 𝟙` made with `a` and of the loop
`𝟙 ⟶ x₁ ⊗ x ⟶ x₁ ⊗ x₂ ⟶ 𝟙` made with the inverse of `a`. -/
theorem squaredNormOfDuals_eq_mul {x x₁ x₂ x₃ : C} [Simple x] (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (p₃ : ExactPairing x₃ x₂) (a : x₂ ≅ x) :
    squaredNormOfDuals k p₁ p₂ p₃ a =
      endScalar k (p₂.coevaluation' ≫ a.hom ▷ x₁ ≫ p₁.evaluation') *
        endScalar k (p₁.coevaluation' ≫ x₁ ◁ a.inv ≫ p₂.evaluation') := by
  unfold squaredNormOfDuals
  rw [quantumTraceOfDuals_transposeOfDuals]
  rfl

/-- The third left dual and its pairing do not matter, over any field. -/
theorem squaredNormOfDuals_eq_of_third {x x₁ x₂ x₃ x₃' : C} [Simple x] (p₁ : ExactPairing x₁ x)
    (p₂ : ExactPairing x₂ x₁) (p₃ : ExactPairing x₃ x₂) (p₃' : ExactPairing x₃' x₂)
    (a : x₂ ≅ x) : squaredNormOfDuals k p₁ p₂ p₃ a = squaredNormOfDuals k p₁ p₂ p₃' a := by
  rw [squaredNormOfDuals_eq_mul, squaredNormOfDuals_eq_mul]

/-- The link with the scalar `d₊ d₋` of Drinfeld, Gelaki, Nikshych and Ostrik, over any field.
In a right rigid fusion category an isomorphism `ψ : X ≅ Xᘁᘁ` makes `Xᘁ` a left dual of `X`,
and `X` is a left dual of `Xᘁ`. With these duals and an automorphism `e` of `X`, the squared
norm is `TensorCat.squaredNormOf` of the isomorphism `e ≫ ψ`. -/
theorem squaredNormOfDuals_exactPairingCongrRight [RightRigidCategory C] {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (e : X ≅ X) :
    squaredNormOfDuals k (exactPairingCongrRight ψ : ExactPairing (Xᘁ : C) X)
        (inferInstance : ExactPairing X (Xᘁ : C))
        (exactPairingCongrRight ψ : ExactPairing (Xᘁ : C) X) e =
      squaredNormOf k (e ≪≫ ψ) := by
  rw [squaredNormOfDuals_eq_mul]
  unfold squaredNormOf
  congr 2
  · rw [Iso.trans_hom, comp_whiskerRight, Category.assoc]
    rfl
  · rw [Iso.trans_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv) ≫ (Xᘁ : C) ◁ e.inv ≫
      ε_ X (Xᘁ : C) = _
    rw [Category.assoc]

/-- The link with `TensorCat.squaredNorm`: in a fusion category over an algebraically closed
field, with any right duals, the squared norm computed with any left dual, double left dual,
triple left dual and isomorphism is the squared norm of the object. -/
theorem squaredNormOfDuals_eq_squaredNorm [IsAlgClosed k] [RightRigidCategory C]
    {x x₁ x₂ x₃ : C} [Simple x] (p₁ : ExactPairing x₁ x) (p₂ : ExactPairing x₂ x₁)
    (p₃ : ExactPairing x₃ x₂) (a : x₂ ≅ x) :
    squaredNormOfDuals k p₁ p₂ p₃ a = squaredNorm k x := by
  have h1 := IsTensor.unit_end (k := k) (C := C)
  let q : ExactPairing x x₁ := @exactPairingCongrLeft C _ _ x x₂ x₁ p₂ a.symm
  have hR : @Pivotal.rightTrace C _ _ x x₁ q p₁ (𝟙 x) =
      endScalar k (p₂.coevaluation' ≫ a.hom ▷ x₁ ≫ p₁.evaluation') • 𝟙 (𝟙_ C) := by
    rw [endScalar_smul_id_eq h1]
    unfold Pivotal.rightTrace
    rw [id_whiskerRight, Category.id_comp]
    change (p₂.coevaluation' ≫ a.hom ▷ x₁) ≫ p₁.evaluation' = _
    rw [Category.assoc]
  have hL : @Pivotal.leftTrace C _ _ x x₁ q p₁ (𝟙 x) =
      endScalar k (p₁.coevaluation' ≫ x₁ ◁ a.inv ≫ p₂.evaluation') • 𝟙 (𝟙_ C) := by
    rw [endScalar_smul_id_eq h1]
    unfold Pivotal.leftTrace
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  rw [squaredNormOfDuals_eq_mul,
    @squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ _ _ x _ x₁ q p₁ _ _ hL hR, mul_comm]

/-- The choices do not matter, and isomorphic simple objects have the same squared norm: in a
fusion category over an algebraically closed field, for isomorphic simple objects `x` and `y`,
any left duals of the two and any isomorphisms give the same scalar. -/
theorem squaredNormOfDuals_eq_of_iso [IsAlgClosed k] {x x₁ x₂ x₃ y y₁ y₂ y₃ : C} [Simple x]
    [Simple y] (e : x ≅ y) (p₁ : ExactPairing x₁ x) (p₂ : ExactPairing x₂ x₁)
    (p₃ : ExactPairing x₃ x₂) (a : x₂ ≅ x) (q₁ : ExactPairing y₁ y) (q₂ : ExactPairing y₂ y₁)
    (q₃ : ExactPairing y₃ y₂) (b : y₂ ≅ y) :
    squaredNormOfDuals k p₁ p₂ p₃ a = squaredNormOfDuals k q₁ q₂ q₃ b := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  let _ : RightRigidCategory C := R.toRightRigidCategory
  rw [squaredNormOfDuals_eq_squaredNorm, squaredNormOfDuals_eq_squaredNorm]
  exact squaredNorm_eq_of_iso k e

/-- The unit object of a fusion category over an algebraically closed field has squared norm
`1`, for any left duals and any isomorphism. -/
theorem squaredNormOfDuals_unit [IsAlgClosed k] [Simple (𝟙_ C)] {x₁ x₂ x₃ : C}
    (p₁ : ExactPairing x₁ (𝟙_ C)) (p₂ : ExactPairing x₂ x₁) (p₃ : ExactPairing x₃ x₂)
    (a : x₂ ≅ 𝟙_ C) : squaredNormOfDuals k p₁ p₂ p₃ a = 1 := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  let _ : RightRigidCategory C := R.toRightRigidCategory
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k (𝟙_ C)
  rw [squaredNormOfDuals_eq_squaredNorm, squaredNorm_eq_squaredNormOf k _ ψ, squaredNormOf_eq]
  exact endScalar_quantumTrace_mul_eq_one_of_iso_tensorUnit k (Iso.refl _) ψ

end SquaredNorm

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion fgModuleCat_simple_field

/-- Vector spaces. The canonical isomorphism of a finite-dimensional vector space `V` with its
double dual makes the dual space `Vᘁ` a left dual of `V`, and `V` is a left dual of `Vᘁ`.
Relative to these, the quantum trace of an endomorphism `f` of `V` is the trace of `f`. -/
theorem quantumTraceOfDuals_fgModuleCat (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    quantumTraceOfDuals K
        (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
        (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)) f =
      LinearMap.trace K V f.hom.hom :=
  fgModuleCat_endScalar_loop_exactPairingCongrRight K V f

/-- With the same duals, the quantum trace of the identity of a vector space is its
dimension. -/
theorem quantumTraceOfDuals_fgModuleCat_id (V : FGModuleCat.{u} K) :
    quantumTraceOfDuals K
        (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
        (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)) (𝟙 V) =
      (finrank K V : K) := by
  rw [quantumTraceOfDuals_fgModuleCat]
  exact LinearMap.trace_id K V

/-- The identity of the rational plane has quantum trace `2`, for the dual plane as left dual
of the plane and the plane as left dual of the dual plane. -/
theorem quantumTraceOfDuals_fgModuleCat_plane :
    quantumTraceOfDuals ℚ
        (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
          ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
            (FGModuleCat.of ℚ (ℚ × ℚ)))
        (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
          ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ))
        (𝟙 (FGModuleCat.of ℚ (ℚ × ℚ))) = 2 := by
  rw [quantumTraceOfDuals_fgModuleCat_id]
  change ((finrank ℚ (ℚ × ℚ) : ℕ) : ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]
  norm_num

/-- The loop is closed by the evaluation of the left dual of `x`: on the rational plane, every
pairing of the dual plane with the plane whose evaluation is `3` times that of the pairing
above gives the identity the quantum trace `6`. Its coevaluation, which is then `1 / 3` of the
coevaluation above, does not enter. -/
theorem quantumTraceOfDuals_fgModuleCat_plane_of_evaluation_eq_smul
    (p : ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
      (FGModuleCat.of ℚ (ℚ × ℚ)))
    (h : p.evaluation' = (3 : ℚ) •
      (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
        ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
          (FGModuleCat.of ℚ (ℚ × ℚ))).evaluation') :
    quantumTraceOfDuals ℚ p
        (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
          ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ))
        (𝟙 (FGModuleCat.of ℚ (ℚ × ℚ))) = 6 := by
  rw [quantumTraceOfDuals_of_evaluation_eq_smul ℚ _ p _ 3 h,
    quantumTraceOfDuals_fgModuleCat_plane]
  norm_num

/-- A line of vector spaces over any field has squared norm `1`, for the dual line as left
dual and every automorphism of the line. -/
theorem squaredNormOfDuals_fgModuleCat (V : FGModuleCat.{u} K) [Simple V] (e : V ≅ V) :
    squaredNormOfDuals K
        (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
        (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K))
        (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V) e = 1 := by
  rw [squaredNormOfDuals_exactPairingCongrRight, squaredNormOf_eq]
  exact fgModuleCat_endScalar_quantumTrace_mul_of_finrank_eq_one K V
    (fgModuleCat_finrank_eq_one_of_simple V) _

/-- The rational line, with multiplication by `2` as the isomorphism: the two quantum traces
are `2` and `1 / 2`, and the squared norm is `1`. -/
theorem squaredNormOfDuals_fgModuleCat_line :
    squaredNormOfDuals ℚ
        (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ ℚ)) :
          ExactPairing ((FGModuleCat.of ℚ ℚ)ᘁ : FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ ℚ))
        (inferInstance : ExactPairing (FGModuleCat.of ℚ ℚ)
          ((FGModuleCat.of ℚ ℚ)ᘁ : FGModuleCat.{0} ℚ))
        (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ ℚ)) :
          ExactPairing ((FGModuleCat.of ℚ ℚ)ᘁ : FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ ℚ))
        (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toFGModuleCatIso = 1 :=
  squaredNormOfDuals_fgModuleCat ℚ _ _

/-- For a vector space `V` that need not be a line and an automorphism `e` of `V`, the product
of the two quantum traces of the squared norm, the first of `e` and the second of the transpose
of the inverse of `e`, is `tr e · tr e⁻¹`. -/
theorem quantumTraceOfDuals_mul_fgModuleCat (V : FGModuleCat.{u} K) (e : V ≅ V) :
    quantumTraceOfDuals K
          (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
            ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
          (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)) e.hom *
        quantumTraceOfDuals K (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K))
          (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
            ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
          (transposeOfDuals
            (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
              ExactPairing (Vᘁ : FGModuleCat.{u} K) V)
            (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
              ExactPairing (Vᘁ : FGModuleCat.{u} K) V) e.inv) =
      LinearMap.trace K V e.hom.hom.hom * LinearMap.trace K V e.inv.hom.hom := by
  rw [quantumTraceOfDuals_fgModuleCat, quantumTraceOfDuals_transposeOfDuals,
    fgModuleCat_endScalar_loop_exactPairingCongrRight']

/-- Why the squared norm is defined for simple objects: on the plane of rational vector
spaces, which is not simple, the product of the two quantum traces depends on the isomorphism.
It is `2 · 2 = 4` for the identity and `3 · (3 / 2)` for the automorphism `(s, t) ↦ (s, 2 t)`. -/
theorem exists_quantumTraceOfDuals_mul_fgModuleCat_ne :
    ∃ e e' : FGModuleCat.of ℚ (ℚ × ℚ) ≅ FGModuleCat.of ℚ (ℚ × ℚ),
      quantumTraceOfDuals ℚ
            (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
              ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                (FGModuleCat.of ℚ (ℚ × ℚ)))
            (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
              ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)) e.hom *
          quantumTraceOfDuals ℚ
            (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
              ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ))
            (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
              ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                (FGModuleCat.of ℚ (ℚ × ℚ)))
            (transposeOfDuals
              (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
                ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                  (FGModuleCat.of ℚ (ℚ × ℚ)))
              (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
                ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                  (FGModuleCat.of ℚ (ℚ × ℚ))) e.inv) ≠
        quantumTraceOfDuals ℚ
            (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
              ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                (FGModuleCat.of ℚ (ℚ × ℚ)))
            (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
              ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)) e'.hom *
          quantumTraceOfDuals ℚ
            (inferInstance : ExactPairing (FGModuleCat.of ℚ (ℚ × ℚ))
              ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ))
            (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
              ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                (FGModuleCat.of ℚ (ℚ × ℚ)))
            (transposeOfDuals
              (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
                ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                  (FGModuleCat.of ℚ (ℚ × ℚ)))
              (exactPairingCongrRight (fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ (ℚ × ℚ))) :
                ExactPairing ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ : FGModuleCat.{0} ℚ)
                  (FGModuleCat.of ℚ (ℚ × ℚ))) e'.inv) := by
  refine ⟨Iso.refl _, ((LinearEquiv.refl ℚ ℚ).prodCongr
    (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero)).toFGModuleCatIso, ?_⟩
  rw [quantumTraceOfDuals_mul_fgModuleCat, quantumTraceOfDuals_mul_fgModuleCat]
  have h1 : LinearMap.trace ℚ (ℚ × ℚ) LinearMap.id = 2 := by
    rw [LinearMap.trace_id, Module.finrank_prod, Module.finrank_self]
    norm_num
  have h2 : LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).toLinearMap.prodMap
      (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toLinearMap) = 3 := by
    rw [LinearMap.trace_prodMap', trace_smulOfNeZero]
    change LinearMap.trace ℚ ℚ LinearMap.id + 2 = 3
    rw [LinearMap.trace_id, Module.finrank_self]
    norm_num
  have h3 : LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).symm.toLinearMap.prodMap
      (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).symm.toLinearMap) = 3 / 2 := by
    rw [LinearMap.trace_prodMap', trace_smulOfNeZero_symm]
    change LinearMap.trace ℚ ℚ LinearMap.id + 2⁻¹ = 3 / 2
    rw [LinearMap.trace_id, Module.finrank_self]
    norm_num
  change LinearMap.trace ℚ (ℚ × ℚ) LinearMap.id * LinearMap.trace ℚ (ℚ × ℚ) LinearMap.id ≠
    LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).toLinearMap.prodMap
      (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toLinearMap) *
    LinearMap.trace ℚ (ℚ × ℚ) ((LinearEquiv.refl ℚ ℚ).symm.toLinearMap.prodMap
      (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).symm.toLinearMap)
  rw [h1, h2, h3]
  norm_num

end Vec

/-! ### Representations of finite groups -/

section FiniteGroup

variable (k : Type u) [Field k] [IsAlgClosed k] (G : Type u) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

attribute [local instance] fdRep_isFusion

/-- A simple representation of a finite group, over an algebraically closed field in which the
order of the group is not zero, has squared norm the square of its dimension, for any left
dual, double left dual and triple left dual and any isomorphism. -/
theorem squaredNormOfDuals_fdRep (X : FDRep k G) [Simple X] {X₁ X₂ X₃ : FDRep k G}
    (p₁ : ExactPairing X₁ X) (p₂ : ExactPairing X₂ X₁) (p₃ : ExactPairing X₃ X₂)
    (a : X₂ ≅ X) : squaredNormOfDuals k p₁ p₂ p₃ a = (finrank k X : k) ^ 2 := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNormOfDuals_eq_squaredNorm, squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq]
  exact fdRep_endScalar_quantumTrace_mul k G X ψ

end FiniteGroup

section Dihedral

attribute [local instance] fdRep_isFusion dihedralThreeRep_simple

/-- The plane of the dihedral group of order six, a simple complex representation of dimension
`2`, has squared norm `4` for any left duals and any isomorphism. -/
theorem squaredNormOfDuals_dihedralThreeRep {X₁ X₂ X₃ : FDRep ℂ (DihedralGroup 3)}
    (p₁ : ExactPairing X₁ (FDRep.of dihedralThreeRep)) (p₂ : ExactPairing X₂ X₁)
    (p₃ : ExactPairing X₃ X₂) (a : X₂ ≅ FDRep.of dihedralThreeRep) :
    squaredNormOfDuals ℂ p₁ p₂ p₃ a = 4 := by
  rw [squaredNormOfDuals_fdRep, dihedralThreeRep_finrank]
  norm_num

end Dihedral

end QuantumTraceOfDualsSanity

end TensorCat
