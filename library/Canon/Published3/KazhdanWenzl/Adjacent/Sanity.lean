/-
Tests for endomorphisms on neighbouring factors and the relation of Kazhdan and Wenzl.
-/
import Canon.BraidRep.AtPair
import Canon.Lemmas.Links3.KazhdanWenzl.TensorPower
import Canon.Published3.KazhdanWenzl.Adjacent
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for endomorphisms on neighbouring factors

The positions of the factors in the category of sets, the generators of the braid group for the
braiding, and the relation of Kazhdan and Wenzl: it holds for the antisymmetriser of any symmetric
category and fails for a decomposable idempotent.
-/

namespace Published3.KazhdanWenzl.AdjacentSanity

open CategoryTheory MonoidalCategory BraidRep

open scoped TensorProduct

universe w v u

/-- On the third power of a set, at the first position the first two entries change. -/
theorem apply_zero (a : ℕ × ℕ → ℕ × ℕ) (x y z : ℕ) :
    let f : tensorPow (C := Type) ℕ 3 ⟶ tensorPow ℕ 3 := adjacent (C := Type) (X := ℕ) (↾a) 3 0
    f (x, y, z, PUnit.unit) = ((a (x, y)).1, (a (x, y)).2, z, PUnit.unit) :=
  rfl

/-- At the second position the last two entries change. -/
theorem apply_one (a : ℕ × ℕ → ℕ × ℕ) (x y z : ℕ) :
    let f : tensorPow (C := Type) ℕ 3 ⟶ tensorPow ℕ 3 := adjacent (C := Type) (X := ℕ) (↾a) 3 1
    f (x, y, z, PUnit.unit) = (x, (a (y, z)).1, (a (y, z)).2, PUnit.unit) :=
  rfl

/-- For an automorphism of `X ⊗ X` this is the automorphism `BraidRep.atPair` of the power. -/
theorem atPair {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (J : X ⊗ X ≅ X ⊗ X) :
    ∀ (n : ℕ) (i : Fin n), adjacent J.hom (n + 1) i = (BraidRep.atPair J n i).hom := by
  intro n
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (X ◁ ·) (ih i)

/-- For modules this is the operator on two neighbouring factors of Mathlib's tensor power. -/
theorem adjacentOperator {R : Type u} [CommRing R] (V : ModuleCat.{u} R) (a : V ⊗ V ⟶ V ⊗ V)
    (n : ℕ) : ∃ e : (tensorPow V n : ModuleCat.{u} R) ≃ₗ[R] ⨂[R]^n V, ∀ (i : Fin (n - 1)) t,
      e ((adjacent a n i).hom t) = TensorPower.adjacentOperator R V n i a.hom (e t) :=
  ⟨powEquiv V n, powEquiv_adjacent V a n⟩

/-- For the braiding these are the generators of the action of the braid group. -/
theorem braiding {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (X : C) :
    ∀ (n : ℕ) (i : Fin n), adjacent (β_ X X).hom (n + 1) i =
      (rep X (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)).hom := by
  have h : ∀ (n : ℕ) (i : Fin n), adjacent (β_ X X).hom (n + 1) i = (gen X n i).hom := by
    intro n
    induction n with
    | zero => exact fun i => i.elim0
    | succ n ih =>
      intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg (X ◁ ·) (ih i)
  intro n i
  rw [h]
  exact congrArg Iso.hom
    (Braid.BraidGroup.lift_σ (n := n + 1) (gen X n) (gen_comm X n) (gen_braid X n) i).symm

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a symmetric category the antisymmetriser `(1 - β) / 2` satisfies the relation with
`γ = 1 / 4`. -/
theorem antisymmetriser [SymmetricCategory C] (h2 : (2 : k) ≠ 0) (X : C) :
    BraidRelation (4⁻¹ : k) ((2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom)) := by
  have h₁ : onFirst ((2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom)) X =
      (2⁻¹ : k) • (𝟙 (X ⊗ X ⊗ X) - onFirst (β_ X X).hom X) := by
    rw [onFirst, onFirst, sub_eq_add_neg, ← neg_one_smul k, MonoidalLinear.smul_whiskerRight,
      MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
    module
  have h₂ : X ◁ ((2⁻¹ : k) • (𝟙 (X ⊗ X) - (β_ X X).hom)) =
      (2⁻¹ : k) • (𝟙 (X ⊗ X ⊗ X) - X ◁ (β_ X X).hom) := by
    rw [sub_eq_add_neg, ← neg_one_smul k, MonoidalLinear.whiskerLeft_smul,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
    module
  have h₃ : onFirst (β_ X X).hom X ≫ onFirst (β_ X X).hom X = 𝟙 _ := by
    simp [onFirst, ← comp_whiskerRight_assoc]
  have h₄ : X ◁ (β_ X X).hom ≫ X ◁ (β_ X X).hom = 𝟙 _ := by
    simp [← whiskerLeft_comp]
  have h₅ : onFirst (β_ X X).hom X ≫ X ◁ (β_ X X).hom ≫ onFirst (β_ X X).hom X =
      X ◁ (β_ X X).hom ≫ onFirst (β_ X X).hom X ≫ X ◁ (β_ X X).hom := by
    simpa [onFirst] using BraidedCategory.yang_baxter X X X
  rw [BraidRelation, h₁, h₂]
  generalize onFirst (β_ X X).hom X = A at *
  generalize X ◁ (β_ X X).hom = B at *
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id, h₃, h₄, h₅]
  have h4 : (4 : k) ≠ 0 := by
    have := mul_ne_zero h2 h2
    norm_num at this
    exact this
  match_scalars <;> field_simp <;> norm_num

end Linear

/-- The projection of `ℚ²` to a coordinate axis. -/
def axis (i : Fin 2) : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) :=
  ModuleCat.ofHom (LinearMap.single ℚ (fun _ => ℚ) i ∘ₗ LinearMap.proj i)

/-- The value of the projection on a standard basis vector. -/
theorem axis_single (i j : Fin 2) :
    (axis i).hom (Pi.single j 1) = if i = j then Pi.single j (1 : ℚ) else 0 := by
  by_cases h : i = j
  · subst h
    simp [axis]
  · simp [axis, h]

/-- The idempotent `p₀ ⊗ p₁` of `ℚ² ⊗ ℚ²` does not satisfy the relation for any `γ ≠ 0`. -/
theorem not_decomposable (γ : ℚ) (hγ : γ ≠ 0) :
    (axis 0 ⊗ₘ axis 1) ≫ (axis 0 ⊗ₘ axis 1) = axis 0 ⊗ₘ axis 1 ∧
      ¬ BraidRelation γ (axis 0 ⊗ₘ axis 1) := by
  refine ⟨?_, fun h => ?_⟩
  · have h : ∀ i, axis i ≫ axis i = axis i := fun i => by
      ext
      simp [axis]
    rw [tensorHom_comp_tensorHom, h, h]
  · let v : (ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) ⊗
        ModuleCat.of ℚ (Fin 2 → ℚ) : ModuleCat ℚ) :=
      TensorProduct.tmul ℚ (Pi.single 0 1 : Fin 2 → ℚ)
        (TensorProduct.tmul ℚ (Pi.single 1 1 : Fin 2 → ℚ) (Pi.single 0 1 : Fin 2 → ℚ))
    have h₁ : (onFirst (axis 0 ⊗ₘ axis 1) (ModuleCat.of ℚ (Fin 2 → ℚ))).hom v = v := by
      change TensorProduct.assoc ℚ _ _ _ (TensorProduct.tmul ℚ (TensorProduct.tmul ℚ
        ((axis 0).hom (Pi.single 0 1)) ((axis 1).hom (Pi.single 1 1)))
        (Pi.single 0 1 : Fin 2 → ℚ)) = v
      rw [axis_single, axis_single, if_pos rfl, if_pos rfl]
      rfl
    have h₂ : (ModuleCat.of ℚ (Fin 2 → ℚ) ◁ (axis 0 ⊗ₘ axis 1)).hom v = 0 := by
      change TensorProduct.tmul ℚ (Pi.single 0 1 : Fin 2 → ℚ) (TensorProduct.tmul ℚ
        ((axis 0).hom (Pi.single 1 1)) ((axis 1).hom (Pi.single 0 1))) = 0
      rw [axis_single, if_neg (by decide), TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    have hv : v ≠ 0 := by
      have := ((Pi.basisFun ℚ (Fin 2)).tensorProduct
        ((Pi.basisFun ℚ (Fin 2)).tensorProduct (Pi.basisFun ℚ (Fin 2)))).ne_zero (0, 1, 0)
      rwa [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
        Pi.basisFun_apply, Pi.basisFun_apply] at this
    have h₃ := congrArg (fun f => f.hom v) h
    simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, h₁, h₂, map_zero, smul_zero, sub_zero,
      zero_sub, neg_eq_zero] at h₃
    exact (smul_ne_zero hγ hv) h₃

end Published3.KazhdanWenzl.AdjacentSanity
