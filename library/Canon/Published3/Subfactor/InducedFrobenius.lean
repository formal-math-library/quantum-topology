import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Links3.Subfactor.FrobeniusSystem
import Canon.Lemmas.Links3.Subfactor.InducedBimodule

/-!
# The Frobenius object `A ⊗_N A` of a Frobenius extension

Let `A` be an algebra with a subalgebra `N` and a Frobenius system, that is, a map `E : A → N` of
`N`-`N`-bimodules with finite families `x`, `y` which are dual under `E`.  Then the bimodule
`A ⊗_N A` over `A` is a Frobenius object of the tensor category of `A`-`A`-bimodules.  For a
subfactor `N ⊆ A` of finite index with its conditional expectation `E` this is the Q-system of the
subfactor in this category, and `A ⊗_N A` with its product is the basic construction.

## Main definition

* `Published3.inducedFrobenius F`: the Frobenius object `A ⊗_N A`.
-/

open CategoryTheory MonoidalCategory MulOpposite

open _root_.Subfactor Published2 Published3.inducedBimodule

open scoped TensorProduct ModuleCat.Algebra

universe w u

namespace Published3

noncomputable section

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The product `[x ⊗ y] ↦ x * y`, from `A ⊗_N A` to the unit bimodule `A`. -/
def inducedCounit (N : Subalgebra k A) : inducedBimodule N ⟶ 𝟙_ (BimodCatB k A) :=
  desc (fun x y => regularBimod.equiv k A (x * y)) (fun x x' y => by rw [add_mul, map_add])
    (fun x y y' => by rw [mul_add, map_add]) (fun x n y => by rw [mul_assoc])
    (fun a b x y => by
      rw [regularBimod.smul_equiv, unop_op, mul_assoc a, ← mul_assoc x, mul_assoc a])

/-- The map `[x ⊗ y] ↦ [x ⊗ 1] ⊗ [1 ⊗ y]`, from `A ⊗_N A` to its square over `A`. -/
def inducedComul (N : Subalgebra k A) :
    inducedBimodule N ⟶ inducedBimodule N ⊗ inducedBimodule N :=
  desc (fun x y => tmul₂ (tmul N x 1) (tmul N 1 y))
    (fun x x' y => by rw [add_tmul, add_tmul₂]) (fun x y y' => by rw [tmul_add, tmul₂_add])
    (fun x n y => by rw [mul_tmul, mul_one, tmul₂_one, ← mul_tmul, one_mul])
    (fun a b x y => by rw [smul_tmul₂])

theorem inducedCounit_tmul (N : Subalgebra k A) (x y : A) :
    (inducedCounit N).hom (tmul N x y) = regularBimod.equiv k A (x * y) :=
  desc_tmul _ _ _ _ _ x y

theorem inducedComul_tmul (N : Subalgebra k A) (x y : A) :
    (inducedComul N).hom (tmul N x y) = tmul₂ (tmul N x 1) (tmul N 1 y) :=
  desc_tmul _ _ _ _ _ x y

theorem inducedComul_counit_left (N : Subalgebra k A) :
    inducedComul N ≫ inducedCounit N ▷ inducedBimodule N = (λ_ (inducedBimodule N)).inv := by
  rw [← Iso.comp_hom_eq_id]
  refine hom_ext fun x y => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, inducedComul_tmul, BimodCatB.whiskerRight_tmul,
    inducedCounit_tmul, BimodCatB.leftUnitor_hom_tmul, ← op_one, smul_tmul, mul_one, mul_one,
    mul_one]
  rfl

theorem inducedComul_counit_right (N : Subalgebra k A) :
    inducedComul N ≫ inducedBimodule N ◁ inducedCounit N = (ρ_ (inducedBimodule N)).inv := by
  rw [← Iso.comp_hom_eq_id]
  refine hom_ext fun x y => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, inducedComul_tmul, BimodCatB.whiskerLeft_tmul,
    inducedCounit_tmul, BimodCatB.rightUnitor_hom_tmul, smul_tmul, one_mul, one_mul, one_mul]
  rfl

theorem inducedComul_assoc (N : Subalgebra k A) :
    inducedComul N ≫ inducedBimodule N ◁ inducedComul N =
      inducedComul N ≫ inducedComul N ▷ inducedBimodule N ≫
        (α_ (inducedBimodule N) (inducedBimodule N) (inducedBimodule N)).hom := by
  refine hom_ext fun x y => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, BimodCatB.comp_apply, inducedComul_tmul,
    BimodCatB.whiskerRight_tmul, BimodCatB.whiskerLeft_tmul, inducedComul_tmul, inducedComul_tmul,
    BimodCatB.associator_hom_tmul]

variable {N : Subalgebra k A} (F : FrobeniusSystem N.val)

/-- The multiplication `[x ⊗ y] ⊗ [x' ⊗ y'] ↦ [x ⊗ E (y * x') * y']` of `A ⊗_N A`. -/
def inducedMul : inducedBimodule N ⊗ inducedBimodule N ⟶ inducedBimodule N :=
  desc₂ (fun x y x' y' => tmul N x (F.E (y * x') * y')) (fun _ _ _ _ _ => add_tmul _ _ _)
    (fun x y₁ y₂ x' y' => by rw [add_mul, map_add, Subalgebra.coe_add, add_mul, tmul_add])
    (fun x y x₁ x₂ y' => by rw [mul_add, map_add, Subalgebra.coe_add, add_mul, tmul_add])
    (fun x y x' y₁ y₂ => by rw [mul_add, tmul_add])
    (fun x n y x' y' => by
      rw [mul_tmul, mul_assoc (n : A), F.map_coe_mul, Subalgebra.coe_mul, mul_assoc])
    (fun x y a x' y' => by rw [mul_assoc])
    (fun x y x' n y' => by rw [← mul_assoc, F.map_mul_coe, Subalgebra.coe_mul, mul_assoc])
    (fun a b x y x' y' => by rw [smul_tmul, mul_assoc])

/-- The map `a ↦ a ∑ i, [x i ⊗ y i]`, from the unit bimodule `A` to `A ⊗_N A`. -/
def inducedUnit : 𝟙_ (BimodCatB k A) ⟶ inducedBimodule N :=
  BimodCatB.ofCentral (∑ i, tmul N (F.x i) (F.y i)) fun a => by
    have := F.sum_mul_left_eq F rfl (tmulHom N) mul_tmul a
    simp only [Finset.smul_sum, ← op_one, smul_tmul, one_mul, mul_one]
    exact this

theorem inducedMul_tmul (x y x' y' : A) :
    (inducedMul F).hom (tmul₂ (tmul N x y) (tmul N x' y')) = tmul N x (F.E (y * x') * y') :=
  desc₂_tmul _ _ _ _ _ _ _ _ _ x y x' y'

theorem inducedUnit_one :
    (inducedUnit F).hom (regularBimod.equiv k A 1) = ∑ i, tmul N (F.x i) (F.y i) := by
  rw [inducedUnit, BimodCatB.ofCentral_apply, ← Algebra.TensorProduct.one_def, one_smul]

theorem inducedUnit_mul :
    inducedUnit F ▷ inducedBimodule N ≫ inducedMul F = (λ_ (inducedBimodule N)).hom := by
  rw [← Iso.inv_comp_eq_id]
  refine hom_ext fun x y => ?_
  have h₁ : (inducedMul F).hom ((inducedUnit F ▷ inducedBimodule N).hom
      (bimodTensor.tmul (regularBimod.equiv k A 1) (tmul N x y))) = tmul N x y := by
    rw [BimodCatB.whiskerRight_tmul, inducedUnit_one, hom_sum_tmul₂]
    simp only [inducedMul_tmul, ← mul_tmul, ← sum_tmul, F.sum_mul_coe]
  exact h₁

theorem inducedMul_unit :
    inducedBimodule N ◁ inducedUnit F ≫ inducedMul F = (ρ_ (inducedBimodule N)).hom := by
  rw [← Iso.inv_comp_eq_id]
  refine hom_ext fun x y => ?_
  have h₁ : (inducedMul F).hom ((inducedBimodule N ◁ inducedUnit F).hom
      (bimodTensor.tmul (tmul N x y) (regularBimod.equiv k A 1))) = tmul N x y := by
    rw [BimodCatB.whiskerLeft_tmul, inducedUnit_one, hom_tmul₂_sum]
    simp only [inducedMul_tmul, ← tmul_sum, F.sum_coe_mul]
  exact h₁

theorem inducedMul_assoc :
    inducedMul F ▷ inducedBimodule N ≫ inducedMul F =
      (α_ (inducedBimodule N) (inducedBimodule N) (inducedBimodule N)).hom ≫
        inducedBimodule N ◁ inducedMul F ≫ inducedMul F := by
  refine hom_ext₃ fun x y x' y' x'' y'' => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, BimodCatB.comp_apply,
    BimodCatB.whiskerRight_tmul, BimodCatB.associator_hom_tmul, BimodCatB.whiskerLeft_tmul,
    inducedMul_tmul, inducedMul_tmul, inducedMul_tmul, inducedMul_tmul,
    mul_assoc (F.E (y * x') : A), F.map_coe_mul, Subalgebra.coe_mul, mul_assoc]

theorem inducedMul_comul :
    inducedMul F ≫ inducedComul N = inducedComul N ▷ inducedBimodule N ≫
      (α_ (inducedBimodule N) (inducedBimodule N) (inducedBimodule N)).hom ≫
        inducedBimodule N ◁ inducedMul F := by
  refine hom_ext₂ fun x y x' y' => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, BimodCatB.comp_apply, inducedMul_tmul,
    inducedComul_tmul, BimodCatB.whiskerRight_tmul, inducedComul_tmul,
    BimodCatB.associator_hom_tmul, BimodCatB.whiskerLeft_tmul, inducedMul_tmul]

theorem inducedMul_comul' :
    inducedMul F ≫ inducedComul N = inducedBimodule N ◁ inducedComul N ≫
      (α_ (inducedBimodule N) (inducedBimodule N) (inducedBimodule N)).inv ≫
        inducedMul F ▷ inducedBimodule N := by
  refine hom_ext₂ fun x y x' y' => ?_
  rw [BimodCatB.comp_apply, BimodCatB.comp_apply, BimodCatB.comp_apply, inducedMul_tmul,
    inducedComul_tmul, BimodCatB.whiskerLeft_tmul, inducedComul_tmul,
    BimodCatB.associator_inv_tmul, BimodCatB.whiskerRight_tmul, inducedMul_tmul, mul_one,
    ← mul_tmul, one_mul]
  exact (tmul₂_one _ _ _).symm

/-- The **Frobenius object `A ⊗_N A`** of the tensor category of `A`-`A`-bimodules, for a Frobenius
system `(E, x, y)` of the extension `A` of `N`:

* the multiplication sends `[a ⊗ b] ⊗ [a' ⊗ b']` to `[a ⊗ E (b * a') * b']`;
* the unit `A ⟶ A ⊗_N A` sends `a` to `∑ i, [a * x i ⊗ y i]`;
* the comultiplication sends `[a ⊗ b]` to `[a ⊗ 1] ⊗ [1 ⊗ b]`;
* the counit `A ⊗_N A ⟶ A` sends `[a ⊗ b]` to `a * b`.

See more: standard textbooks
Convention: the Q-system of a subfactor `N ⊆ A` of finite index in the bimodules over the larger factor, without its normalisation, for any Frobenius extension of algebras over a commutative ring and the algebraic tensor product over `N`. -/
abbrev inducedFrobenius : FrobeniusObj (inducedBimodule N) where
  one := inducedUnit F
  mul := inducedMul F
  counit := inducedCounit N
  comul := inducedComul N
  one_mul := inducedUnit_mul F
  mul_one := inducedMul_unit F
  mul_assoc := inducedMul_assoc F
  counit_comul := inducedComul_counit_left N
  comul_counit := inducedComul_counit_right N
  comul_assoc := inducedComul_assoc N
  mul_comul := inducedMul_comul F
  mul_comul' := inducedMul_comul' F

end

end Published3
