import Canon.Published3.Frobenius.Pairing
import Canon.Published3.Subfactor.InducedFrobenius

/-!
# Tests of the Frobenius object `A ⊗_N A`

* The values of the four structure maps on classes of pure tensors.
* The object depends on the map `E` alone, not on the dual families.
* The unit followed by the counit is the multiplication by the index, and the comultiplication
  followed by the multiplication is the multiplication by `E 1`.
* The pairing `x * E (y * x') * y'` and the copairing of its self-duality.
* `A ⊗_N A` with its product is the algebra of the endomorphisms of `A` as a right module over `N`:
  the basic construction.
* For the rational numbers over themselves the pairing is the product of rational numbers.
-/

namespace Published3.InducedFrobeniusTests

open CategoryTheory MonoidalCategory MulOpposite

open _root_.Subfactor Published2 Published3.inducedBimodule

open scoped TensorProduct ModuleCat.Algebra

universe w u

section General

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {N : Subalgebra k A}
  (F : FrobeniusSystem N.val)

/-- The unit sends `a` to `∑ i, [a * x i ⊗ y i]`. -/
theorem one_apply (a : A) :
    (inducedFrobenius F).one.hom (regularBimod.equiv k A a) = ∑ i, tmul N (a * F.x i) (F.y i) := by
  change (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • ∑ i, tmul N (F.x i) (F.y i) = _
  simp only [Finset.smul_sum, ← op_one, smul_tmul, mul_one]

/-- The multiplication sends `[x ⊗ y] ⊗ [x' ⊗ y']` to `[x ⊗ E (y * x') * y']`. -/
theorem mul_tmul_tmul (x y x' y' : A) :
    (inducedFrobenius F).mul.hom (tmul₂ (tmul N x y) (tmul N x' y')) =
      tmul N x (F.E (y * x') * y') :=
  inducedMul_tmul F x y x' y'

/-- The counit sends `[x ⊗ y]` to `x * y`. -/
theorem counit_tmul (x y : A) :
    (inducedFrobenius F).counit.hom (tmul N x y) = regularBimod.equiv k A (x * y) :=
  inducedCounit_tmul N x y

/-- The comultiplication sends `[x ⊗ y]` to `[x ⊗ 1] ⊗ [1 ⊗ y]`. -/
theorem comul_tmul (x y : A) :
    (inducedFrobenius F).comul.hom (tmul N x y) = tmul₂ (tmul N x 1) (tmul N 1 y) :=
  inducedComul_tmul N x y

/-- The unit depends on `E` alone, and so does the Frobenius object. -/
theorem inducedFrobenius_eq (F' : FrobeniusSystem N.val) (h : F.E = F'.E) :
    inducedFrobenius F = inducedFrobenius F' := by
  have h₁ : ∑ i, tmul N (F.x i) (F.y i) = ∑ j, tmul N (F'.x j) (F'.y j) := by
    have := F.sum_mul_left_eq F' h (tmulHom N) mul_tmul 1
    simp only [one_mul, mul_one] at this
    exact this
  have h₂ : inducedUnit F = inducedUnit F' := by
    unfold inducedUnit
    simp only [h₁]
  have h₃ : inducedMul F = inducedMul F' := by
    unfold inducedMul
    simp only [h]
  unfold inducedFrobenius
  simp only [h₂, h₃]

/-- The unit followed by the counit is the multiplication by the index `∑ i, x i * y i`. -/
theorem one_counit (a : A) :
    ((inducedFrobenius F).one ≫ (inducedFrobenius F).counit).hom (regularBimod.equiv k A a) =
      regularBimod.equiv k A (a * ∑ i, F.x i * F.y i) := by
  rw [BimodCatB.comp_apply, one_apply, BimodCatB.hom_sum]
  simp only [counit_tmul, Finset.mul_sum, map_sum, mul_assoc]

/-- The comultiplication followed by the multiplication is the multiplication by `E 1`. In
particular it is the identity when `E` is a conditional expectation. -/
theorem comul_mul (x y : A) :
    ((inducedFrobenius F).comul ≫ (inducedFrobenius F).mul).hom (tmul N x y) =
      tmul N x (F.E 1 * y) := by
  rw [BimodCatB.comp_apply, comul_tmul, mul_tmul_tmul, one_mul]

/-- The self-duality pairing sends `[x ⊗ y] ⊗ [x' ⊗ y']` to `x * E (y * x') * y'`. -/
theorem pairing_tmul (x y x' y' : A) :
    (letI := inducedFrobenius F; Frobenius.pairing (inducedBimodule N)).hom
      (tmul₂ (tmul N x y) (tmul N x' y')) = regularBimod.equiv k A (x * (F.E (y * x') * y')) := by
  change (inducedMul F ≫ inducedCounit N).hom _ = _
  rw [BimodCatB.comp_apply, inducedMul_tmul F, inducedCounit_tmul]

/-- The self-duality copairing sends `1` to `∑ i, [x i ⊗ 1] ⊗ [1 ⊗ y i]`. -/
theorem copairing_one :
    (letI := inducedFrobenius F; Frobenius.copairing (inducedBimodule N)).hom
      (regularBimod.equiv k A 1) = ∑ i, tmul₂ (tmul N (F.x i) 1) (tmul N 1 (F.y i)) := by
  change (inducedUnit F ≫ inducedComul N).hom _ = _
  rw [BimodCatB.comp_apply, inducedUnit_one F, BimodCatB.hom_sum]
  simp only [inducedComul_tmul]

/-- The action of `A ⊗_N A` on `A` by `[x ⊗ y] • z = x * E (y * z)`. -/
noncomputable def toEnd : (inducedBimodule N).toModuleCat →+ A →+ A :=
  descAdd (fun x y => (AddMonoidHom.mulLeft x).comp
      ((N.subtype.toAddMonoidHom.comp F.E.toAddMonoidHom).comp (AddMonoidHom.mulLeft y)))
    (fun x x' y => by ext z; simp [add_mul]) (fun x y y' => by ext z; simp [add_mul, mul_add])
    (fun x n y => by
      ext z
      simp [mul_assoc, F.map_coe_mul]
      rfl)

theorem toEnd_tmul (x y z : A) : toEnd F (tmul N x y) z = x * F.E (y * z) := by
  rw [toEnd, descAdd_tmul]
  rfl

/-- The multiplication of `A ⊗_N A` is the composition of endomorphisms. -/
theorem toEnd_mul (x y x' y' : A) :
    toEnd F ((inducedFrobenius F).mul.hom (tmul₂ (tmul N x y) (tmul N x' y'))) =
      (toEnd F (tmul N x y)).comp (toEnd F (tmul N x' y')) := by
  ext z
  rw [mul_tmul_tmul, AddMonoidHom.comp_apply, toEnd_tmul, toEnd_tmul, toEnd_tmul, mul_assoc,
    F.map_coe_mul, ← mul_assoc y, F.map_mul_coe, Subalgebra.coe_mul]

/-- **The basic construction**: `A ⊗_N A` is the algebra of the endomorphisms of `A` as a right
module over `N`. -/
theorem existsUnique_toEnd (f : A →+ A) (hf : ∀ (z : A) (n : N), f (z * n) = f z * n) :
    ∃! t : (inducedBimodule N).toModuleCat, toEnd F t = f := by
  have key (t : (inducedBimodule N).toModuleCat) : ∑ i, tmul N (toEnd F t (F.x i)) (F.y i) = t := by
    induction t using inducedBimodule.induction with
    | h x y => simp only [toEnd_tmul, mul_tmul, ← tmul_sum, F.sum_coe_mul]
    | hadd s t hs ht =>
      simp only [map_add, AddMonoidHom.add_apply, add_tmul, Finset.sum_add_distrib, hs, ht]
  refine ⟨∑ i, tmul N (f (F.x i)) (F.y i), ?_, fun t ht => ?_⟩
  · ext z
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    simp only [toEnd_tmul, ← hf, ← map_sum, F.sum_mul_coe]
  · rw [← key t, ht]

end General

/-- For the rational numbers over themselves, with the identity as the map `E`, the pairing is the
product of the four factors. -/
theorem pairing_rat (F : FrobeniusSystem (⊤ : Subalgebra ℚ ℚ).val) (hF : ∀ a, (F.E a : ℚ) = a)
    (a b c d : ℚ) :
    ((inducedFrobenius F).mul ≫ (inducedFrobenius F).counit).hom
      (tmul₂ (tmul ⊤ a b) (tmul ⊤ c d)) = regularBimod.equiv ℚ ℚ (a * b * c * d) := by
  rw [BimodCatB.comp_apply, mul_tmul_tmul, counit_tmul, hF]
  simp [mul_assoc]

end Published3.InducedFrobeniusTests
