import Canon.RingTheory.Hochschild.Cohomology

universe u

open CategoryTheory

namespace Algebra

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- An endomorphism of `diagonalBimodule k A` as a function `A → A`. -/
private noncomputable def homFun (h : diagonalBimodule k A ⟶ diagonalBimodule k A) : A → A :=
  fun x => h.hom x

private theorem diagonalBimodule_smul (a : A) (b : Aᵐᵒᵖ) (m : diagonalBimodule k A) :
    (show A from (a ⊗ₜ[k] b : EnvelopingAlgebra k A) • m) = a * (show A from m) * b.unop := by
  let _ : Module (EnvelopingAlgebra k A) A := TensorProduct.Algebra.module
  exact (TensorProduct.Algebra.smul_def a b (show A from m)).trans
    (by rw [MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_assoc])

private theorem homFun_apply (h : diagonalBimodule k A ⟶ diagonalBimodule k A)
    (a : A) (b : Aᵐᵒᵖ) (m : A) : homFun h (a * m * b.unop) = a * homFun h m * b.unop :=
  (congrArg h.hom (diagonalBimodule_smul (k := k) a b m)).symm.trans
    ((h.hom.map_smul (a ⊗ₜ[k] b : EnvelopingAlgebra k A) m).trans (diagonalBimodule_smul a b _))

/-- The product on `HH^0(A) = Z(A)` is commutative. -/
theorem hochschildCohomology.mul_comm_zero (x y : hochschildCohomology k A 0) :
    x.mul y = y.mul x := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
  simp only [hochschildCohomology.mul, Abelian.Ext.mk₀_comp_mk₀]
  congr 1
  have key : ∀ (h : diagonalBimodule k A ⟶ diagonalBimodule k A) (m : A),
      homFun h m = m * homFun h 1 ∧ homFun h m = homFun h 1 * m := by
    intro h m
    constructor
    · simpa using homFun_apply h m 1 1
    · simpa using homFun_apply h 1 (MulOpposite.op m) 1
  have hc : homFun f 1 * homFun g 1 = homFun g 1 * homFun f 1 :=
    (key f (homFun g 1)).2.symm.trans (key f (homFun g 1)).1
  ext a
  change homFun g (homFun f a) = homFun f (homFun g a)
  rw [(key g (homFun f a)).1, (key f a).1, (key f (homFun g a)).1, (key g a).1]
  exact (mul_assoc (show A from a) _ _).trans
    ((congrArg (fun t => (show A from a) * t) hc).trans (mul_assoc (show A from a) _ _).symm)

/-- `HH^0(A)` is the centre of `A`, with the product: `x ↦ x(1)` is a bijection onto
`Z(A)` carrying the Yoneda product to multiplication. -/
theorem hochschildCohomology.exists_equiv_center_zero :
    ∃ e : hochschildCohomology k A 0 ≃ Subring.center A, ∀ x y, e (x.mul y) = e x * e y := by
  have key : ∀ (h : diagonalBimodule k A ⟶ diagonalBimodule k A) (m : A),
      homFun h m = m * homFun h 1 ∧ homFun h m = homFun h 1 * m := by
    intro h m
    constructor
    · simpa using homFun_apply h m 1 1
    · simpa using homFun_apply h 1 (MulOpposite.op m) 1
  have hcen : ∀ h : diagonalBimodule k A ⟶ diagonalBimodule k A,
      homFun h 1 ∈ Subring.center A := fun h =>
    Subring.mem_center_iff.2 fun g => (key h g).1.symm.trans (key h g).2
  let _ : Module (EnvelopingAlgebra k A) A := TensorProduct.Algebra.module
  let mul : Subring.center A → (diagonalBimodule k A ⟶ diagonalBimodule k A) := fun c =>
    ModuleCat.ofHom (R := EnvelopingAlgebra k A) (X := A) (Y := A)
      { toFun := fun m => (c : A) * m
        map_add' := fun m m' => mul_add (c : A) m m'
        map_smul' := fun r m => by
          induction r using TensorProduct.induction_on with
          | zero =>
            rw [RingHom.id_apply]
            exact (congrArg ((c : A) * ·) (zero_smul (A := A) (EnvelopingAlgebra k A) m)).trans
              ((mul_zero _).trans (zero_smul (A := A) (EnvelopingAlgebra k A) _).symm)
          | tmul a b =>
            have hc := Subring.mem_center_iff.1 c.2 a
            rw [RingHom.id_apply, TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
              MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop, smul_eq_mul,
              smul_eq_mul, ← mul_assoc, ← hc]
            simp only [mul_assoc]
          | add r r' hr hr' =>
            rw [RingHom.id_apply] at hr hr' ⊢
            erw [add_smul, add_smul]
            rw [mul_add, hr, hr'] }
  have hmul : ∀ c m, homFun (mul c) m = (c : A) * m := fun _ _ => rfl
  have he : ∀ f : diagonalBimodule k A ⟶ diagonalBimodule k A,
      homFun (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f)) 1 = homFun f 1 := fun f => by
    rw [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
  refine ⟨⟨fun x => ⟨homFun (Abelian.Ext.homEquiv₀ x) 1, hcen _⟩,
    fun c => Abelian.Ext.mk₀ (mul c), fun x => ?_, fun c => ?_⟩, fun x y => ?_⟩
  · obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
    change Abelian.Ext.mk₀ (mul ⟨homFun (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f)) 1, _⟩) = _
    congr 1
    ext m
    exact (hmul _ m).trans ((congrArg (· * (show A from m)) (he f)).trans (key f m).2.symm)
  · apply Subtype.ext
    change homFun (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ (mul c))) 1 = c
    rw [he]
    exact (hmul c 1).trans (mul_one _)
  · obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
    obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
    apply Subtype.ext
    change homFun (Abelian.Ext.homEquiv₀ ((Abelian.Ext.mk₀ f).comp (Abelian.Ext.mk₀ g) rfl)) 1 =
      homFun (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f)) 1 *
        homFun (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ g)) 1
    rw [Abelian.Ext.mk₀_comp_mk₀, he, he, he]
    exact (key g (homFun f 1)).1

end Algebra
