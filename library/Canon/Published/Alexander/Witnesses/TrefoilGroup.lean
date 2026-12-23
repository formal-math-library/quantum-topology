import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The group of the trefoil over the integers

The group `⟨x, y | x y x = y x y⟩` of the trefoil, with its homomorphism to the integers that sends
both generators to `1`, and its homomorphisms to the semidirect products `M ⋊ ℤ` of the modules `M`
over the Laurent polynomials.
-/

open LaurentPolynomial

namespace Published.Alexander.Trefoil

/-- The relator `x y x (y x y)⁻¹` in the free group on `x = 0` and `y = 1`. -/
def relator : FreeGroup (Fin 2) :=
  .of 0 * .of 1 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹

/-- Two elements of a group with `x y x = y x y` satisfy the relation of the trefoil. -/
theorem lift_eq_one {G : Type*} [Group G] {f : Fin 2 → G}
    (h : f 0 * f 1 * f 0 = f 1 * f 0 * f 1) :
    ∀ r ∈ ({relator} : Set (FreeGroup (Fin 2))), FreeGroup.lift f r = 1 := by
  rintro _ rfl
  simp only [relator, map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [h, mul_inv_cancel]

/-- The group `⟨x, y | x y x = y x y⟩` of the trefoil. -/
abbrev TrefoilGroup : Type := PresentedGroup {relator}

/-- The relation `x y x = y x y` in the group of the trefoil. -/
theorem of_zero_mul_of_one_mul_of_zero :
    (.of 0 * .of 1 * .of 0 : TrefoilGroup) = .of 1 * .of 0 * .of 1 :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem rfl

/-- The homomorphism from the group of the trefoil to the integers that sends `x` and `y` to
`1`. -/
def degree : TrefoilGroup →* Multiplicative ℤ :=
  PresentedGroup.toGroup (lift_eq_one (f := fun _ => .ofAdd 1) rfl)

theorem degree_of (i : Fin 2) : degree (.of i) = .ofAdd 1 := PresentedGroup.toGroup.of _

theorem degree_surjective : Function.Surjective degree := fun n =>
  ⟨.of 1 ^ n.toAdd, by simp [degree_of, ← ofAdd_zsmul]⟩

/-- The element `x y⁻¹` of the kernel. -/
def quotient : degree.ker := ⟨.of 0 * (.of 1)⁻¹, by simp [degree_of]⟩

/-- In the kernel, `(y² a y⁻²) (y a y⁻¹)⁻¹ a = 1` for `a = x y⁻¹`. -/
theorem conj_quotient :
    MulAut.conjNormal (.of 1 ^ 2) quotient * (MulAut.conjNormal (.of 1) quotient)⁻¹ * quotient =
      1 := by
  refine Subtype.ext ?_
  change .of 1 ^ 2 * (.of 0 * (.of 1)⁻¹) * (.of 1 ^ 2)⁻¹ *
    (.of 1 * (.of 0 * (.of 1)⁻¹) * (.of 1)⁻¹)⁻¹ * (.of 0 * (.of 1)⁻¹) = (1 : TrefoilGroup)
  calc _ = .of 1 ^ 2 * .of 0 * (.of 1 * .of 0 * .of 1)⁻¹ * .of 0 * (.of 1)⁻¹ := by group
    _ = _ := by rw [← of_zero_mul_of_one_mul_of_zero]; group

/-- The endomorphism of the group of the trefoil that exchanges the two generators. -/
def swapHom : TrefoilGroup →* TrefoilGroup :=
  PresentedGroup.toGroup
    (lift_eq_one (f := ![(.of 1 : TrefoilGroup), .of 0]) of_zero_mul_of_one_mul_of_zero.symm)

theorem swapHom_zero : swapHom (.of 0) = .of 1 := PresentedGroup.toGroup.of _

theorem swapHom_one : swapHom (.of 1) = .of 0 := PresentedGroup.toGroup.of _

/-- The exchange of the two generators of the group of the trefoil. -/
def swap : TrefoilGroup ≃* TrefoilGroup :=
  MonoidHom.toMulEquiv swapHom swapHom
    (by ext i; fin_cases i <;> simp [swapHom_zero, swapHom_one])
    (by ext i; fin_cases i <;> simp [swapHom_zero, swapHom_one])

theorem degree_comp_swap : degree.comp swap.toMonoidHom = degree := by
  ext i
  fin_cases i <;> simp [swap, swapHom_zero, swapHom_one, degree_of]

theorem swap_quotient : swap quotient = (quotient : TrefoilGroup)⁻¹ := by
  simp [swap, quotient, swapHom_zero, swapHom_one]

/-- The integers act on a module over the Laurent polynomials, with `n` acting as multiplication by
`T ^ n`. -/
noncomputable def powT (M : Type*) [AddCommGroup M] [Module ℤ[T;T⁻¹] M] :
    Multiplicative ℤ →* MulAut (Multiplicative M) :=
  (MulAutMultiplicative M).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut ℤ[T;T⁻¹]ˣ M).comp (AddMonoidAlgebra.of ℤ ℤ).toHomUnits)

theorem powT_apply {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (n : Multiplicative ℤ)
    (x : Multiplicative M) : powT M n x = .ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd) :=
  rfl

/-- A homomorphism from `G` to a semidirect product `N ⋊ ℤ` over the integers restricts to a
homomorphism from the kernel to `N`. -/
def kerLeft {G N : Type*} [Group G] [Group N] {θ : Multiplicative ℤ →* MulAut N}
    {φ : G →* Multiplicative ℤ} (ρ : G →* N ⋊[θ] Multiplicative ℤ) (hρ : ∀ g, (ρ g).right = φ g) :
    φ.ker →* N where
  toFun k := (ρ k).left
  map_one' := by simp
  map_mul' k l := by simp [(hρ k).trans k.2]

/-- An element `m` of a module `M` over the Laurent polynomials that is killed by `T ^ 2 - T + 1`
gives a homomorphism from the group of the trefoil to `M ⋊ ℤ` over the integers that sends `x y⁻¹`
to `m`. -/
theorem exists_semidirectProduct {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] {m : M}
    (hm : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) • m = 0) :
    ∃ ρ : TrefoilGroup →* Multiplicative M ⋊[powT M] Multiplicative ℤ,
      (∀ g, (ρ g).right = degree g) ∧ (ρ quotient).left = .ofAdd m := by
  let f : Fin 2 → Multiplicative M ⋊[powT M] Multiplicative ℤ :=
    ![⟨.ofAdd m, .ofAdd 1⟩, ⟨1, .ofAdd 1⟩]
  have hf : f 0 * f 1 * f 0 = f 1 * f 0 * f 1 := by
    refine SemidirectProduct.ext ?_ rfl
    rw [add_smul, sub_smul, one_smul, sub_add_eq_add_sub, sub_eq_zero, add_comm,
      show (T 2 : ℤ[T;T⁻¹]) = T 1 * T 1 from T_add 1 1, mul_smul] at hm
    simpa [f, powT_apply] using congrArg Multiplicative.ofAdd hm
  have h : SemidirectProduct.rightHom.comp (PresentedGroup.toGroup (lift_eq_one hf)) = degree := by
    ext i
    fin_cases i <;> simp [f, degree_of]
  refine ⟨PresentedGroup.toGroup (lift_eq_one hf), DFunLike.congr_fun h, ?_⟩
  simp [quotient, f]

end Published.Alexander.Trefoil
