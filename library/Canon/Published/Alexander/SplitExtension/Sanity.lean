import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Published.Alexander.MonodromyModule.Sanity
import Canon.Published.Alexander.SplitExtension
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests for the Alexander module of a split extension

The classes of the elements of the kernel, direct products, the group of the Klein bottle, the order
of the Alexander module as the characteristic polynomial of the monodromy, and the group of the
figure-eight knot, whose Alexander polynomial is `T ^ 2 - 3 * T + 1`.
-/

namespace Published.Alexander.SplitExtensionSanity

open LaurentPolynomial SemidirectProduct MonodromyModuleSanity

variable {N : Type*} [Group N] (θ : Multiplicative ℤ →* MulAut N)

/-- The isomorphism sends the class of an element `x` of the kernel `N` to the class of `x`. -/
theorem splitExtensionEquiv_mk_inl (x : N) :
    splitExtensionEquiv θ (_root_.Alexander.Module.mk rightHom rightHom_surjective
      ⟨inl x, rightHom_inl x⟩) = cls θ x :=
  rfl

/-- For a direct product `N × ℤ`, where the integers act trivially, the variable `T` acts on the
Alexander module as the identity. -/
theorem T_smul_of_trivial_action (n : ℤ)
    (x : _root_.Alexander.Module
      (rightHom : N ⋊[(1 : Multiplicative ℤ →* MulAut N)] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective) : (T n : ℤ[T;T⁻¹]) • x = x := by
  apply (splitExtensionEquiv 1).injective
  rw [map_smul]
  obtain ⟨y, hy⟩ := cls_surjective 1 (splitExtensionEquiv 1 x)
  rw [← hy, T_smul_cls]
  rfl

/-- The action of the integers on themselves by signs: odd integers change the sign. -/
def signAction : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  zpowersHom _ (MulEquiv.inv (Multiplicative ℤ))

/-- For the group of the Klein bottle, the semidirect product `ℤ ⋊ ℤ` of the action by signs, the
variable `T` changes the sign of the elements of the Alexander module. -/
theorem T_smul_kleinBottle
    (x : _root_.Alexander.Module
      (rightHom : Multiplicative ℤ ⋊[signAction] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective) : (T 1 : ℤ[T;T⁻¹]) • x = -x := by
  apply (splitExtensionEquiv signAction).injective
  rw [map_smul, map_neg]
  obtain ⟨y, hy⟩ := cls_surjective signAction (splitExtensionEquiv signAction x)
  rw [← hy, T_smul_cls]
  change cls signAction (((MulEquiv.inv (Multiplicative ℤ) : MulAut _) ^ (1 : ℤ)) y) = _
  rw [zpow_one]
  rfl

/-- **The characteristic polynomial of the monodromy.** When the abelianisation of `N` is free with
basis `b`, and the monodromy has the matrix `A` in this basis, the characteristic polynomial of `A`
is an order of the Alexander module of `N ⋊ ℤ`. -/
theorem isOrder_charpoly {n : ℕ} (b : Module.Basis (Fin n) ℤ (monodromyModule θ))
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ j, (T 1 : ℤ[T;T⁻¹]) • b j = ∑ i, A i j • b i) :
    Module.IsOrderB ℤ[T;T⁻¹]
      (_root_.Alexander.Module (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
        rightHom_surjective) (Polynomial.toLaurent A.charpoly) := by
  have : Module.Free ℤ (monodromyModule θ) := .of_basis b
  have : Module.Finite ℤ (monodromyModule θ) := .of_basis b
  have h := (isOrder_toLaurent_charpoly_mulT ℤ (monodromyModule θ)).map_linearEquiv
    (splitExtensionEquiv θ).symm
  have hmat : LinearMap.toMatrix b b (mulT ℤ (monodromyModule θ)) = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, mulT_apply, hA, map_sum]
    simp [Finsupp.single_apply]
  rwa [← LinearMap.charpoly_toMatrix _ b, hmat] at h

/-- The monodromy of the figure-eight knot on the fundamental group of its fibre, a torus with one
boundary circle: the automorphism `a ↦ a * a * b`, `b ↦ a * b` of the free group on `a` and `b`. -/
def figureEightMonodromy : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![.of 0 * .of 0 * .of 1, .of 0 * .of 1])
    (FreeGroup.lift ![.of 0 * (.of 1)⁻¹, .of 1 * (.of 0)⁻¹ * .of 1])
    (by
      ext i
      fin_cases i <;> simp [mul_assoc])
    (by
      ext i
      fin_cases i <;> simp [mul_assoc])

/-- **The figure-eight knot.** The polynomial `T ^ 2 - 3 * T + 1` is an order of the Alexander
module of the group of the figure-eight knot, the semidirect product of the free group of rank two
with the integers along its monodromy. -/
theorem isOrder_figureEight :
    Module.IsOrderB ℤ[T;T⁻¹]
      (_root_.Alexander.Module
        (rightHom : FreeGroup (Fin 2) ⋊[zpowersHom _ figureEightMonodromy] Multiplicative ℤ →*
          Multiplicative ℤ)
        rightHom_surjective) (T 2 - 3 * T 1 + 1) := by
  let b : Module.Basis (Fin 2) ℤ (monodromyModule (zpowersHom _ figureEightMonodromy)) :=
    FreeAbelianGroup.basis (Fin 2)
  have hb : ∀ i, b i = cls _ (FreeGroup.of i) := by
    intro i
    apply b.repr.injective
    rw [b.repr_self]
    exact (FreeAbelianGroup.toFinsupp_of i).symm
  have h0 : figureEightMonodromy (.of 0) = .of 0 * .of 0 * .of 1 := by simp [figureEightMonodromy]
  have h1 : figureEightMonodromy (.of 1) = .of 0 * .of 1 := by simp [figureEightMonodromy]
  have h := isOrder_charpoly _ b !![2, 1; 1, 1] (by
    intro j
    rw [hb, T_smul_cls, Fin.sum_univ_two, hb, hb, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    fin_cases j
    · change cls _ (figureEightMonodromy (.of 0)) = (2 : ℤ) • _ + (1 : ℤ) • _
      rw [h0, cls_mul, cls_mul, two_smul, one_smul]
    · change cls _ (figureEightMonodromy (.of 1)) = (1 : ℤ) • _ + (1 : ℤ) • _
      rw [h1, cls_mul, one_smul, one_smul])
  rw [Matrix.charpoly_fin_two] at h
  convert h using 1
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat Polynomial.toLaurent 3]

end Published.Alexander.SplitExtensionSanity
