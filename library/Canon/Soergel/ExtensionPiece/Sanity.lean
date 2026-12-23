import Canon.Soergel.ExtensionPiece
import Canon.Lemmas.Soergel.YifiedGrading
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for the grading of a module with adjoined y-variables

A variable lowers the internal degree by `2` and raises the homological degree by `2`; for a
module in degree `(0, 0)` the degrees off the line `(-2 m, 2 m)` are empty, and degree `(0, 0)`
holds no variable, so the degrees on that line are told apart. A product of two different
variables has degree `(-4, 4)` and no other, multiplication by a variable has degree `(-2, 2)`,
and the pieces decompose the extension of a decomposed module.
-/

namespace Soergel.ExtensionPieceSanity

noncomputable section

open Soergel
open scoped TensorProduct

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- A constant coefficient keeps the degree. -/
theorem one_tmul_mem (P : ℤ → ℤ → Submodule k V) {a b : ℤ} {v : V} (hv : v ∈ P a b) :
    (1 : MvPolynomial ι k) ⊗ₜ[k] v ∈ extensionPiece P a b :=
  Submodule.subset_span ⟨0, v, by simpa using hv, rfl⟩

/-- A variable has degree `(-2, 2)`. -/
theorem X_tmul_mem (P : ℤ → ℤ → Submodule k V) {a b : ℤ} {v : V} (hv : v ∈ P a b) (c : ι) :
    (MvPolynomial.X c : MvPolynomial ι k) ⊗ₜ[k] v ∈ extensionPiece P (a - 2) (b + 2) :=
  Submodule.subset_span ⟨Finsupp.single c 1, v, by simpa using hv, rfl⟩

/-- The square of a variable has degree `(-4, 4)`. -/
theorem X_sq_tmul_mem (P : ℤ → ℤ → Submodule k V) {a b : ℤ} {v : V} (hv : v ∈ P a b) (c : ι) :
    (MvPolynomial.X c ^ 2 : MvPolynomial ι k) ⊗ₜ[k] v ∈ extensionPiece P (a - 4) (b + 4) :=
  Submodule.subset_span ⟨Finsupp.single c 2, v, by simpa using hv,
    by rw [MvPolynomial.X_pow_eq_monomial]⟩

/-- A module in degree `(0, 0)` gets nothing in degrees whose internal and homological degree do
not add up to zero. -/
theorem extensionPiece_eq_bot {a b : ℤ} (h : a + b ≠ 0) :
    extensionPiece (ι := ι) (fun p q => if (p, q) = (0, 0) then (⊤ : Submodule k V) else ⊥) a b =
      ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨m, v, hv, rfl⟩
  dsimp only at hv
  rw [if_neg (fun e => h (by rw [Prod.mk.injEq] at e; omega))] at hv
  rw [(Submodule.mem_bot k).mp hv, TensorProduct.tmul_zero]

/-- For a module in degree `(0, 0)` a multiple of a variable is of degree `(0, 0)` only when it
vanishes. -/
theorem eq_zero_of_X_tmul_mem {c : ι} {v : V}
    (h : (MvPolynomial.X c : MvPolynomial ι k) ⊗ₜ[k] v ∈
      extensionPiece (fun p q => if (p, q) = (0, 0) then (⊤ : Submodule k V) else ⊥) 0 0) :
    v = 0 := by
  classical
  let e : MvPolynomial ι k ⊗[k] V →ₗ[k] V := (TensorProduct.lid k V).toLinearMap ∘ₗ
    (MvPolynomial.lcoeff k (Finsupp.single c 1)).rTensor V
  have he : ∀ t ∈ extensionPiece (ι := ι)
      (fun p q => if (p, q) = (0, 0) then (⊤ : Submodule k V) else ⊥) 0 0, e t = 0 := fun t ht => by
    refine (Submodule.span_le (p := LinearMap.ker e)).2 ?_ ht
    rintro _ ⟨m, w, hw, rfl⟩
    rcases eq_or_ne m (Finsupp.single c 1) with rfl | hm
    · simp only [Finsupp.degree_single] at hw
      rw [if_neg (by simp), Submodule.mem_bot] at hw
      simp [hw]
    · simp [e, MvPolynomial.coeff_monomial, hm]
  simpa [e] using he _ h

/-- A product of two variables, equal or not, has degree `(-4, 4)`. -/
theorem X_mul_X_tmul_mem (P : ℤ → ℤ → Submodule k V) {a b : ℤ} {v : V} (hv : v ∈ P a b)
    (c d : ι) :
    (MvPolynomial.X c * MvPolynomial.X d : MvPolynomial ι k) ⊗ₜ[k] v ∈
      extensionPiece P (a - 4) (b + 4) :=
  Submodule.subset_span ⟨Finsupp.single c 1 + Finsupp.single d 1, v, by simpa using hv,
    by simp [MvPolynomial.X, MvPolynomial.monomial_mul]⟩

/-- For a module in degree `(0, 0)` a multiple of the product of two different variables is of
degree `(-2, 2)` only when it vanishes: the degree of a monomial is the sum of its exponents. -/
theorem eq_zero_of_X_mul_X_tmul_mem {c d : ι} (hcd : c ≠ d) {v : V}
    (h : (MvPolynomial.X c * MvPolynomial.X d : MvPolynomial ι k) ⊗ₜ[k] v ∈
      extensionPiece (fun p q => if (p, q) = (0, 0) then (⊤ : Submodule k V) else ⊥) (-2) 2) :
    v = 0 := by
  classical
  have hne : Finsupp.single c 1 + Finsupp.single d 1 ≠ Finsupp.single c 2 := fun e => by
    simpa [Finsupp.single_eq_of_ne hcd.symm] using DFunLike.congr_fun e d
  let e : MvPolynomial ι k ⊗[k] V →ₗ[k] V := (TensorProduct.lid k V).toLinearMap ∘ₗ
    (MvPolynomial.lcoeff k (Finsupp.single c 1 + Finsupp.single d 1)).rTensor V
  have he : ∀ t ∈ extensionPiece (ι := ι)
      (fun p q => if (p, q) = (0, 0) then (⊤ : Submodule k V) else ⊥) (-2) 2, e t = 0 :=
    fun t ht => by
      refine (Submodule.span_le (p := LinearMap.ker e)).2 ?_ ht
      rintro _ ⟨m, w, hw, rfl⟩
      rcases eq_or_ne m (Finsupp.single c 1 + Finsupp.single d 1) with rfl | hm
      · simp only [map_add, Finsupp.degree_single] at hw
        rw [if_neg (by simp), Submodule.mem_bot] at hw
        simp [hw]
      · simp [e, MvPolynomial.coeff_monomial, hm]
  simpa [e, MvPolynomial.X, MvPolynomial.monomial_mul, hne] using he _ h

/-- Multiplication by a variable lowers the internal degree by `2` and raises the homological
degree by `2`. -/
theorem X_mul_mem (P : ℤ → ℤ → Submodule k V) {a b : ℤ} {t : MvPolynomial ι k ⊗[k] V}
    (ht : t ∈ extensionPiece P a b) (c : ι) :
    (LinearMap.mulLeft k (MvPolynomial.X c)).rTensor V t ∈ extensionPiece P (a - 2) (b + 2) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, v, hv, rfl⟩ := ht
    refine Submodule.subset_span ⟨Finsupp.single c 1 + m, v, ?_, ?_⟩
    · rw [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one,
        show a - 2 + 2 * (1 + (m.degree : ℤ)) = a + 2 * m.degree by ring,
        show b + 2 - 2 * (1 + (m.degree : ℤ)) = b - 2 * m.degree by ring]
      exact hv
    · simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The pieces of the extension of a decomposed triply graded module decompose it, the middle
degree untouched. -/
theorem isInternal (P : ℤ × ℤ × ℤ → Submodule k V) (h : DirectSum.IsInternal P) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      extensionPiece (ι := ι) (fun a b => P (a, d.2.1, b)) d.1 d.2.2 :=
  isInternal_extensionPiece P h

end

end Soergel.ExtensionPieceSanity
