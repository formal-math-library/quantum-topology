import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.FieldSimp

/-!
# Series over an algebra

Rules for the series `exp (ℏ a)`, for scalar series and for the inclusions of legs, and the map
from series of matrices to matrices of Laurent series, by which a representation on a lattice
becomes one over the field of Laurent series.

## Main definitions

* `Canon.FormalQuantumGroup.laurentMatrix`: the map `Mₙ(k)⟦ℏ⟧ → Mₙ(k((ℏ)))`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {k : Type u} [CommRing k]

section Scalar

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Scalar series are central. -/
theorem scalarSeries_commute (s : PowerSeries k) (x : PowerSeries A) :
    Commute (scalarSeries (A := A) s) x :=
  HAdic.commute_of_coeff fun a _ ↦ by
    simpa [scalarSeries] using Algebra.commute_algebraMap_left (coeff a s) _

/-- The coefficients of a scalar series times a series. -/
theorem coeff_scalarSeries_mul (s : PowerSeries k) (x : PowerSeries A) (N : ℕ) :
    coeff N (scalarSeries (A := A) s * x) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.1 s • coeff p.2 x := by
  simp [coeff_mul, scalarSeries, Algebra.smul_def]

/-- Applying a map in each degree fixes the scalar series. -/
theorem mapAlgHom_scalarSeries (g : A →ₐ[k] B) (s : PowerSeries k) :
    mapAlgHom g (scalarSeries (A := A) s) = scalarSeries (A := B) s := by
  refine PowerSeries.ext fun N ↦ ?_
  simp [scalarSeries, mapAlgHom_apply]

/-- Continuous extensions fix the scalar series. -/
theorem _root_.Canon.HAdic.extend_scalarSeries (φ : A →ₐ[k] PowerSeries B) (s : PowerSeries k) :
    HAdic.extend φ (scalarSeries (A := A) s) = scalarSeries (A := B) s := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [HAdic.coeff_extend, Finset.sum_eq_single (N, 0)]
  · simp [scalarSeries, PowerSeries.algebraMap_apply]
  · intro p hp hne
    have : p.2 ≠ 0 :=
        fun h ↦ hne (Prod.ext (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp) h)
    simp [scalarSeries, PowerSeries.algebraMap_apply, coeff_C, this]
  · simp

/-- Continuous extensions fix `ℏ`. -/
theorem _root_.Canon.HAdic.extend_X (φ : A →ₐ[k] PowerSeries B) :
    HAdic.extend φ PowerSeries.X = PowerSeries.X := by
  simpa [scalarSeries] using HAdic.extend_scalarSeries φ PowerSeries.X

/-- A series of `A` in a leg of the tensor power is constant if the series is. -/
theorem legSeries_C_apply {n : ℕ} (i : Fin n) (x : A) :
    legSeries (k := k) i (PowerSeries.C x) =
      PowerSeries.C (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i x) := by
  simp [-PiTensorProduct.singleAlgHom_apply, legSeries, mapAlgHom_apply]

end Scalar

section Exp

variable [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- `exp (ℏ (x + y)) = exp (ℏ x) exp (ℏ y)` for commuting elements. -/
theorem expSeries_add_of_commute {x y : A} (h : Commute x y) :
    expSeries (k := k) (x + y) = expSeries (k := k) x * expSeries (k := k) y := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [expSeries, coeff_mk, coeff_mul, h.add_pow' n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, smul_mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  rw [← map_natCast (algebraMap ℚ k), ← map_mul, ← map_mul, Nat.cast_add_choose]
  congr 1
  field_simp

/-- `exp 0 = 1`. -/
theorem expSeries_zero_eq_one : expSeries (k := k) (0 : A) = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n <;> simp [expSeries]

/-- `exp (ℏ x) exp (-ℏ x) = 1`. -/
theorem expSeries_mul_neg (x : A) :
    expSeries (k := k) x * expSeries (k := k) (-x) = 1 := by
  rw [← expSeries_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, expSeries_zero_eq_one]

/-- `exp (-ℏ x) exp (ℏ x) = 1`. -/
theorem expSeries_neg_mul (x : A) :
    expSeries (k := k) (-x) * expSeries (k := k) x = 1 := by
  rw [← expSeries_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, expSeries_zero_eq_one]

/-- `exp (ℏ x)` commutes with what commutes with `x`. -/
theorem expSeries_commute_of_coeff {x : A} {u : PowerSeries A} (h : ∀ m, Commute x (coeff m u)) :
    Commute (expSeries (k := k) x) u :=
  HAdic.commute_of_coeff fun a b ↦ by
    simpa [expSeries] using ((h b).pow_left a).smul_left _

/-- Applying a map in each degree to `exp (ℏ x)`. -/
theorem mapAlgHom_expSeries_apply (g : A →ₐ[k] B) (x : A) :
    mapAlgHom g (expSeries (k := k) x) = expSeries (k := k) (g x) := by
  refine PowerSeries.ext fun i ↦ ?_
  simp [expSeries, mapAlgHom_apply]

/-- A continuous extension with constant value `y` at `x` sends `exp (ℏ x)` to `exp (ℏ y)`. -/
theorem extend_expSeries_of_apply (φ : A →ₐ[k] PowerSeries B) {x : A} {y : B}
    (hx : φ x = PowerSeries.C y) :
    HAdic.extend φ (expSeries (k := k) x) = expSeries (k := k) y := by
  refine PowerSeries.ext fun i ↦ ?_
  rw [HAdic.coeff_extend, Finset.sum_eq_single (i, 0)]
  · simp only [expSeries, coeff_mk, map_smul, map_pow φ, hx]
    rw [← map_pow, coeff_smul, coeff_zero_C]
  · intro p hp hne
    have : p.2 ≠ 0 :=
        fun h ↦ hne (Prod.ext (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp) h)
    simp only [expSeries, coeff_mk, map_smul, map_pow φ, hx]
    rw [← map_pow, coeff_smul, coeff_C, if_neg this, smul_zero]
  · simp

/-- The exponential of a scalar is a scalar series. -/
theorem expSeries_smul_one (c : k) :
    expSeries (k := k) (c • (1 : A)) =
      scalarSeries ((QuantumGroup.formalExp c : (PowerSeries k)ˣ) : PowerSeries k) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [expSeries, scalarSeries, QuantumGroup.formalExp, coeff_mk, coeff_map, coeff_rescale,
    coeff_exp, smul_pow, one_pow, smul_smul, Algebra.algebraMap_eq_smul_one]
  simp [mul_comm]

/-- If `x y = y (x + c)` then `exp (ℏ x) y = e^(ℏ c) y exp (ℏ x)`. -/
theorem expSeries_mul_C {x y : A} {c : k} (h : x * y = y * x + c • y) :
    expSeries (k := k) x * PowerSeries.C y =
      scalarSeries ((QuantumGroup.formalExp c : (PowerSeries k)ˣ) : PowerSeries k) *
        (PowerSeries.C y * expSeries (k := k) x) := by
  have hp : ∀ n : ℕ, x ^ n * y = y * (x + c • 1) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, pow_succ' (x + c • 1), ← mul_assoc, mul_add,
        mul_smul_comm, mul_one]
  have e : expSeries (k := k) x * PowerSeries.C y =
      PowerSeries.C y * expSeries (k := k) (x + c • 1) := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [expSeries, coeff_mul_C, coeff_C_mul, coeff_mk]
    rw [smul_mul_assoc, hp, mul_smul_comm]
  rw [e, expSeries_add_of_commute ((Commute.one_right x).smul_right c), expSeries_smul_one,
    ← mul_assoc]
  exact ((scalarSeries_commute _ _).eq).symm

end Exp

section Laurent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The entry at `(i, j)` of a series of matrices. -/
def matrixEntry (i j : n) (u : PowerSeries (Matrix n n k)) : PowerSeries k :=
  PowerSeries.mk fun m ↦ coeff m u i j

/-- The coefficients of an entry are the entries of the coefficients. -/
@[simp]
theorem coeff_matrixEntry (i j : n) (u : PowerSeries (Matrix n n k)) (m : ℕ) :
    coeff m (matrixEntry i j u) = coeff m u i j := coeff_mk _ _

/-- The entries of a product of series of matrices. -/
theorem matrixEntry_mul (i j : n) (u v : PowerSeries (Matrix n n k)) :
    matrixEntry i j (u * v) = ∑ l, matrixEntry i l u * matrixEntry l j v := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [coeff_matrixEntry, coeff_mul, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_comm

variable (k n) in
/-- The map `Mₙ(k)⟦ℏ⟧ → Mₙ(k((ℏ)))`: a series of matrices as a matrix of Laurent series. -/
def laurentMatrix : PowerSeries (Matrix n n k) →+* Matrix n n (LaurentSeries k) where
  toFun u := Matrix.of fun i j ↦ HahnSeries.ofPowerSeries ℤ k (matrixEntry i j u)
  map_one' := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq, show matrixEntry i i (1 : PowerSeries (Matrix n n k)) = 1 from
        PowerSeries.ext fun m ↦ by rcases m with _ | m <;> simp, map_one]
    · rw [Matrix.one_apply_ne h, show matrixEntry i j (1 : PowerSeries (Matrix n n k)) = 0 from
        PowerSeries.ext fun m ↦ by rcases m with _ | m <;> simp [Matrix.one_apply_ne h], map_zero]
  map_mul' u v := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.mul_apply, matrixEntry_mul]
  map_zero' := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, Matrix.zero_apply,
      show matrixEntry i j (0 : PowerSeries (Matrix n n k)) = 0
      from PowerSeries.ext fun m ↦ by simp, map_zero]
  map_add' u v := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← map_add, show matrixEntry i j (u + v) = matrixEntry i j u + matrixEntry i j v from
      PowerSeries.ext fun m ↦ by simp]

/-- The entries of a series of matrices as a matrix of Laurent series. -/
theorem laurentMatrix_apply (u : PowerSeries (Matrix n n k)) (i j : n) :
    laurentMatrix k n u i j = HahnSeries.ofPowerSeries ℤ k (matrixEntry i j u) := rfl

/-- A series of matrices is determined by its matrix of Laurent series. -/
theorem laurentMatrix_injective : Function.Injective (laurentMatrix k n) := fun u v h ↦ by
  refine PowerSeries.ext fun m ↦ Matrix.ext fun i j ↦ ?_
  have := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (congrFun (congrFun h i) j)
  simpa using congrArg (coeff m) this

/-- A scalar series acts as its Laurent series. -/
theorem laurentMatrix_scalarSeries_mul (s : PowerSeries k) (u : PowerSeries (Matrix n n k)) :
    laurentMatrix k n (scalarSeries s * u) =
      HahnSeries.ofPowerSeries ℤ k s • laurentMatrix k n u := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, laurentMatrix_apply, laurentMatrix_apply, ← map_mul]
  refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun m ↦ ?_)
  rw [coeff_matrixEntry, coeff_scalarSeries_mul, Matrix.sum_apply]
  simp [coeff_mul]

/-- A constant series of matrices. -/
theorem laurentMatrix_C (M : Matrix n n k) :
    laurentMatrix k n (PowerSeries.C M) = M.map HahnSeries.C := by
  refine Matrix.ext fun i j ↦ ?_
  rw [laurentMatrix_apply, Matrix.map_apply, ← HahnSeries.ofPowerSeries_C]
  refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun m ↦ ?_)
  rcases m with _ | m <;> simp

/-- The exponential of a diagonal matrix is diagonal. -/
theorem laurentMatrix_expSeries_diagonal [Algebra ℚ k] (μ : n → k) :
    laurentMatrix k n (expSeries (k := k) (Matrix.diagonal μ)) =
      Matrix.diagonal fun i ↦ HahnSeries.ofPowerSeries ℤ k
        ((QuantumGroup.formalExp (μ i) : (PowerSeries k)ˣ) : PowerSeries k) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [laurentMatrix_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun m ↦ ?_)
    simp [expSeries, Matrix.diagonal_pow, QuantumGroup.formalExp, coeff_rescale, coeff_exp]
    rw [Algebra.smul_def, mul_comm]
  · rw [Matrix.diagonal_apply_ne _ h, show matrixEntry i j (expSeries (k := k)
        (Matrix.diagonal μ)) = 0 from PowerSeries.ext fun m ↦ by
      simp [expSeries, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ h], map_zero]

end Laurent

end Canon.FormalQuantumGroup

end
