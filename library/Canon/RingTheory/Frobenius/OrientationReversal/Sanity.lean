import Canon.RingTheory.Frobenius.OrientationReversal
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Trace.Defs

/-!
# Tests for the orientation-reversal map

The map sends `a` to `b ↦ f (a * b)`; it sends the unit to `f`, it is injective exactly when the
form `f (a * b)` is non-degenerate, and for a commutative Frobenius algebra over a field it is a
linear isomorphism.  For the trace it is Mathlib's trace form.  For the dual numbers with the
functional reading off the coefficient of `ε`, the algebra of Khovanov's theory, it is an
isomorphism pairing `1` with `ε`; with the functional reading off the constant coefficient it
kills `ε`.  On matrices the order of the product matters.
-/

namespace LinearMap

open DualNumber

section Semiring

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] (f : A →ₗ[K] K)

/-- The map sends `a` to the functional `b ↦ f (a * b)`. -/
theorem orientationReversal_apply (a b : A) : f.orientationReversal a b = f (a * b) :=
  rfl

/-- The unit goes to the functional `f` itself. -/
theorem orientationReversal_one : f.orientationReversal 1 = f := by
  ext b
  rw [orientationReversal_apply, one_mul]

/-- The form is invariant: `λ (a * b) c = λ a (b * c)`. -/
theorem orientationReversal_mul_apply (a b c : A) :
    f.orientationReversal (a * b) c = f.orientationReversal a (b * c) := by
  rw [orientationReversal_apply, orientationReversal_apply, mul_assoc]

end Semiring

/-- For a commutative algebra the form is symmetric. -/
theorem orientationReversal_comm {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    (f : A →ₗ[K] K) (a b : A) : f.orientationReversal a b = f.orientationReversal b a := by
  rw [orientationReversal_apply, orientationReversal_apply, mul_comm]

/-- The map is injective exactly when the form is non-degenerate: `f (a * b) = 0` for all `b`
forces `a = 0`. -/
theorem injective_orientationReversal_iff {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (f : A →ₗ[K] K) :
    Function.Injective f.orientationReversal ↔ ∀ a, (∀ b, f (a * b) = 0) → a = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun a => ?_
  rw [LinearMap.ext_iff]
  rfl

/-- For a commutative Frobenius algebra `(A, f)` over a field, a finite-dimensional commutative
algebra with `f (a * b) = 0` for all `b` only for `a = 0`, the map is a linear isomorphism. -/
theorem bijective_orientationReversal {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (f : A →ₗ[K] K) (hf : ∀ a, (∀ b, f (a * b) = 0) → a = 0) :
    Function.Bijective f.orientationReversal := by
  have hinj := (injective_orientationReversal_iff f).2 hf
  exact ⟨hinj, (injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 hinj⟩

/-- For the trace, the map is Mathlib's trace form. -/
theorem orientationReversal_trace {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] :
    (Algebra.trace K A).orientationReversal = Algebra.traceForm K A :=
  rfl

/-- On the ground ring, with the identity as functional, the map is the multiplication. -/
theorem orientationReversal_id_apply (a b : ℚ) :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).orientationReversal a b = a * b :=
  rfl

/-- On the dual numbers with the coefficient of `ε` as functional, `ε` is paired with `1`. -/
theorem orientationReversal_sndHom_eps_one :
    (TrivSqZeroExt.sndHom ℚ ℚ).orientationReversal ε 1 = 1 := by
  simp [orientationReversal_apply]

/-- On the dual numbers with the coefficient of `ε` as functional, `1` is paired with itself to
`0`, and so is `ε`. -/
theorem orientationReversal_sndHom_self :
    (TrivSqZeroExt.sndHom ℚ ℚ).orientationReversal 1 1 = 0 ∧
      (TrivSqZeroExt.sndHom ℚ ℚ).orientationReversal ε ε = 0 := by
  simp [orientationReversal_apply]

/-- On the dual numbers with the coefficient of `ε` as functional, the map is a linear
isomorphism. -/
theorem bijective_orientationReversal_sndHom :
    Function.Bijective (TrivSqZeroExt.sndHom ℚ ℚ).orientationReversal := by
  constructor
  · rw [injective_orientationReversal_iff]
    intro a ha
    have h1 := ha 1
    have h2 := ha ε
    simp only [mul_one, TrivSqZeroExt.sndHom_apply] at h1
    simp only [TrivSqZeroExt.sndHom_apply, DualNumber.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, mul_zero, mul_one, add_zero] at h2
    exact TrivSqZeroExt.ext h2 h1
  · intro φ
    refine ⟨TrivSqZeroExt.inl (φ ε) + TrivSqZeroExt.inr (φ 1), ?_⟩
    ext b
    have hb : b = TrivSqZeroExt.fst b • (1 : ℚ[ε]) + TrivSqZeroExt.snd b • (ε : ℚ[ε]) := by
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp
    rw [orientationReversal_apply, TrivSqZeroExt.sndHom_apply, DualNumber.snd_mul]
    conv_rhs => rw [hb]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, map_add, map_smul,
      smul_eq_mul]
    ring

/-- On the dual numbers with the constant coefficient as functional, the map kills `ε`, so it
is not injective. -/
theorem not_injective_orientationReversal_fstHom :
    ¬ Function.Injective
      (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.orientationReversal := by
  intro h
  have h0 : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.orientationReversal ε = 0 := by
    ext b
    simp [orientationReversal_apply]
  have hε : (ε : ℚ[ε]) = 0 := h (h0.trans (map_zero _).symm)
  have := congrArg TrivSqZeroExt.snd hε
  simp at this

/-- The order of the product matters: on `2 × 2` matrices with the entry `(0, 1)` as functional,
the matrix units `E₀₀` and `E₀₁` are paired to `1`, because `E₀₀ * E₀₁ = E₀₁`, while
`E₀₁ * E₀₀ = 0`. -/
theorem orientationReversal_matrix :
    ((Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)).orientationReversal
        (Matrix.single 0 0 1) (Matrix.single 0 1 1) = 1) ∧
      (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)).orientationReversal
        (Matrix.single 0 1 1) (Matrix.single 0 0 1) = 0 := by
  simp [orientationReversal_apply]

end LinearMap
