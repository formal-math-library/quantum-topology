/-
Conjugation by the clock and shift matrices.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Conjugation by the clock and shift matrices

For a primitive root of unity `ε` of order `n`, the clock matrix is the diagonal matrix with the
entries `1, ε, …, ε ^ (n - 1)`, and the shift matrix permutes the standard basis cyclically.
Conjugation by them gives automorphisms of the Lie algebra `sl n`.
-/

noncomputable section

open Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Lie

variable {K : Type*} [Field K]

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Conjugate matrices have equal traces. -/
theorem trace_units_conj (P : (Matrix ι ι K)ˣ) (x : Matrix ι ι K) :
    Matrix.trace ((P : Matrix ι ι K) * x * (P : Matrix ι ι K)⁻¹) = Matrix.trace x := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.coe_units_inv, Units.inv_mul, one_mul]

/-- Conjugation by an invertible matrix, as an automorphism of the Lie algebra of traceless
matrices. -/
def slConj (P : (Matrix ι ι K)ˣ) : sl ι K ≃ₗ⁅K⁆ sl ι K :=
  (Matrix.lieConj (P : Matrix ι ι K) P.invertible).ofSubalgebras _ _ <| by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := trace_units_conj P y
      exact LinearMap.mem_ker.2 (by simpa using h.trans hy)
    · intro hx
      refine ⟨(P : Matrix ι ι K)⁻¹ * x * P, ?_, ?_⟩
      · have h := trace_units_conj P⁻¹ x
        exact LinearMap.mem_ker.2 (by simpa using h.trans hx)
      · simp [Matrix.mul_assoc]

/-- The automorphism sends `x` to `P x P⁻¹`. -/
@[simp]
theorem coe_slConj (P : (Matrix ι ι K)ˣ) (x : sl ι K) :
    (slConj P x : Matrix ι ι K) = P * x * (P⁻¹ : (Matrix ι ι K)ˣ) := by
  simp [slConj]

end

section

variable {n : ℕ} [NeZero n]

variable (n) in
/-- The clock matrix of a unit `ε`, with the entries `1, ε, …, ε ^ (n - 1)` on the diagonal. -/
def clock (ε : Kˣ) : (Matrix (ZMod n) (ZMod n) K)ˣ where
  val := diagonal fun i => (ε : K) ^ i.val
  inv := diagonal fun i => ((ε⁻¹ : Kˣ) : K) ^ i.val
  val_inv := by simp
  inv_val := by simp

variable (K n) in
/-- The shift matrix, which permutes the standard basis cyclically. -/
def shift : (Matrix (ZMod n) (ZMod n) K)ˣ where
  val := Equiv.Perm.permMatrix K (Equiv.addRight 1)
  inv := Equiv.Perm.permMatrix K (Equiv.addRight 1)⁻¹
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Conjugation by the clock matrix multiplies the entry in the place `(i, j)` by
`ε ^ i * ε⁻¹ ^ j`. -/
theorem slConj_clock_apply (ε : Kˣ) (x : sl (ZMod n) K) (i j : ZMod n) :
    (slConj (clock n ε) x : Matrix (ZMod n) (ZMod n) K) i j =
      ε ^ i.val * (x : Matrix (ZMod n) (ZMod n) K) i j * ((ε⁻¹ : Kˣ) : K) ^ j.val := by
  rw [coe_slConj]
  simp [clock, Units.inv_mk]

/-- Conjugation by the shift matrix moves the entries along the diagonals. -/
theorem slConj_shift_apply (x : sl (ZMod n) K) (i j : ZMod n) :
    (slConj (shift K n) x : Matrix (ZMod n) (ZMod n) K) i j =
      (x : Matrix (ZMod n) (ZMod n) K) (i + 1) (j + 1) := by
  rw [coe_slConj]
  simp only [shift, Units.inv_mk, Units.val_mk]
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  rfl

end

end Published.Lie
