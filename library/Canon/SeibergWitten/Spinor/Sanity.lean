/-
Tests for the quaternionic spin representation and the quadratic map.
-/
import Canon.SeibergWitten.Spinor
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic

/-!
# Tests for spinors in dimension three

The Clifford relations, the volume element, the complex structure and its compatibility with
Clifford multiplication, the Hermitian product, the Pauli matrices in the unitary basis `1, j`,
Lemma (I, 1.1) of the source (Clifford multiplication maps the imaginary valued co-vectors
bijectively and linearly onto the Hermitian endomorphisms of trace zero, `cliffordMatrix`),
and the identities of the source for the quadratic map and its polarisation.
-/

namespace SeibergWitten

open Quaternion

section ImQ

/-- The quaternion of a vector is purely imaginary. -/
theorem re_imQ (v : Fin 3 → ℝ) : (imQ v).re = 0 := rfl

/-- The first imaginary part of the quaternion of a vector. -/
theorem imI_imQ (v : Fin 3 → ℝ) : (imQ v).imI = v 0 := rfl

/-- The second imaginary part of the quaternion of a vector. -/
theorem imJ_imQ (v : Fin 3 → ℝ) : (imQ v).imJ = v 1 := rfl

/-- The third imaginary part of the quaternion of a vector. -/
theorem imK_imQ (v : Fin 3 → ℝ) : (imQ v).imK = v 2 := rfl

/-- The square of an imaginary quaternion is minus the square of the length of the vector. -/
theorem imQ_mul_self (v : Fin 3 → ℝ) :
    imQ v * imQ v = (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) • (1 : ℍ[ℝ]) := by
  ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The product of the quaternions of two vectors: minus the scalar product plus the vector
product. -/
theorem imQ_mul_imQ (v w : Fin 3 → ℝ) :
    imQ v * imQ w =
      (-(v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) • (1 : ℍ[ℝ]) + imQ (crossProduct v w) := by
  ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct] <;> ring

end ImQ

section Clifford

/-- Clifford relation: the square of Clifford multiplication by `v` is `-|v|²`. -/
theorem clifford_clifford_self (v : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    clifford v (clifford v ψ) = -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) • ψ := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- Clifford relation for two vectors: the anticommutator is `-2` times the scalar product. -/
theorem clifford_anticomm (v w : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    clifford v (clifford w ψ) + clifford w (clifford v ψ) =
      (-2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) • ψ := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The volume element: `c(e₁) c(e₂) c(e₃) = -1`, so that `-e₁ e₂ e₃` acts as the identity. -/
theorem clifford_volume (ψ : ℍ[ℝ]) :
    clifford (Pi.single 0 1) (clifford (Pi.single 1 1) (clifford (Pi.single 2 1) ψ)) = -ψ := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- The product of two basis vectors acts as the third: `c(e₁) c(e₂) = c(e₃)`. -/
theorem clifford_single_zero_single_one (ψ : ℍ[ℝ]) :
    clifford (Pi.single 0 1) (clifford (Pi.single 1 1) ψ) = clifford (Pi.single 2 1) ψ := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- A value: `c(e₁)` takes the quaternion `j` to `k`. -/
theorem clifford_single_zero_imQ_single_one :
    clifford (Pi.single 0 1) (imQ (Pi.single 1 1)) = imQ (Pi.single 2 1) := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- A value: `c(v) 1` is the imaginary quaternion of `v`; in particular Clifford multiplication by
a nonzero vector is not the identity. -/
theorem clifford_one (v : Fin 3 → ℝ) : clifford v 1 = imQ v := by
  simp [clifford]

/-- Clifford multiplication by the zero vector vanishes. -/
theorem clifford_zero_left (ψ : ℍ[ℝ]) : clifford 0 ψ = 0 := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- Clifford multiplication by a nonzero vector is injective. -/
theorem clifford_injective (v : Fin 3 → ℝ) (hv : v ≠ 0) : Function.Injective (clifford v) := by
  intro ψ φ h
  have h2 := congrArg (clifford v) h
  rw [clifford_clifford_self, clifford_clifford_self] at h2
  have hpos : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
    intro h0
    apply hv
    have h0' : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext i
    fin_cases i
    · exact h0'.1
    · exact h0'.2.1
    · exact h0'.2.2
  exact smul_right_injective _ (neg_ne_zero.mpr hpos) h2

end Clifford

section ComplexStructure

/-- Clifford multiplication is complex linear. -/
theorem clifford_spinorSMul (n v : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    clifford v (spinorSMul n z ψ) = spinorSMul n z (clifford v ψ) := by
  simp [clifford, spinorSMul, mul_assoc]

/-- The complex number `1` acts as the identity. -/
theorem spinorSMul_one (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) : spinorSMul n 1 ψ = ψ := by
  simp [spinorSMul]

/-- Real numbers act as real scalars. -/
theorem spinorSMul_ofReal (n : Fin 3 → ℝ) (r : ℝ) (ψ : ℍ[ℝ]) :
    spinorSMul n (r : ℂ) ψ = r • ψ := by
  ext <;> simp [spinorSMul] <;> ring

/-- The action of the complex numbers is multiplicative when `n` is a unit vector. -/
theorem spinorSMul_mul (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z w : ℂ)
    (ψ : ℍ[ℝ]) : spinorSMul n (z * w) ψ = spinorSMul n z (spinorSMul n w ψ) := by
  have h : imQ n * imQ n = -1 := by rw [imQ_mul_self, hn]; simp
  simp only [spinorSMul, mul_assoc]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h]
  ext <;> simp <;> ring

/-- The action of the complex numbers is additive in the scalar. -/
theorem spinorSMul_add_left (n : Fin 3 → ℝ) (z w : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul n (z + w) ψ = spinorSMul n z ψ + spinorSMul n w ψ := by
  simp only [spinorSMul, ← mul_add]
  congr 1
  ext <;> simp <;> ring

/-- `i² = -1` on spinors, for a unit vector `n`. -/
theorem spinorSMul_I_I (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    spinorSMul n Complex.I (spinorSMul n Complex.I ψ) = -ψ := by
  rw [← spinorSMul_mul n hn, Complex.I_mul_I]
  simp [spinorSMul]

/-- For a vector that is not a unit vector the operation is not a complex structure. -/
theorem spinorSMul_zero_I_I : spinorSMul 0 Complex.I (spinorSMul 0 Complex.I 1) ≠ -1 := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.re) h
  simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] at this

/-- A value: `i` times the spinor `1` is minus the imaginary quaternion of `n`. -/
theorem spinorSMul_I_one (n : Fin 3 → ℝ) : spinorSMul n Complex.I 1 = -imQ n := by
  ext <;> simp [spinorSMul]

/-- A value: for the third basis vector, `i` times the quaternion `j` is `j (-k) = -i`. -/
theorem spinorSMul_I_imQ_single_one :
    spinorSMul (Pi.single 2 1) Complex.I (imQ (Pi.single 1 1)) = -imQ (Pi.single 0 1) := by
  ext <;> simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- Clifford multiplication by the unit vector `n` is `-i` on the spinor `1`. -/
theorem clifford_self_one (n : Fin 3 → ℝ) : clifford n 1 = spinorSMul n (-Complex.I) 1 := by
  simp [clifford, spinorSMul]

/-- Clifford multiplication by `n` is `i` on the imaginary quaternions orthogonal to `n`. -/
theorem clifford_self_orthogonal (n w : Fin 3 → ℝ) (h : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0) :
    clifford n (imQ w) = spinorSMul n Complex.I (imQ w) := by
  ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> linarith

/-- On the plane orthogonal to `n`, multiplication by `i` is the vector product with `n`. -/
theorem spinorSMul_I_orthogonal (n w : Fin 3 → ℝ) (h : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0) :
    spinorSMul n Complex.I (imQ w) = imQ (crossProduct n w) := by
  ext <;> simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, crossProduct] <;> linarith

end ComplexStructure

section Hermitian

/-- The Hermitian product of a spinor with itself is the square of its norm. -/
theorem spinorInner_self (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    spinorInner n ψ ψ = ((normSq ψ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, normSq_def']
    simp [spinorInner]
    ring
  · rw [Complex.ofReal_im]
    simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
    ring

/-- The real part of the Hermitian product is the Euclidean scalar product of quaternions. -/
theorem spinorInner_re (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    (spinorInner n ψ φ).re = ψ.re * φ.re + ψ.imI * φ.imI + ψ.imJ * φ.imJ + ψ.imK * φ.imK := by
  simp [spinorInner]

/-- The Hermitian product is conjugate symmetric. -/
theorem spinorInner_conj_symm (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    (starRingEnd ℂ) (spinorInner n ψ φ) = spinorInner n φ ψ := by
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

/-- The Hermitian product is complex linear in the first argument. -/
theorem spinorInner_spinorSMul_left (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z : ℂ)
    (ψ φ : ℍ[ℝ]) : spinorInner n (spinorSMul n z ψ) φ = z * spinorInner n ψ φ := by
  apply Complex.ext
  · simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
    ring
  · simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
    linear_combination (z.im * ψ.re * φ.re + z.im * ψ.imI * φ.imI + z.im * ψ.imJ * φ.imJ
      + z.im * ψ.imK * φ.imK) * hn

/-- The Hermitian product is conjugate linear in the second argument. -/
theorem spinorInner_spinorSMul_right (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (z : ℂ) (ψ φ : ℍ[ℝ]) :
    spinorInner n ψ (spinorSMul n z φ) = (starRingEnd ℂ) z * spinorInner n ψ φ := by
  rw [← spinorInner_conj_symm, spinorInner_spinorSMul_left n hn, map_mul, spinorInner_conj_symm]

/-- The Hermitian product is additive in the first argument. -/
theorem spinorInner_add_left' (n : Fin 3 → ℝ) (ψ ψ' φ : ℍ[ℝ]) :
    spinorInner n (ψ + ψ') φ = spinorInner n ψ φ + spinorInner n ψ' φ := by
  apply Complex.ext <;> simp [spinorInner, add_mul]

/-- A value: `⟨i ψ, ψ⟩ = i` for the spinor `ψ = 1`, so the product is linear, not conjugate
linear, in the first entry. -/
theorem spinorInner_I_one (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    spinorInner n (spinorSMul n Complex.I 1) 1 = Complex.I := by
  rw [spinorInner_spinorSMul_left n hn, spinorInner_self]
  simp

/-- A value: `⟨1, j⟩ = 0` for the third basis vector. -/
theorem spinorInner_one_imQ_single_one :
    spinorInner (Pi.single 2 1) 1 (imQ (Pi.single 1 1)) = 0 := by
  apply Complex.ext <;> simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- Clifford multiplication is skew-Hermitian. -/
theorem spinorInner_clifford_left (n v : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    spinorInner n (clifford v ψ) φ = -spinorInner n ψ (clifford v φ) := by
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring

end Hermitian

section Pauli

/-- The spinor with complex coordinates `z` in the basis `1, j` of the quaternions, for the
complex structure of the third basis vector. -/
noncomputable def pauliSpinor (z : Fin 2 → ℂ) : ℍ[ℝ] :=
  spinorSMul ![0, 0, 1] (z 0) 1 + spinorSMul ![0, 0, 1] (z 1) (imQ ![0, 1, 0])

/-- The real part of the spinor with coordinates `z`. -/
theorem re_pauliSpinor (z : Fin 2 → ℂ) : (pauliSpinor z).re = (z 0).re := by
  simp [pauliSpinor, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- The first imaginary part of the spinor with coordinates `z`. -/
theorem imI_pauliSpinor (z : Fin 2 → ℂ) : (pauliSpinor z).imI = -(z 1).im := by
  simp [pauliSpinor, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- The second imaginary part of the spinor with coordinates `z`. -/
theorem imJ_pauliSpinor (z : Fin 2 → ℂ) : (pauliSpinor z).imJ = (z 1).re := by
  simp [pauliSpinor, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- The third imaginary part of the spinor with coordinates `z`. -/
theorem imK_pauliSpinor (z : Fin 2 → ℂ) : (pauliSpinor z).imK = -(z 0).im := by
  simp [pauliSpinor, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]

/-- Every spinor has unique coordinates: the basis `1, j` identifies `ℂ²` with the quaternions. -/
theorem pauliSpinor_bijective : Function.Bijective pauliSpinor := by
  constructor
  · intro z w h
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imI) h
    have h3 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    have h4 := congrArg (fun q : ℍ[ℝ] => q.imK) h
    simp only [re_pauliSpinor, imI_pauliSpinor, imJ_pauliSpinor, imK_pauliSpinor, neg_inj]
      at h1 h2 h3 h4
    funext i
    fin_cases i
    · exact Complex.ext h1 h4
    · exact Complex.ext h3 h2
  · intro q
    refine ⟨![⟨q.re, -q.imK⟩, ⟨q.imJ, -q.imI⟩], ?_⟩
    ext <;> simp [re_pauliSpinor, imI_pauliSpinor, imJ_pauliSpinor, imK_pauliSpinor]

/-- The coordinates are complex linear. -/
theorem spinorSMul_pauliSpinor (c : ℂ) (z : Fin 2 → ℂ) :
    spinorSMul ![0, 0, 1] c (pauliSpinor z) = pauliSpinor (c • z) := by
  ext <;> simp [spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor, imI_pauliSpinor,
    imJ_pauliSpinor, imK_pauliSpinor] <;> ring

/-- The basis `1, j` is unitary: the Hermitian product is the standard one of `ℂ²`. -/
theorem spinorInner_pauliSpinor (z w : Fin 2 → ℂ) :
    spinorInner ![0, 0, 1] (pauliSpinor z) (pauliSpinor w) =
      z 0 * (starRingEnd ℂ) (w 0) + z 1 * (starRingEnd ℂ) (w 1) := by
  apply Complex.ext <;>
    simp [spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor,
      imI_pauliSpinor, imJ_pauliSpinor, imK_pauliSpinor] <;> ring

/-- In the unitary basis `1, j`, Clifford multiplication by the first basis vector is `-i σ₁`. -/
theorem clifford_pauliSpinor_zero (z : Fin 2 → ℂ) :
    clifford (Pi.single 0 1) (pauliSpinor z) =
      pauliSpinor ((-Complex.I) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor, imI_pauliSpinor,
    imJ_pauliSpinor, imK_pauliSpinor, dotProduct, Fin.sum_univ_two]

/-- In the unitary basis `1, j`, Clifford multiplication by the second basis vector is
`-i σ₂`. -/
theorem clifford_pauliSpinor_one (z : Fin 2 → ℂ) :
    clifford (Pi.single 1 1) (pauliSpinor z) =
      pauliSpinor ((-Complex.I) •
        (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor, imI_pauliSpinor,
    imJ_pauliSpinor, imK_pauliSpinor, dotProduct, Fin.sum_univ_two]

/-- In the unitary basis `1, j`, Clifford multiplication by the third basis vector is `-i σ₃`. -/
theorem clifford_pauliSpinor_two (z : Fin 2 → ℂ) :
    clifford (Pi.single 2 1) (pauliSpinor z) =
      pauliSpinor ((-Complex.I) • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor, imI_pauliSpinor,
    imJ_pauliSpinor, imK_pauliSpinor, dotProduct, Fin.sum_univ_two]

/-- In the unitary basis `1, j`, the endomorphism `ψ ↦ i c(v) ψ` is
`v 0 • σ₁ + v 1 • σ₂ + v 2 • σ₃`. -/
theorem spinorSMul_I_clifford_pauliSpinor (v : Fin 3 → ℝ) (z : Fin 2 → ℂ) :
    spinorSMul ![0, 0, 1] Complex.I (clifford v (pauliSpinor z)) =
      pauliSpinor ((!![(v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, -v 2] :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec z) := by
  ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ, re_pauliSpinor,
    imI_pauliSpinor, imJ_pauliSpinor, imK_pauliSpinor, dotProduct, Fin.sum_univ_two] <;> ring

/-- The matrix, in the unitary basis `1, j` of the spinors for the complex structure of the third
basis vector, of Clifford multiplication by the imaginary valued co-vector `i α` whose metric
dual is the vector `v`: the endomorphism `ψ ↦ i c(v) ψ`.  Its entry in row `a` and column `b` is
the Hermitian product of the image of the `b`-th basis spinor with the `a`-th basis spinor. -/
noncomputable def cliffordMatrix (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => spinorInner ![0, 0, 1]
    (spinorSMul ![0, 0, 1] Complex.I (clifford v (pauliSpinor (Pi.single b 1))))
    (pauliSpinor (Pi.single a 1))

/-- The matrix of `i c(v)` is `v 0 • σ₁ + v 1 • σ₂ + v 2 • σ₃`, for the Pauli matrices. -/
theorem cliffordMatrix_eq (v : Fin 3 → ℝ) :
    cliffordMatrix v = (v 0 : ℂ) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
      (v 1 : ℂ) • !![0, -Complex.I; Complex.I, 0] + (v 2 : ℂ) • !![1, 0; 0, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [cliffordMatrix, spinorSMul_I_clifford_pauliSpinor, spinorInner_pauliSpinor,
      sub_eq_add_neg]

/-- The matrix acts as `i c(v)`: it is the matrix of that endomorphism in the basis `1, j`. -/
theorem pauliSpinor_cliffordMatrix_mulVec (v : Fin 3 → ℝ) (z : Fin 2 → ℂ) :
    pauliSpinor ((cliffordMatrix v).mulVec z) =
      spinorSMul ![0, 0, 1] Complex.I (clifford v (pauliSpinor z)) := by
  rw [spinorSMul_I_clifford_pauliSpinor, cliffordMatrix_eq]
  congr 2
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sub_eq_add_neg]

/-- Clifford multiplication by an imaginary valued co-vector is Hermitian. -/
theorem isHermitian_cliffordMatrix (v : Fin 3 → ℝ) : (cliffordMatrix v).IsHermitian := by
  rw [cliffordMatrix_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]

/-- Clifford multiplication by an imaginary valued co-vector is trace-free. -/
theorem trace_cliffordMatrix (v : Fin 3 → ℝ) : (cliffordMatrix v).trace = 0 := by
  rw [cliffordMatrix_eq]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Clifford multiplication of imaginary valued co-vectors is additive. -/
theorem cliffordMatrix_add (v w : Fin 3 → ℝ) :
    cliffordMatrix (v + w) = cliffordMatrix v + cliffordMatrix w := by
  simp only [cliffordMatrix_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Clifford multiplication of imaginary valued co-vectors commutes with real scalars. -/
theorem cliffordMatrix_smul (r : ℝ) (v : Fin 3 → ℝ) :
    cliffordMatrix (r • v) = r • cliffordMatrix v := by
  simp only [cliffordMatrix_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The square of Clifford multiplication by the imaginary valued co-vector of `v` is the square
of the length of `v` times the identity: `c(i α)² = |v_α|²`. -/
theorem cliffordMatrix_mul_self (v : Fin 3 → ℝ) :
    cliffordMatrix v * cliffordMatrix v = ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ) • 1 := by
  simp only [cliffordMatrix_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

/-- Lemma (I, 1.1) of the source: Clifford multiplication is a bijection from the imaginary
valued co-vectors, given by their metric duals, onto the Hermitian endomorphisms of the spinors
with trace zero, in the unitary basis `1, j`; with the two tests before, an isomorphism of real
vector spaces. -/
theorem bijOn_cliffordMatrix :
    Set.BijOn cliffordMatrix Set.univ
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.IsHermitian ∧ A.trace = 0} := by
  refine ⟨fun v _ => ⟨isHermitian_cliffordMatrix v, trace_cliffordMatrix v⟩, ?_, ?_⟩
  · intro v _ w _ h
    rw [cliffordMatrix_eq, cliffordMatrix_eq] at h
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    simp at h00 h10
    have h0 := congrArg Complex.re h10
    have h1 := congrArg Complex.im h10
    simp at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact_mod_cast h00
  · rintro A ⟨hA, htr⟩
    refine ⟨![(A 1 0).re, (A 1 0).im, (A 0 0).re], Set.mem_univ _, ?_⟩
    have h00 : star (A 0 0) = A 0 0 := hA.apply 0 0
    have h01 : star (A 1 0) = A 0 1 := hA.apply 0 1
    have h11 : A 1 1 = -A 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
      linear_combination htr
    have him : (A 0 0).im = 0 := by
      have := congrArg Complex.im h00
      simp at this
      linarith
    rw [cliffordMatrix_eq]
    ext a b
    fin_cases a <;> fin_cases b
    · apply Complex.ext <;> simp [him]
    · show _ = A 0 1
      rw [← h01]
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp
    · show _ = A 1 1
      rw [h11]
      apply Complex.ext <;> simp [him]

end Pauli

section Quadratic

/-- The quadratic map takes purely imaginary values. -/
theorem quadratic_re (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) : (quadratic n ψ v).re = 0 := by
  simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  ring

/-- The quadratic map in quaternions: `q(ψ)(v) = (i/2) v · (ψ n star ψ)`. -/
theorem quadratic_im (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadratic n ψ v).im = (1 / 2) * (v 0 * (ψ * imQ n * star ψ).imI
      + v 1 * (ψ * imQ n * star ψ).imJ + v 2 * (ψ * imQ n * star ψ).imK) := by
  simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  ring

/-- The value on the spinor `1`: `q(1)(v) = (i/2) v · n`. -/
theorem quadratic_one (n v : Fin 3 → ℝ) :
    quadratic n 1 v = Complex.I * (1 / 2) * (v 0 * n 0 + v 1 * n 1 + v 2 * n 2 : ℝ) := by
  apply Complex.ext
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
    ring

/-- A value: for the third basis vector, `q(1)(e₃) = i/2`. -/
theorem quadratic_one_single : quadratic ![0, 0, 1] 1 ![0, 0, 1] = Complex.I / 2 := by
  rw [quadratic_one]
  simp
  ring

/-- A value on the other complex line: for the third basis vector, `q(j)(e₃) = -i/2`.  On the
plane of imaginary quaternions orthogonal to `n` Clifford multiplication by `n` is `i`, not
`-i`, so the sign is opposite to that of `q(1)(e₃)`. -/
theorem quadratic_imQ_single :
    quadratic ![0, 0, 1] (imQ ![0, 1, 0]) ![0, 0, 1] = -Complex.I / 2 := by
  apply Complex.ext
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
    norm_num

/-- The quadratic map vanishes at the zero spinor, and only there (see `quadratic_norm_sq`). -/
theorem quadratic_zero (n v : Fin 3 → ℝ) : quadratic n 0 v = 0 := by
  apply Complex.ext <;> simp [quadratic, spinorInner, clifford]

/-- The quadratic map is additive in the vector. -/
theorem quadratic_add_vector (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v w : Fin 3 → ℝ) :
    quadratic n ψ (v + w) = quadratic n ψ v + quadratic n ψ w := by
  apply Complex.ext <;>
    simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;>
    ring

/-- The quadratic map is homogeneous in the vector. -/
theorem quadratic_smul_vector (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (c : ℝ) (v : Fin 3 → ℝ) :
    quadratic n ψ (c • v) = c * quadratic n ψ v := by
  apply Complex.ext <;>
    simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;>
    ring

/-- Formula (I, 1): the quadratic map in an orthonormal basis. -/
theorem quadratic_eq_sum (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic n ψ v =
      ∑ j, -(1 / 2) * spinorInner n (clifford (Pi.single j 1) ψ) ψ * (v j : ℂ) := by
  apply Complex.ext <;>
    simp [Fin.sum_univ_three, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ,
      imJ_imQ, imK_imQ] <;>
    ring

/-- The quadratic map is homogeneous of degree two over the reals. -/
theorem quadratic_smul (n : Fin 3 → ℝ) (c : ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic n (c • ψ) v = c ^ 2 * quadratic n ψ v := by
  apply Complex.ext <;>
    simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ, sq] <;>
    ring

/-- The quadratic map does not change under multiplication of the spinor by a complex number of
modulus one. -/
theorem quadratic_spinorSMul (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z : ℂ)
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic n (spinorSMul n z ψ) v = quadratic n ψ v := by
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    apply Complex.ext <;> simp <;> nlinarith
  rw [quadratic, quadratic, clifford_spinorSMul, spinorInner_spinorSMul_left n hn,
    spinorInner_spinorSMul_right n hn]
  linear_combination (-(1 / 2) * spinorInner n (clifford v ψ) ψ) * hzz

/-- Proposition (I, 1.2) (ii), second part: the norm of the quadratic map is `|q(ψ)| = |ψ|² / 2`. -/
theorem quadratic_norm_sq (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    ∑ k : Fin 3, (quadratic n ψ (Pi.single k 1)).im ^ 2 = (1 / 4) * normSq ψ ^ 2 := by
  rw [normSq_def']
  simp [Fin.sum_univ_three, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ,
    imJ_imQ, imK_imQ, Pi.single_apply]
  linear_combination ((1 / 4) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) ^ 2) * hn

/-- Formula (I, 3): Clifford multiplication by the imaginary valued form `q(ψ)` is the trace-free
Hermitian map `φ ↦ ⟨φ, ψ⟩ ψ - (1/2) |ψ|² φ`.  Here `c(i α) = i c(v)` for the vector `v` with
coordinates `α (e k)`. -/
theorem clifford_quadratic (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ φ : ℍ[ℝ]) :
    spinorSMul n Complex.I (clifford (fun k => (quadratic n ψ (Pi.single k 1)).im) φ) =
      spinorSMul n (spinorInner n φ ψ) ψ - ((1 / 2) * normSq ψ) • φ := by
  rw [normSq_def']
  ext
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      Pi.single_apply]
    linear_combination (-(1 / 2) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.re
      + ψ.re * (ψ.re * φ.re + ψ.imI * φ.imI + ψ.imJ * φ.imJ + ψ.imK * φ.imK)) * hn
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      Pi.single_apply]
    linear_combination (-(1 / 2) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imI
      + ψ.imI * (ψ.re * φ.re + ψ.imI * φ.imI + ψ.imJ * φ.imJ + ψ.imK * φ.imK)) * hn
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      Pi.single_apply]
    linear_combination (-(1 / 2) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imJ
      + ψ.imJ * (ψ.re * φ.re + ψ.imI * φ.imI + ψ.imJ * φ.imJ + ψ.imK * φ.imK)) * hn
  · simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
      Pi.single_apply]
    linear_combination (-(1 / 2) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imK
      + ψ.imK * (ψ.re * φ.re + ψ.imI * φ.imI + ψ.imJ * φ.imJ + ψ.imK * φ.imK)) * hn

end Quadratic

section Polar

/-- The polarisation restricts to the quadratic map on the diagonal. -/
theorem quadraticPolar_self (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ ψ v = quadratic n ψ v := by
  apply Complex.ext <;>
    simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ] <;>
    ring

/-- Mathlib's polar form of the quadratic map, `q(ψ + φ) - q(ψ) - q(φ)`, is twice the
polarisation. -/
theorem polar_quadratic (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    QuadraticMap.polar (quadratic n) ψ φ = 2 • quadraticPolar n ψ φ := by
  ext v
  apply Complex.ext <;>
    simp [QuadraticMap.polar, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ,
      imI_imQ, imJ_imQ, imK_imQ] <;>
    ring

/-- Formula (I, 2): `q(ψ, φ) = -(1/2) i Im ⟨c(e j) ψ, φ⟩ e^j`, evaluated on a vector. -/
theorem quadraticPolar_apply (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ φ v =
      -(1 / 2) * Complex.I * ((spinorInner n (clifford v ψ) φ).im : ℂ) := by
  apply Complex.ext <;>
    simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ] <;>
    ring

/-- The polarisation is symmetric. -/
theorem quadraticPolar_comm (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n ψ φ v = quadraticPolar n φ ψ v := by
  apply Complex.ext <;>
    simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ] <;>
    ring

/-- The polarisation is additive in the first spinor. -/
theorem quadraticPolar_add_left (n : Fin 3 → ℝ) (ψ ψ' φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n (ψ + ψ') φ v = quadraticPolar n ψ φ v + quadraticPolar n ψ' φ v := by
  apply Complex.ext <;>
    simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ] <;>
    ring

/-- The polarisation is real homogeneous in the first spinor. -/
theorem quadraticPolar_smul_left (n : Fin 3 → ℝ) (c : ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar n (c • ψ) φ v = c * quadraticPolar n ψ φ v := by
  apply Complex.ext <;>
    simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ] <;>
    ring

/-- A value on the diagonal: `q(1, 1)(e₃) = i/2` for the third basis vector. -/
theorem quadraticPolar_one_one : quadraticPolar ![0, 0, 1] 1 1 ![0, 0, 1] = Complex.I / 2 := by
  rw [quadraticPolar_self, quadratic_one_single]

/-- A value off the diagonal: `q(1, j)(e₁) = i/2` for the third basis vector. -/
theorem quadraticPolar_one_imQ :
    quadraticPolar ![0, 0, 1] 1 (imQ ![0, 1, 0]) ![1, 0, 0] = Complex.I / 2 := by
  apply Complex.ext
  · simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ]
  · simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ,
      imK_imQ]
    ring

/-- Proposition (I, 1.2) (i): the scalar product of `a = i α` with `q(ψ, φ)` is
`(1/2) Re ⟨c(a) ψ, φ⟩`, where `c(i α) = i c(α)`. -/
theorem quadraticPolar_inner (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (α : Fin 3 → ℝ) :
    ∑ k, α k * (quadraticPolar n ψ φ (Pi.single k 1)).im =
      (1 / 2) * (spinorInner n (spinorSMul n Complex.I (clifford α ψ)) φ).re := by
  simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ,
    imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
  ring

/-- Proposition (I, 1.2) (ii): `|q(ψ, φ)|² = (1/4) (|ψ|² |φ|² - (Re ⟨i ψ, φ⟩)²)`. -/
theorem quadraticPolar_norm_sq (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (ψ φ : ℍ[ℝ]) :
    ∑ k : Fin 3, (quadraticPolar n ψ φ (Pi.single k 1)).im ^ 2 =
      (1 / 4) * (normSq ψ * normSq φ - (spinorInner n (spinorSMul n Complex.I ψ) φ).re ^ 2) := by
  rw [normSq_def', normSq_def']
  simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ,
    imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
  linear_combination ((1 / 4) * (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2)
    * (φ.re ^ 2 + φ.imI ^ 2 + φ.imJ ^ 2 + φ.imK ^ 2)) * hn

/-- The expansion of a spinor in the orthogonal real basis `i ψ, c(e₁) i ψ, c(e₂) i ψ, c(e₃) i ψ`
used in the proof of Proposition (I, 1.2): the last three coordinates are given by `q(ψ, φ)`. -/
theorem normSq_smul_eq_quadraticPolar (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (ψ φ : ℍ[ℝ]) :
    normSq ψ • φ =
      (spinorInner n (spinorSMul n Complex.I ψ) φ).re • spinorSMul n Complex.I ψ +
        ∑ k, (2 * (quadraticPolar n ψ φ (Pi.single k 1)).im) •
          clifford (Pi.single k 1) (spinorSMul n Complex.I ψ) := by
  rw [normSq_def']
  ext
  · simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford,
      re_imQ, imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
    linear_combination (-(ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.re) * hn
  · simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford,
      re_imQ, imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
    linear_combination (-(ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imI) * hn
  · simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford,
      re_imQ, imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
    linear_combination (-(ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imJ) * hn
  · simp [Fin.sum_univ_three, quadraticPolar, quadratic, spinorInner, spinorSMul, clifford,
      re_imQ, imI_imQ, imJ_imQ, imK_imQ, Pi.single_apply]
    linear_combination (-(ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) * φ.imK) * hn

/-- Proposition (I, 1.2) (iii): for `ψ ≠ 0`, the spinor `φ` lies in the kernel of `q(ψ, ·)` if
and only if it is a multiple of `ψ` by an imaginary number. -/
theorem quadraticPolar_eq_zero_iff (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (ψ φ : ℍ[ℝ]) (hψ : ψ ≠ 0) :
    (∀ v, quadraticPolar n ψ φ v = 0) ↔ ∃ t : ℝ, φ = spinorSMul n (t * Complex.I) ψ := by
  constructor
  · intro h
    have key := normSq_smul_eq_quadraticPolar n hn ψ φ
    simp only [h, Complex.zero_im, mul_zero, zero_smul, Finset.sum_const_zero, add_zero] at key
    have hN : normSq ψ ≠ 0 := fun h0 => hψ (normSq_eq_zero.mp h0)
    refine ⟨(spinorInner n (spinorSMul n Complex.I ψ) φ).re / normSq ψ, ?_⟩
    have h2 : φ = ((spinorInner n (spinorSMul n Complex.I ψ) φ).re / normSq ψ) •
        spinorSMul n Complex.I ψ := by
      rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hN, one_smul]
    have h3 : ∀ t : ℝ, spinorSMul n (t * Complex.I) ψ = t • spinorSMul n Complex.I ψ := by
      intro t
      ext <;> simp [spinorSMul]
    rw [h3]
    exact h2
  · rintro ⟨t, rfl⟩ v
    apply Complex.ext <;>
      simp [quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ,
        imJ_imQ, imK_imQ] <;>
      ring

/-- The matrix of formula (I, 3) in the unitary basis `1, j`: for `ψ` with coordinates `(α, β)`,
Clifford multiplication by `q(ψ)` has the matrix with rows `(|α|² - |β|², 2 α conj β) / 2` and
`(2 conj α β, |β|² - |α|²) / 2`. -/
theorem clifford_quadratic_pauliSpinor (z w : Fin 2 → ℂ) :
    spinorSMul ![0, 0, 1] Complex.I
        (clifford (fun k => (quadratic ![0, 0, 1] (pauliSpinor z) (Pi.single k 1)).im)
          (pauliSpinor w)) =
      pauliSpinor (((1 / 2 : ℂ) •
        (!![z 0 * (starRingEnd ℂ) (z 0) - z 1 * (starRingEnd ℂ) (z 1),
              2 * z 0 * (starRingEnd ℂ) (z 1);
            2 * (starRingEnd ℂ) (z 0) * z 1,
              z 1 * (starRingEnd ℂ) (z 1) - z 0 * (starRingEnd ℂ) (z 0)] :
          Matrix (Fin 2) (Fin 2) ℂ)).mulVec w) := by
  ext <;> simp [quadratic, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ,
    re_pauliSpinor, imI_pauliSpinor, imJ_pauliSpinor, imK_pauliSpinor, dotProduct,
    Fin.sum_univ_two, Pi.single_apply] <;> ring

end Polar

end SeibergWitten
