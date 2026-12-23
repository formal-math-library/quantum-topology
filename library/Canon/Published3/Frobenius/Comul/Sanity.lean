import Canon.Lemmas.Khovanov.Frobenius
import Canon.Lemmas.Links3.Frobenius.Comul
import Canon.Published3.Frobenius.Comul
import Canon.Published3.Frobenius.Structures

/-!
# Tests of the comultiplication of a Frobenius algebra

* It is linear for the multiplication on the left of the first factor, and for the multiplication on
  the right of the second one.
* It is the comultiplication that the library attaches to the counit.
* For the algebra `k[ε]` of Khovanov it is the comultiplication of Khovanov's link homology.
* Values: for the matrices with the trace, `E i j ↦ ∑ l, E i l ⊗ E l j`; for the one-dimensional
  Frobenius algebra `S_l`, `x ↦ l x (1 ⊗ 1)`.
-/

namespace Published3.Frobenius.ComulTests

open scoped TensorProduct DualNumber

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : Algebra.FrobeniusStructure k A)

/-- The comultiplication is a map of bimodules for the outer actions on `A ⊗ A`. -/
theorem comul_mul_mul (a b c : A) :
    comul F (a * b * c) = (a ⊗ₜ[k] (1 : A)) * comul F b * ((1 : A) ⊗ₜ[k] c) := by
  have h (x : A) : comul F x = F.copairing * ((1 : A) ⊗ₜ[k] x) := F.isBimoduleCentral x
  rw [h b, ← mul_assoc, F.isBimoduleCentral a, h, mul_assoc, mul_assoc]
  simp [mul_assoc]

/-- It is the comultiplication of the library for the counit. -/
theorem frobeniusComul_counit : LinearMap.frobeniusComul F.counit = comul F :=
  LinearMap.ext (frobeniusComul_apply ⟨F.isBimoduleCentral, F.lid_rTensor_copairing,
    F.rid_lTensor_copairing⟩)

/-- The comultiplication of `S_l` is `x ↦ l x (1 ⊗ 1)`. -/
theorem comul_groundRing (l : kˣ) (x : k) :
    comul (groundRing l) x = ((l : k) * x) • ((1 : k) ⊗ₜ[k] (1 : k)) := by
  change (x ⊗ₜ[k] (1 : k)) * ((l : k) • ((1 : k) ⊗ₜ[k] (1 : k))) = _
  rw [mul_smul_comm, ← Algebra.TensorProduct.one_def, mul_one, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]

/-- The comultiplication of the matrices with the trace is `E i j ↦ ∑ l, E i l ⊗ E l j`. -/
theorem comul_matrix {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    comul (matrix k n) (Matrix.single i j 1) =
      ∑ l, Matrix.single i l (1 : k) ⊗ₜ[k] Matrix.single l j (1 : k) :=
  _root_.Frobenius.MatrixWitness.single_tmul_one_mul_copairing i j 1

/-- The products of `a + b x` with `1 ⊗ x + x ⊗ 1` on either side, for an element `x` of square
zero. -/
theorem mul_tmul_add_tmul {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {x : A} (hx : x * x = 0)
    (a b : k) :
    ((a • 1 + b • x) ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] x + x ⊗ₜ[k] 1) =
        a • ((1 : A) ⊗ₜ[k] x + x ⊗ₜ[k] 1) + b • (x ⊗ₜ[k] x) ∧
      ((1 : A) ⊗ₜ[k] x + x ⊗ₜ[k] 1) * ((1 : A) ⊗ₜ[k] (a • 1 + b • x)) =
        a • ((1 : A) ⊗ₜ[k] x + x ⊗ₜ[k] 1) + b • (x ⊗ₜ[k] x) := by
  constructor
  · simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', add_mul, mul_add, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hx, TensorProduct.zero_tmul, smul_zero,
      add_zero, smul_add]
    abel
  · simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, add_mul, mul_add, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hx, TensorProduct.tmul_zero, zero_add,
      smul_add]

/-- Khovanov's algebra `k[ε]` has a Frobenius structure with the counit `1 ↦ 0`, `ε ↦ 1`, and its
comultiplication is Khovanov's. -/
theorem exists_comul_eq_khovanov (k : Type*) [CommRing k] :
    ∃ F : Algebra.FrobeniusStructure k k[ε],
      F.counit = KhovanovB.counit k ∧ comul F = KhovanovB.comul k := by
  have h (w : k[ε]) : (w ⊗ₜ[k] (1 : k[ε])) * KhovanovB.comul k 1 = KhovanovB.comul k w ∧
      KhovanovB.comul k 1 * ((1 : k[ε]) ⊗ₜ[k] w) = KhovanovB.comul k w := by
    have hw : w = w.fst • (1 : k[ε]) + w.snd • (ε : k[ε]) := by ext <;> simp
    rw [KhovanovB.comul_apply w, KhovanovB.comul_one]
    have := mul_tmul_add_tmul (A := k[ε]) DualNumber.eps_mul_eps w.fst w.snd
    rwa [← hw] at this
  exact ⟨{
    counit := KhovanovB.counit k
    copairing := KhovanovB.comul k 1
    isBimoduleCentral := fun w => (h w).1.trans (h w).2.symm
    lid_rTensor_copairing := by simp [KhovanovB.comul_one]
    rid_lTensor_copairing := by simp [KhovanovB.comul_one] }, rfl, LinearMap.ext fun w => (h w).1⟩

end Published3.Frobenius.ComulTests
