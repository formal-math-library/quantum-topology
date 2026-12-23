import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Admissible
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.QuantumSixJ
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quantum factorials and the weights of a coloured tetrahedron

Quantum integers and factorials below `r` do not vanish, and the twelve differences of
quadrilateral and face sums of an admissible six-tuple are the deficits of its four triangles. With
all colours `0` every weight is `1`.
-/

namespace Canon

open Finset

variable {K : Type*} [Field K] (q : Kˣ)

variable {q}

/-- Quantum integers below `r` are non-zero at a primitive `r`-th root `q²`. -/
theorem qInt_ne_zero_of_isPrimitiveRoot {r : ℕ} (hq : IsPrimitiveRoot (q ^ 2) r) {n : ℕ}
    (h0 : n ≠ 0) (hn : n < r) : qInt q (n : ℤ) ≠ 0 :=
  qInt_ne_zero q fun h => hq.pow_ne_one_of_pos_of_lt h0 hn <|
    Units.ext (by simpa [pow_mul] using h)

theorem qFactorial_ne_zero {r : ℕ} (hq : IsPrimitiveRoot (q ^ 2) r) {n : ℕ} (hn : n < r) :
    qFactorial q n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => qInt_ne_zero_of_isPrimitiveRoot hq
      (Nat.succ_ne_zero j) ?_
  have := Finset.mem_range.mp hj
  omega

theorem quadSums_sub_faceSums_prod {r i j k l m n : ℕ}
    (h : IsAdmissibleSextuple r i j k l m n) (f : ℕ → K) :
    ∏ b, ∏ a, f (quadSums i j k l m n b - faceSums i j k l m n a) =
      (f ((i + j - k) / 2) * f ((j + k - i) / 2) * f ((k + i - j) / 2)) *
        (f ((j + l - n) / 2) * f ((l + n - j) / 2) * f ((n + j - l) / 2)) *
        (f ((i + m - n) / 2) * f ((m + n - i) / 2) * f ((n + i - m) / 2)) *
        (f ((k + l - m) / 2) * f ((l + m - k) / 2) * f ((m + k - l) / 2)) := by
  obtain ⟨⟨-, -, ⟨x₁, h₁⟩, -⟩, ⟨-, -, ⟨x₂, h₂⟩, -⟩, ⟨-, -, ⟨x₃, h₃⟩, -⟩, ⟨-, -, ⟨x₄, h₄⟩, -⟩⟩ := h
  simp only [Fin.prod_univ_three, Fin.prod_univ_four, quadSums, faceSums, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have e00 : (i + j + l + m) / 2 - (i + j + k) / 2 = (l + m - k) / 2 := by omega
  have e01 : (i + j + l + m) / 2 - (i + m + n) / 2 = (j + l - n) / 2 := by omega
  have e02 : (i + j + l + m) / 2 - (j + l + n) / 2 = (i + m - n) / 2 := by omega
  have e03 : (i + j + l + m) / 2 - (k + l + m) / 2 = (i + j - k) / 2 := by omega
  have e10 : (i + k + l + n) / 2 - (i + j + k) / 2 = (l + n - j) / 2 := by omega
  have e11 : (i + k + l + n) / 2 - (i + m + n) / 2 = (k + l - m) / 2 := by omega
  have e12 : (i + k + l + n) / 2 - (j + l + n) / 2 = (k + i - j) / 2 := by omega
  have e13 : (i + k + l + n) / 2 - (k + l + m) / 2 = (n + i - m) / 2 := by omega
  have e20 : (j + k + m + n) / 2 - (i + j + k) / 2 = (m + n - i) / 2 := by omega
  have e21 : (j + k + m + n) / 2 - (i + m + n) / 2 = (j + k - i) / 2 := by omega
  have e22 : (j + k + m + n) / 2 - (j + l + n) / 2 = (m + k - l) / 2 := by omega
  have e23 : (j + k + m + n) / 2 - (k + l + m) / 2 = (n + j - l) / 2 := by omega
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23]
  ring

theorem colorWeight_zero (q : Kˣ) : colorWeight q 0 = 1 := by simp [colorWeight, qInt, qNat]

/-- The trihedral coefficient of an admissible triple does not vanish when `q²` is a primitive
`r`-th root of unity. -/
theorem thetaCoefficient_ne_zero {q : Kˣ} {r i j k : ℕ} (hq : IsPrimitiveRoot (q ^ 2) r)
    (h : IsAdmissibleTriple r i j k) (hr : 2 ≤ r) : thetaCoefficient q i j k ≠ 0 := by
  simp only [IsAdmissibleTriple, Nat.even_iff] at h
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) <;>
  exact qFactorial_ne_zero hq (by omega)

theorem thetaCoefficient_zero (q : Kˣ) : thetaCoefficient q 0 0 0 = 1 := by
  simp [thetaCoefficient, qFactorial, qInt, qNat]

theorem tetrahedralCoefficient_zero (q : Kˣ) : tetrahedralCoefficient q 0 0 0 0 0 0 = 1 := by
  simp only [tetrahedralCoefficient, quantumSixJ,
    show Finset.univ.sup (faceSums 0 0 0 0 0 0) = 0 from rfl,
    show Finset.univ.inf' Finset.univ_nonempty (quadSums 0 0 0 0 0 0) = 0 from rfl,
    Finset.Icc_self, Finset.sum_singleton]
  simp [faceSums, quadSums, qFactorial, qInt, qNat, Fin.prod_univ_four, Fin.prod_univ_three]

/-- At level `1` the only colour is `0`. -/
theorem GluedTriangulation.admissibleColorings_one {M : Type*} [TopologicalSpace M]
    (T : GluedTriangulation M) :
    T.admissibleColorings 1 = {0} ∧ T.so3AdmissibleColorings 1 = {0} := by
  classical
  have h : T.admissibleColorings 1 = {0} := Finset.Subset.antisymm
    (fun c hc => Finset.mem_singleton.mpr
      (funext fun e => Nat.le_zero.mp ((Finset.mem_filter.mp hc).2.1 e)))
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_Iic.mpr (Nat.zero_le _), fun _ => Nat.zero_le _,
        fun _ => by simp [IsAdmissibleSextuple, IsAdmissibleTriple]⟩))
  exact ⟨h, by rw [so3AdmissibleColorings, h, Finset.filter_singleton, if_pos fun _ => ⟨0, rfl⟩]⟩

end Canon
