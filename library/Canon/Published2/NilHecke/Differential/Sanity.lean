import Canon.Lemmas.Links2.NilHecke.Differential
import Canon.Published2.NilHecke.Differential
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# Tests for the differentials of the nilHecke algebra

The map `∂_a` is the only derivation with its values on dots and crossings, and the differential of
every p-DG nilHecke algebra with parameter `a`.  In characteristic `p` its `p`-th iterate is zero
for residues `a`; over the rational numbers no iterate is.
-/

namespace Published2.NilHecke.DifferentialSanity

open _root_.NilHecke

/-- Value. For `a = 1` the crossing `δ` of two strands goes to `1 - 2 x δ`. -/
theorem differential_one_crossing :
    differential (1 : ℚ) (crossing ℚ (0 : Fin (2 - 1))) =
      1 - 2 • (dot ℚ (0 : Fin 2) * crossing ℚ (0 : Fin (2 - 1))) := by
  rw [differential_crossing, map_one, sub_self, zero_smul, add_zero, one_add_one_eq_two,
    ofNat_smul_eq_nsmul]
  rfl

/-- Property. The map `∂_a` is characterised by the Leibniz rule and its values on the dots and the
crossings. -/
theorem eq_differential_iff {k : Type*} [CommRing k] {n : ℕ} (a : k)
    (D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n) :
    D = differential a ↔ (∀ y z, D (y * z) = D y * z + y * D z) ∧
      (∀ i, D (dot k i) = dot k i ^ 2) ∧
        ∀ j, D (crossing k j) = algebraMap k _ a -
          (a + 1) • (dot k (leftStrand j) * crossing k j) +
            (a - 1) • (dot k (rightStrand j) * crossing k j) := by
  refine ⟨?_, fun h => eq_differential a h.1 h.2.1 h.2.2⟩
  rintro rfl
  exact ⟨isLeibniz_differential a, differential_dot a, differential_crossing a⟩

/-- Agreement. In a p-DG nilHecke algebra with parameter `a` the differential is `∂_a`. -/
theorem d_eq_differential {k : Type*} [CommRing k] {p n : ℕ} {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (h : IsNilHeckePDG a A φ) (z : StrandAlgebra k n) :
    A.d (φ z) = φ (differential a z) := by
  have hD : φ.symm.toLinearMap ∘ₗ A.d ∘ₗ φ.toLinearMap = differential a := by
    refine eq_differential a (fun y z => ?_) (fun i => ?_) fun j => ?_
    · simp [A.isPDGAlgebra.leibniz _ _]
    · simp [h.d_dot]
    · simp [h.d_crossing]
  rw [← hD]
  simp

/-- Property. In characteristic `p` the `p`-th iterate of `∂_a` is zero for a residue `a`. -/
theorem differential_pow_eq_zero {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (n a : ℕ) : differential (n := n) (a : k) ^ p = 0 :=
  differential_pow_char p a

/-- Non-example. Over the rational numbers no iterate of `∂_a` is zero. -/
theorem differential_pow_ne_zero (a : ℚ) (m : ℕ) : differential (n := 1) a ^ m ≠ 0 := by
  intro h
  obtain ⟨ρ, -, hdot, -⟩ := exists_strandRep ℚ 1
  have hx := iterate_derivation_of_sq (isLeibniz_differential a) (differential_dot a (0 : Fin 1)) m
  have h1 := LinearMap.congr_fun (congrArg ρ hx) (1 : MvPolynomial (Fin 1) ℚ)
  rw [h, LinearMap.zero_apply, map_zero, map_nsmul, map_pow, hdot, LinearMap.pow_mulLeft,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at h1
  exact smul_ne_zero m.factorial_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) h1.symm

end Published2.NilHecke.DifferentialSanity
