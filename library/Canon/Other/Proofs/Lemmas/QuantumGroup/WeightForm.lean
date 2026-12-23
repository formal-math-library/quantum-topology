import Canon.Other.Proofs.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lemmas on the invariant form of the weight lattice
-/

noncomputable section

open Matrix Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
lemma dotMatrix_transpose : D.dotMatrixᵀ = D.dotMatrix := by
  ext i j; simp [dotMatrix, D.dot_comm i j]

lemma IsFiniteType.isUnit_dotMatrix (h : D.IsFiniteType) :
    open scoped Classical in IsUnit D.dotMatrix := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  set B : Matrix I I ℤ := Matrix.of D.dot
  have hB : D.dotMatrix = (Int.castRingHom ℚ).mapMatrix B := rfl
  rw [hB, ← RingHom.map_det] at hd
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (Int.cast_eq_zero.1 hd : B.det = 0)
  set x := Finsupp.equivFunOnFinite.symm v
  refine (h.2 x fun hx => hv ?_).ne' ?_
  · rw [← Finsupp.equivFunOnFinite.apply_symm_apply v]
    exact (congrArg Finsupp.equivFunOnFinite hx).trans rfl
  · have : D.form x x = v ⬝ᵥ (B *ᵥ v) := by
      rw [CartanDatum.form, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [x, B, linearCombination_apply, Finsupp.sum_fintype, Matrix.mulVec, dotProduct,
        Finset.mul_sum, mul_comm]
    rw [this, hv0, dotProduct_zero]

lemma weightForm_comm (μ ν : I → ℤ) : D.weightForm μ ν = D.weightForm ν μ := by
  classical
  rw [weightForm, weightForm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
    transpose_nonsing_inv, dotMatrix_transpose]

lemma symmetriserGcd_dvd (D : CartanDatum I) (i : I) : D.symmetriserGcd ∣ D.d i :=
  Finset.gcd_dvd (Finset.mem_univ i)

lemma symmetriserGcd_pos [Nonempty I] (D : CartanDatum I) : 0 < D.symmetriserGcd :=
  let ⟨i⟩ := ‹Nonempty I›
  Nat.pos_of_dvd_of_pos (D.symmetriserGcd_dvd i) (D.d_pos i)

lemma symmetriserGcd_eq_one {D : CartanDatum I} (i : I) (hi : D.d i = 1) :
    D.symmetriserGcd = 1 :=
  Nat.dvd_one.1 (hi ▸ D.symmetriserGcd_dvd i)

lemma IsFiniteType.weightForm_rootHom (h : D.IsFiniteType) (μ : I → ℤ) (x : I →₀ ℤ) :
    D.weightForm μ (D.weightLattice.rootHom x) = D.weightPairing μ x / D.symmetriserGcd := by
  classical
  have : (fun i => (D.d i * D.weightLattice.rootHom x i : ℚ)) =
      D.dotMatrix *ᵥ fun j => (x j : ℚ) := by
    ext i
    rw [RootDatum.rootHom, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Matrix.mulVec, dotProduct, dotMatrix, weightLattice, dot, Finset.mul_sum, mul_comm,
      mul_left_comm, mul_assoc]
  rw [weightForm, this, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1
    h.isUnit_dotMatrix), one_mulVec, weightPairing, linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp [dotProduct, mul_comm]

lemma IsFiniteType.weightForm_root (h : D.IsFiniteType) (μ : I → ℤ) (j : I) :
    D.weightForm μ (D.weightLattice.root j) = D.d j * μ j / D.symmetriserGcd := by
  have := h.weightForm_rootHom μ (single j 1)
  simpa using this

lemma exists_mul_weightForm_eq (D : CartanDatum I) :
    ∃ L : ℕ, 0 < L ∧ ∀ μ ν : I → ℤ, ∃ n : ℤ, (L : ℚ) * D.weightForm μ ν = n := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun μ ν => ⟨0, by simp [weightForm, dotProduct]⟩⟩
  set L₀ : ℕ := ∏ i, ∏ j, ((D.dotMatrix⁻¹) i j).den
  refine ⟨D.symmetriserGcd * L₀, Nat.mul_pos D.symmetriserGcd_pos
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _), fun μ ν => ?_⟩
  set L : ℕ := ∏ i, ∏ j, ((D.dotMatrix⁻¹) i j).den
  have hc : ∀ i j, (L : ℚ) * (D.dotMatrix⁻¹) i j ∈ (Int.castRingHom ℚ).range := fun i j => by
    obtain ⟨c, hc⟩ : ((D.dotMatrix⁻¹) i j).den ∣ L :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, ((D.dotMatrix⁻¹) i j).den) (Finset.mem_univ i))
    refine ⟨((D.dotMatrix⁻¹) i j).num * c, ?_⟩
    rw [hc, eq_intCast]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  have hsum : ((D.symmetriserGcd * L : ℕ) : ℚ) * D.weightForm μ ν ∈
      (Int.castRingHom ℚ).range := by
    have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
    rw [weightForm, Nat.cast_mul, mul_assoc, mul_left_comm, mul_div_cancel₀ _ hg]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => ?_
    rw [show (L : ℚ) * ((D.d i : ℚ) * μ i * ((D.dotMatrix⁻¹) i j * ((D.d j : ℚ) * ν j))) =
      ((D.d i * μ i * (D.d j * ν j) : ℤ) : ℚ) * ((L : ℚ) * (D.dotMatrix⁻¹) i j) by
        push_cast; ring]
    exact Subring.mul_mem _ ⟨_, rfl⟩ (hc i j)
  obtain ⟨n, hn⟩ := hsum
  exact ⟨n, by simpa using hn.symm⟩

lemma weightDenominator_pos : 0 < D.weightDenominator :=
  (Nat.sInf_mem (exists_mul_weightForm_eq D)).1

/-- The exponent is `L (λ | μ)`. -/
lemma weightExponent_cast (μ ν : I → ℤ) :
    (D.weightExponent μ ν : ℚ) = D.weightDenominator * D.weightForm μ ν := by
  obtain ⟨n, hn⟩ := (Nat.sInf_mem (exists_mul_weightForm_eq D)).2 μ ν
  rw [weightExponent, show (D.weightDenominator : ℚ) * D.weightForm μ ν = n from hn,
    Rat.num_intCast]

end Canon.CartanDatum

end
