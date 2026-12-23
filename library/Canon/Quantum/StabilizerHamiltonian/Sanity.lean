import Canon.Quantum.StabilizerHamiltonian
import Canon.Quantum.CSSCode.Sanity
import Canon.Quantum.DensityMatrix.Sanity
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.Support.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Tests for local Hamiltonians and stabilizer Hamiltonians

The Hamiltonian of a sparse CSS code is a stabilizer Hamiltonian, and so is a local Hamiltonian.
Weight, number of terms, positivity and the upper bound on the terms are each tested by a failure,
and a check of weight `3` needs locality `3`. A `Z` check costs one on the bit strings that violate
it, so the energy of a bit string is the number of violated checks, and a stabilizer Hamiltonian
has zero ground energy. For checks of `X` or `Z` type commuting and having
a common fixed vector are the same, so either clause could be left out.
-/

namespace Quantum.StabilizerHamiltonianTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamiltonian of a sparse CSS code is a stabilizer Hamiltonian. -/
theorem isStabilizerHamiltonian_css {n mX mZ w : ℕ} (C : CSSCode n mX mZ) (h : C.IsSparse w) :
    IsStabilizerHamiltonian w (mX + mZ) C.hamiltonian := by
  obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_forall_string_eq_self (fun a => C.HX a) (fun b => C.HZ b)
    (CSSCodeTest.row_dotProduct_row C)
  refine ⟨Fin.append (fun a => pauliXString (C.HX a)) (fun b => pauliZString (C.HZ b)),
    fun j => ?_, fun i j => ?_, ⟨ψ, h0, fun j => ?_⟩, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · exact ⟨C.HX a, h.rowX a, .inl (by simp)⟩
    · exact ⟨C.HZ b, h.rowZ b, .inr (by simp)⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j <;> simp
    · exact commute_pauliXString _ _
    · exact commute_pauliXString_pauliZString (CSSCodeTest.row_dotProduct_row C a b')
    · exact (commute_pauliXString_pauliZString (CSSCodeTest.row_dotProduct_row C a' b)).symm
    · exact commute_pauliZString _ _
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [hX, hZ]
  · simp [CSSCode.hamiltonian, CSSCode.term, Fin.sum_univ_add, Fintype.sum_sum_type]

/-- The zero-energy state of a stabilizer Hamiltonian is an eigenvector for the value `0`. -/
theorem exists_eq_zero {k m : ℕ}
    {H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsStabilizerHamiltonian k m H) : ∃ ψ, ψ ≠ 0 ∧ H ψ = 0 := by
  obtain ⟨g, -, -, ⟨ψ, h0, hψ⟩, rfl⟩ := h
  exact ⟨ψ, h0, by simp [hψ]⟩

/-- A stabilizer Hamiltonian is a local Hamiltonian with the same locality. -/
theorem isQubitLocalHamiltonian_of_stabilizer {k m : ℕ}
    {H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsStabilizerHamiltonian k m H) : IsQubitLocalHamiltonian k m H := by
  obtain ⟨g, hg, -, -, rfl⟩ := h
  refine ⟨fun j => (2⁻¹ : ℂ) • (1 - g j), fun j => ?_, rfl⟩
  obtain ⟨c, hc, hP⟩ := hg j
  have hsq : g j * g j = 1 ∧ star (g j) = g j := by
    rcases hP with h | h <;> rw [h]
    · exact ⟨pauliXString_mul_self c, star_pauliXString c⟩
    · exact ⟨pauliZString_mul_self c, star_pauliZString c⟩
  have proj : ∀ P : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
      P * P = 1 → star P = P → IsStarProjection ((2⁻¹ : ℂ) • (1 - P)) := by
    intro P hP hs
    refine ⟨ContinuousLinearMap.ext fun ψ => ?_, ?_⟩
    · have h : P (P ψ) = ψ := DFunLike.congr_fun hP ψ
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (ψ - P ψ) - P ((2⁻¹ : ℂ) • (ψ - P ψ))) =
        (2⁻¹ : ℂ) • (ψ - P ψ)
      rw [map_smul, map_sub, h]
      module
    · simp only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hs ⊢
      rw [← ContinuousLinearMap.star_eq_adjoint] at hs ⊢
      simp [hs]
  have hp := proj _ hsq.1 hsq.2
  refine ⟨ContinuousLinearMap.IsPositive.of_isStarProjection hp,
    ContinuousLinearMap.IsPositive.of_isStarProjection hp.one_sub,
    Finset.univ.filter fun i => c i ≠ 0, by simpa [hammingNorm] using hc, ?_⟩
  rw [supportedOn_iff_commute]
  intro i hi
  have hz : (Pi.single i 1 : ι → ZMod 2) ⬝ᵥ c = 0 := by
    simp at hi
    simp [hi]
  have key : ∀ Q : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
      Commute Q (g j) → Commute Q ((2⁻¹ : ℂ) • (1 - g j)) := fun Q h =>
    ((Commute.one_right Q).sub_right h).smul_right _
  constructor <;> refine key _ ?_
  · rw [pauliX_eq_pauliXString]
    rcases hP with h | h <;> rw [h]
    · exact commute_pauliXString _ _
    · exact commute_pauliXString_pauliZString hz
  · rw [pauliZ_eq_pauliZString]
    rcases hP with h | h <;> rw [h]
    · exact (commute_pauliXString_pauliZString (by rwa [dotProduct_comm] at hz)).symm
    · exact commute_pauliZString _ _

/-- A single check `Z Z Z` on three qubits has locality three. -/
theorem isStabilizerHamiltonian_zzz :
    IsStabilizerHamiltonian 3 1
      ((2⁻¹ : ℂ) • (1 - pauliZString (fun _ : Fin 3 => (1 : ZMod 2)))) := by
  refine ⟨fun _ => pauliZString fun _ => 1, fun _ => ⟨fun _ => 1, by decide, .inr rfl⟩,
    fun _ _ => Commute.refl _, ⟨EuclideanSpace.single 0 1, fun h => ?_, fun _ => ?_⟩, by simp⟩
  · simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3 → ZMod 2) => v.ofLp 0) h
  · simp [pauliZString_apply_single]

/-- It is no local Hamiltonian of locality two with one term. -/
theorem not_isQubitLocalHamiltonian_zzz :
    ¬ IsQubitLocalHamiltonian 2 1
      ((2⁻¹ : ℂ) • (1 - pauliZString (fun _ : Fin 3 => (1 : ZMod 2)))) := by
  rintro ⟨h, hh, heq⟩
  obtain ⟨-, -, S, hS, hsupp⟩ := hh 0
  obtain ⟨f, hf⟩ : ∃ f, f ∉ S := by
    by_contra hc
    push Not at hc
    simp [Finset.eq_univ_of_forall hc] at hS
  simp only [Fin.sum_univ_one] at heq
  rw [← heq] at hsupp
  have hcom := ((supportedOn_iff_commute S _).1 hsupp f hf).1
  have happ := congrArg (fun v : EuclideanSpace ℂ (Fin 3 → ZMod 2) => v.ofLp (Pi.single f 1))
    (DFunLike.congr_fun hcom.eq (EuclideanSpace.single 0 1))
  simp only [pauliX_eq_pauliXString, mul_apply_eq_comp, smul_apply, sub_apply, one_apply_eq_self,
    pauliXString_apply_single, pauliZString_apply_single, map_smul, map_sub] at happ
  fin_cases f <;> simp (decide := true) [PiLp.single_apply] at happ <;> norm_num at happ

/-- Locality zero leaves only the checks equal to the identity. -/
theorem eq_zero_of_isStabilizerHamiltonian_zero {m : ℕ}
    {H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsStabilizerHamiltonian 0 m H) : H = 0 := by
  obtain ⟨g, hg, -, -, rfl⟩ := h
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc, hP⟩ := hg j
  have hc0 : c = 0 := hammingNorm_eq_zero.1 (Nat.le_zero.1 hc)
  rcases hP with h | h <;> simp [h, hc0, pauliXString_zero, pauliZString_zero]

/-- A non-zero operator is no stabiliser Hamiltonian of locality zero. -/
theorem not_isStabilizerHamiltonian_zero_one (m : ℕ) :
    ¬ IsStabilizerHamiltonian 0 m
      (1 : EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 → ZMod 2)) :=
  fun h => one_ne_zero (eq_zero_of_isStabilizerHamiltonian_zero h)

/-- A Hamiltonian without terms is the empty sum, the zero operator. -/
theorem isQubitLocalHamiltonian_no_term_iff (k : ℕ)
    (H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsQubitLocalHamiltonian k 0 H ↔ H = 0 :=
  ⟨fun ⟨h, _, hH⟩ => by simpa using hH, fun hH => ⟨Fin.elim0, fun j => j.elim0, by simp [hH]⟩⟩

/-- The terms are at most one and at least zero. -/
theorem not_isQubitLocalHamiltonian_bounds :
    ¬ IsQubitLocalHamiltonian 1 1
        ((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] _)) ∧
      ¬ IsQubitLocalHamiltonian 1 1
        (-(1 : EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] _)) := by
  constructor <;> rintro ⟨h, hh, heq⟩ <;> obtain ⟨hp, hq, -⟩ := hh 0 <;>
    simp only [Fin.sum_univ_one] at heq <;> rw [← heq] at hp hq
  · have := hq.re_inner_nonneg_left (EuclideanSpace.single 0 1)
    simp [inner_sub_left, inner_smul_left] at this
  · have := hp.re_inner_nonneg_left (EuclideanSpace.single 0 1)
    simp at this
    norm_num at this

/-- Fewer qubits than the locality are no obstacle for a local Hamiltonian. -/
theorem isQubitLocalHamiltonian_one_qubit :
    IsQubitLocalHamiltonian 5 1
      (0 : EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 → ZMod 2)) :=
  ⟨fun _ => 0, fun _ => ⟨ContinuousLinearMap.isPositive_zero,
    by simp [ContinuousLinearMap.isPositive_one],
    Finset.univ, by simp, supportedOn_univ _⟩, by simp⟩

/-- A check may have fewer qubits than the locality allows. -/
theorem isStabilizerHamiltonian_one_qubit :
    IsStabilizerHamiltonian 5 1
      (0 : EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 → ZMod 2)) :=
  ⟨fun _ => 1, fun _ => ⟨0, by simp, .inl pauliXString_zero.symm⟩, fun _ _ => Commute.refl _,
    ⟨EuclideanSpace.single 0 1, fun h => by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 1 → ZMod 2) => v.ofLp 0) h,
      fun _ => rfl⟩, by simp⟩

/-- Checks of `X` or `Z` type commute exactly when they fix a common nonzero vector. -/
theorem commute_iff_exists_fixed {m : ℕ}
    (g : Fin m → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (hg : ∀ j, ∃ c : ι → ZMod 2, g j = pauliXString c ∨ g j = pauliZString c) :
    (∀ i j, Commute (g i) (g j)) ↔
      ∃ ψ : EuclideanSpace ℂ (ι → ZMod 2), ψ ≠ 0 ∧ ∀ j, g j ψ = ψ := by
  constructor
  · intro hc
    let a : {p : Fin m × (ι → ZMod 2) // g p.1 = pauliXString p.2} → ι → ZMod 2 := fun p => p.1.2
    let b : {p : Fin m × (ι → ZMod 2) // g p.1 = pauliZString p.2} → ι → ZMod 2 := fun p => p.1.2
    obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_forall_string_eq_self a b fun i j =>
      (commute_pauliXString_pauliZString_iff _ _).1 (i.2 ▸ j.2 ▸ hc i.1.1 j.1.1)
    refine ⟨ψ, h0, fun j => ?_⟩
    obtain ⟨c, h | h⟩ := hg j
    · rw [h]; exact hX ⟨(j, c), h⟩
    · rw [h]; exact hZ ⟨(j, c), h⟩
  · rintro ⟨ψ, h0, hψ⟩ i j
    have key : ∀ (i j : Fin m) (c c' : ι → ZMod 2), g i = pauliXString c → g j = pauliZString c' →
        Commute (g i) (g j) := by
      intro i j c c' hi hj
      rw [hi, hj]
      by_cases h : c ⬝ᵥ c' = 0
      · exact commute_pauliXString_pauliZString h
      · have h1 := DFunLike.congr_fun (pauliXString_mul_pauliZString_of_ne h) ψ
        have hx := hψ i
        have hz := hψ j
        rw [hi] at hx
        rw [hj] at hz
        simp only [mul_apply_eq_comp, neg_apply, hx, hz] at h1
        have h2 : (2 : ℂ) • ψ = 0 := by linear_combination (norm := module) h1
        exact absurd ((smul_eq_zero.1 h2).resolve_left two_ne_zero) h0
    obtain ⟨c, hi | hi⟩ := hg i <;> obtain ⟨c', hj | hj⟩ := hg j
    · rw [hi, hj]; exact commute_pauliXString _ _
    · exact key i j c c' hi hj
    · exact (key j i c' c hj hi).symm
    · rw [hi, hj]; exact commute_pauliZString _ _

/-- The term of a `Z` check `a` costs `1` on a bit string `y` with `a · y = 1` and `0` on the
others: `⟨y| (1 - Z(a)) / 2 |y⟩ = a · y`. -/
theorem inner_zTerm (a y : ι → ZMod 2) :
    inner ℂ (EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ (ι → ZMod 2))
        (((2⁻¹ : ℂ) • (1 - pauliZString a)) (EuclideanSpace.single y 1)) =
      ((a ⬝ᵥ y).val : ℂ) := by
  rcases bit_eq_zero_or_one (a ⬝ᵥ y) with h | h <;>
    simp [pauliZString_apply_single, EuclideanSpace.inner_single_left, h, ZMod.val_one]
  norm_num

/-- For `Z` checks alone, a bit string is an eigenvector whose energy is the number of checks that
it violates, the weight `|H y|`. -/
theorem zChecks_apply_single {m : ℕ} (A : Matrix (Fin m) ι (ZMod 2)) (y : ι → ZMod 2) :
    (∑ j, (2⁻¹ : ℂ) • (1 - pauliZString (A j))) (EuclideanSpace.single y 1) =
      (hammingNorm (A.mulVec y) : ℂ) • EuclideanSpace.single y 1 := by
  rw [sum_apply, hammingNorm, Finset.card_filter, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases bit_eq_zero_or_one (A j ⬝ᵥ y) with h | h <;>
    simp [pauliZString_apply_single, Matrix.mulVec, h]
  module

/-- Such a sum of `Z` checks is a stabilizer Hamiltonian. -/
theorem isStabilizerHamiltonian_zChecks {m k : ℕ} (A : Matrix (Fin m) ι (ZMod 2))
    (hA : ∀ j, hammingNorm (A j) ≤ k) :
    IsStabilizerHamiltonian k m (∑ j, (2⁻¹ : ℂ) • (1 - pauliZString (A j))) :=
  ⟨fun j => pauliZString (A j), fun j => ⟨A j, hA j, .inr rfl⟩,
    fun _ _ => commute_pauliZString _ _, ⟨EuclideanSpace.single 0 1,
      (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.ne_zero 0 ∘ (by simp),
      fun j => by simp [pauliZString_apply_single]⟩, rfl⟩

/-- Its energy in the distribution `D` on bit strings is the expected number of violated
checks. -/
theorem energy_zChecks_diagonal {m : ℕ} (A : Matrix (Fin m) ι (ZMod 2))
    (D : (ι → ZMod 2) → ℝ) :
    energy (∑ j, (2⁻¹ : ℂ) • (1 - pauliZString (A j))) (Matrix.diagonal fun y => (D y : ℂ)) =
      ∑ y, (hammingNorm (A.mulVec y) : ℝ) * D y := by
  have h : (∑ j, (2⁻¹ : ℂ) • (1 - pauliZString (A j))) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun y => ((hammingNorm (A.mulVec y) : ℝ) : ℂ)) := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.ext fun y => ?_)
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe, zChecks_apply_single]
    ext x
    by_cases hx : x = y
    · subst hx; simp [Matrix.mulVec_diagonal]
    · simp [Matrix.mulVec_diagonal, hx]
  rw [h, DensityMatrixTest.energy_diagonal]

/-- The ground energy of a stabilizer Hamiltonian is zero: no state has negative energy and the
common fixed vector gives a state of energy zero. -/
theorem isLeast_energy_zero {k m : ℕ}
    {H : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsStabilizerHamiltonian k m H) :
    IsLeast {E : ℝ | ∃ ρ, IsDensityMatrix ρ ∧ energy H ρ = E} 0 := by
  constructor
  · obtain ⟨ψ, h0, hψ⟩ := exists_eq_zero h
    refine ⟨_, DensityMatrixTest.isDensityMatrix_pure ((‖ψ‖⁻¹ : ℂ) • ψ)
      (norm_smul_inv_norm h0), ?_⟩
    rw [DensityMatrixTest.energy_pure, map_smul, hψ]
    simp
  · rintro E ⟨ρ, hρ, rfl⟩
    obtain ⟨h', hh, rfl⟩ := isQubitLocalHamiltonian_of_stabilizer h
    exact DensityMatrixTest.energy_nonneg (ContinuousLinearMap.isPositive_sum _ fun j _ => (hh j).1)
      hρ.posSemidef

end Quantum.StabilizerHamiltonianTest
