import Canon.Quantum.CliffordHierarchy
import Canon.Quantum.LocalOperator.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Clifford group and the Clifford hierarchy

The Pauli group is finite, so the Clifford group is the set of unitaries that conjugate it into
itself, and it is the second level of the hierarchy. The Hadamard, phase and controlled-NOT gates
are Clifford. Diagonal rotations by `2π / 2 ^ j` lie in level `j + 1`, and the `π/8` gate is in
level `3` but not in level `2`. No level from the third on is closed under products, and each is
finite up to phases.
-/

namespace Quantum

namespace CliffordTest

open LocalOperatorTest (hadamard hadamard_apply_single tGate tGate_apply_single cnot
  cnot_apply_single)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator is determined by its values on the basis vectors. -/
theorem clm_ext_single {A B : QubitSpace ι →L[ℂ] QubitSpace ι}
    (h : ∀ y, A (EuclideanSpace.single y 1) = B (EuclideanSpace.single y 1)) : A = B := by
  ext1 ψ
  have := (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis.sum_repr ψ
  rw [← this, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [h]

/-- The unitary `X(a) Z(b)` with the phase `1`. -/
noncomputable def pauli (a b : ι → ZMod 2) : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨pauliXString a * pauliZString b, pauliXString_mul_pauliZString_mem_unitary a b⟩

/-- `X(a) Z(b)` is in the Pauli group. -/
theorem pauli_mem (a b : ι → ZMod 2) : pauli a b ∈ pauliGroup ι := ⟨0, a, b, by simp [pauli]⟩

/-- The value of `X(a) Z(b)` on a basis vector. -/
theorem pauli_single (a b y : ι → ZMod 2) :
    (pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single y 1) =
      bitSign (b ⬝ᵥ y) • EuclideanSpace.single (y + a) 1 := by
  rw [show (pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι) = pauliString a b from rfl,
    pauliString_single, smul_single]

/-- The Pauli group is finite. -/
instance : Finite (pauliGroup ι) := by
  refine Finite.of_injective
    (β := {O : QubitSpace ι →L[ℂ] QubitSpace ι // O ∈ Set.range
      (fun p : Fin 4 × (ι → ZMod 2) × (ι → ZMod 2) =>
        Complex.I ^ (p.1 : ℕ) • (pauliXString p.2.1 * pauliZString p.2.2))})
    (fun P => ⟨((P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι), ?_⟩) ?_
  · obtain ⟨a, x, z, h⟩ := P.2
    exact ⟨(⟨a % 4, Nat.mod_lt _ (by norm_num)⟩, x, z),
      by simp only; rw [h, ← Complex.I_pow_eq_pow_mod]⟩
  · intro P Q h
    exact Subtype.ext (Subtype.ext (congrArg (fun O => O.1) h))

/-- A unitary is Clifford exactly when it conjugates every Pauli operator to a Pauli operator. -/
theorem mem_cliffordGroup_iff (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    W ∈ cliffordGroup ι ↔ ∀ P ∈ pauliGroup ι, W * P * W⁻¹ ∈ pauliGroup ι := by
  constructor
  · exact fun h P hP => (Subgroup.mem_normalizer_iff.mp h P).mp hP
  · intro h
    have : Finite ↑(pauliGroup ι : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) :=
      inferInstanceAs (Finite (pauliGroup ι))
    exact Subgroup.mem_normalizer_fintype h

/-- The square of an element of the Pauli group is `1` or `-1`. -/
theorem pauliGroup_mul_self {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : P ∈ pauliGroup ι) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (P : QubitSpace ι →L[ℂ] QubitSpace ι) * P = s • (1 : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  obtain ⟨a, x, z, h⟩ := hP
  refine ⟨(Complex.I ^ a) ^ 2 * bitSign (z ⬝ᵥ x), ?_, ?_⟩
  · rw [← pow_mul, mul_comm a 2, pow_mul, Complex.I_sq]
    rcases bit_eq_zero_or_one (z ⬝ᵥ x) with h0 | h0 <;> rw [h0] <;>
      rcases neg_one_pow_eq_or ℂ a with h1 | h1 <;> simp [h1, bitSign_one]
  · rw [h, smul_mul_smul_comm, ← sq,
      show pauliXString x * pauliZString z = pauliString x z from rfl, pauliString_mul_self,
      smul_smul]

/-- The nonzero operators cannot be rescaled without changing them. -/
theorem smul_unitary_injective (P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) {a b : ℂ}
    (h : a • (P : QubitSpace ι →L[ℂ] QubitSpace ι) = b • (P : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    a = b := by
  have h1 : a • (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = b • 1 := by
    have := congrArg (fun O => star (P : QubitSpace ι →L[ℂ] QubitSpace ι) * O) h
    simpa [mul_smul_comm, Unitary.coe_star_mul_self] using this
  have h2 := congrArg
    (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => (O (EuclideanSpace.single 0 1)).ofLp 0) h1
  simpa using h2

/-- A scalar multiple of a Pauli operator that squares to `±1` is a Pauli operator: the only
phases that keep this property are the powers of `i`. -/
theorem mem_pauliGroup_of_smul {W P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} {z t : ℂ}
    (hP : P ∈ pauliGroup ι) (ht : t = 1 ∨ t = -1)
    (hW : (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    (hsq : (W : QubitSpace ι →L[ℂ] QubitSpace ι) * W = t • 1) : W ∈ pauliGroup ι := by
  obtain ⟨s, hs, hPP⟩ := pauliGroup_mul_self hP
  have h2 : z * z * s = t := by
    refine smul_unitary_injective (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ?_
    rw [OneMemClass.coe_one, ← hsq, hW, smul_mul_smul_comm, hPP, smul_smul]
  have hI : ∃ n : ℕ, z = Complex.I ^ n := by
    have : z * z = 1 ∨ z * z = -1 := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · left; linear_combination h2
      · right; linear_combination h2
      · right; linear_combination -h2
      · left; linear_combination -h2
    rcases this with h | h
    · rcases mul_self_eq_one_iff.mp h with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩
    · have : z * z = Complex.I * Complex.I := by rw [h, Complex.I_mul_I]
      rcases mul_self_eq_mul_self_iff.mp this with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨3, by simp [pow_succ]⟩
  obtain ⟨n, rfl⟩ := hI
  obtain ⟨a, x, y, h⟩ := hP
  exact ⟨n + a, x, y, by rw [hW, h, smul_smul, pow_add]⟩

/-- The second level of the hierarchy is the Clifford group. -/
theorem mem_level_two_iff (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    W ∈ cliffordHierarchy ι 2 ↔ W ∈ cliffordGroup ι := by
  rw [mem_cliffordGroup_iff]
  constructor
  · intro h P hP
    obtain ⟨z, P', hP', hW⟩ := h P ⟨1, P, hP, by simp⟩
    obtain ⟨s, hs, hPP⟩ := pauliGroup_mul_self hP
    refine mem_pauliGroup_of_smul hP' hs hW ?_
    simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    have hc : star (W : QubitSpace ι →L[ℂ] QubitSpace ι) * W = 1 := Unitary.coe_star_mul_self W
    calc (W : QubitSpace ι →L[ℂ] QubitSpace ι) * P * star (W : QubitSpace ι →L[ℂ] QubitSpace ι) *
          (W * P * star (W : QubitSpace ι →L[ℂ] QubitSpace ι))
        = W * P * (star (W : QubitSpace ι →L[ℂ] QubitSpace ι) * W) *
            (P * star (W : QubitSpace ι →L[ℂ] QubitSpace ι)) := by simp only [mul_assoc]
      _ = W * (P * P) * star (W : QubitSpace ι →L[ℂ] QubitSpace ι) := by
            rw [hc]; simp only [mul_assoc, mul_one]
      _ = s • 1 := by
            rw [hPP, mul_smul_comm, mul_one, smul_mul_assoc, ← Unitary.coe_star,
              Unitary.coe_mul_star_self]
  · rintro h Q ⟨z, P, hP, hQ⟩
    refine ⟨z, W * P * W⁻¹, h P hP, ?_⟩
    simp only [Submonoid.coe_mul, hQ, mul_smul_comm, smul_mul_assoc]

/-- Level `1` is closed under conjugation by level `1`. -/
theorem phasedPauli_conj {R Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hR : R ∈ phasedPauli ι) (hQ : Q ∈ phasedPauli ι) : R * Q * R⁻¹ ∈ phasedPauli ι := by
  obtain ⟨a, A, hA, hR⟩ := hR
  obtain ⟨b, B, hB, hQ⟩ := hQ
  refine ⟨a * b * star a, A * B * A⁻¹, (pauliGroup ι).mul_mem ((pauliGroup ι).mul_mem hA hB)
    ((pauliGroup ι).inv_mem hA), ?_⟩
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hR, hQ, star_smul,
    smul_mul_smul_comm]

/-- Every level from the first on is closed under conjugation by level `1`. -/
theorem level_conj (j : ℕ) {R : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hR : R ∈ phasedPauli ι) {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : W ∈ cliffordHierarchy ι (j + 1)) : R * W * R⁻¹ ∈ cliffordHierarchy ι (j + 1) := by
  induction j generalizing W with
  | zero => exact phasedPauli_conj hR hW
  | succ j ih =>
    intro Q hQ
    have hR' : R⁻¹ ∈ phasedPauli ι := by
      obtain ⟨a, A, hA, hR⟩ := hR
      exact ⟨star a, A⁻¹, (pauliGroup ι).inv_mem hA, by
        simp only [← Unitary.star_eq_inv, Unitary.coe_star, hR, star_smul]⟩
    have h := hW (R⁻¹ * Q * R⁻¹⁻¹) (phasedPauli_conj hR' hQ)
    have := ih h
    convert this using 1
    group

/-- The hierarchy increases from level `1` on. -/
theorem level_subset_succ (j : ℕ) :
    cliffordHierarchy ι (j + 1) ⊆ cliffordHierarchy ι (j + 2) := by
  induction j with
  | zero => exact fun W hW Q hQ => phasedPauli_conj hW hQ
  | succ j ih => exact fun W hW Q hQ => ih (hW Q hQ)

/-- The identity is in every level from the first on, and level `0` is empty. -/
theorem one_mem_level (j : ℕ) :
    (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ∈ cliffordHierarchy ι (j + 1) ∧
      cliffordHierarchy ι 0 = ∅ := by
  refine ⟨?_, rfl⟩
  induction j with
  | zero => exact ⟨1, 1, (pauliGroup ι).one_mem, by simp⟩
  | succ j ih => exact level_subset_succ j ih

/-- Level `1` contains the Pauli operators with any phase of absolute value `1`. -/
theorem phase_mul_pauli_mem_level_one (z : ℂ) (a b : ι → ZMod 2)
    (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hW : (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (pauliXString a * pauliZString b)) :
    W ∈ cliffordHierarchy ι 1 :=
  ⟨z, pauli a b, pauli_mem a b, hW⟩

/-- A diagonal operator with entries of absolute value `1`. -/
noncomputable def diag (f : (ι → ZMod 2) → ℂ) (hf : ∀ y, star (f y) * f y = 1) :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f), by
    have h : ∀ y, f y * star (f y) = 1 := fun y => by rw [mul_comm, hf]
    rw [Unitary.mem_iff, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply, hf, h, Matrix.diagonal_one, map_one, and_self]⟩

/-- The value of a diagonal operator on a basis vector. -/
theorem diag_single (f : (ι → ZMod 2) → ℂ) (hf : ∀ y, star (f y) * f y = 1) (y : ι → ZMod 2) :
    (diag f hf : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single y 1) =
      f y • EuclideanSpace.single y 1 := by
  ext x
  simp only [diag, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases h : x = y <;> simp [h]

/-- The rotation `diag(1, z)` at the qubit `e`, for `z` of absolute value `1`. -/
noncomputable def rot (e : ι) (z : Circle) : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  diag (fun y => if y e = 0 then 1 else (z : ℂ)) fun y => by
    split
    · simp
    · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp

/-- The value of a rotation on a basis vector. -/
theorem rot_single (e : ι) (z : Circle) (y : ι → ZMod 2) :
    (rot e z : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single y 1) =
      (if y e = 0 then (1 : ℂ) else z) • EuclideanSpace.single y 1 :=
  diag_single _ _ y

/-- Conjugating a Pauli string by a rotation multiplies it by a phase and a rotation by the
inverse square of the angle, when it flips the qubit, and fixes it otherwise. -/
theorem rot_conj_pauli (e : ι) (z : Circle) (a b : ι → ZMod 2) :
    (rot e z : QubitSpace ι →L[ℂ] QubitSpace ι) * pauli a b =
      (if a e = 0 then (1 : ℂ) else z) •
        ((pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι) *
          (if a e = 0 then 1 else rot e (z * z)⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) *
          rot e z) := by
  refine clm_ext_single fun y => ?_
  have hne : (z : ℂ) ≠ 0 := by simp
  rcases bit_eq_zero_or_one (a e) with ha | ha <;>
    rcases bit_eq_zero_or_one (y e) with hy | hy <;>
    simp [ha, hy, mul_apply_eq_comp, pauli_single, rot_single, map_smul, smul_smul,
      (by decide : (1 : ZMod 2) + 1 = 0)] <;>
    first | ring1 | field_simp

/-- A rotation by `2π / 2 ^ (j + 1)` lies in level `j + 1`: the phase flip in the first, the phase
gate in the second, the `π/8` gate in the third. -/
theorem rot_mem_level (e : ι) :
    ∀ (j : ℕ) (z : Circle), z ^ 2 ^ (j + 1) = 1 → rot e z ∈ cliffordHierarchy ι (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro z hz
    have h2 : (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
      refine mul_self_eq_one_iff.mp ?_
      have h : z ^ 2 = 1 := by simpa using hz
      rw [← Circle.coe_mul, ← pow_two, h, Circle.coe_one]
    rcases h2 with h | h
    · exact ⟨1, 1, (pauliGroup ι).one_mem, clm_ext_single fun y => by simp [rot_single, h]⟩
    · refine ⟨1, pauli 0 (Pi.single e 1), pauli_mem _ _, clm_ext_single fun y => ?_⟩
      simp [rot_single, h, pauli_single, bitSign]
  | succ j ih =>
    rintro z hz Q ⟨c, P, ⟨n, a, b, hP⟩, hQ⟩
    have hstar : ∀ w : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
        (w : QubitSpace ι →L[ℂ] QubitSpace ι) * star (w : QubitSpace ι →L[ℂ] QubitSpace ι) = 1 :=
      fun w => Unitary.coe_mul_star_self w
    set D : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
      if a e = 0 then 1 else rot e (z * z)⁻¹ with hD
    have hDm : D ∈ cliffordHierarchy ι (j + 1) := by
      rw [hD]
      split
      · exact (one_mem_level j).1
      · refine ih _ ?_
        rw [inv_pow, ← sq, ← pow_mul, mul_comm, ← pow_succ, hz, inv_one]
    set μ : ℂ := c * Complex.I ^ n * (if a e = 0 then (1 : ℂ) else z) with hμ
    have key : ((rot e z * Q * (rot e z)⁻¹ : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) =
        μ • ((pauli a b * D : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hQ, hP,
        mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show pauliXString a * pauliZString b = (pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι)
          from rfl, rot_conj_pauli, smul_mul_assoc, smul_smul, mul_assoc _ _ (star _), hstar,
        mul_one, hμ]
    rcases j with _ | j
    · obtain ⟨d, R, hR, hd⟩ := hDm
      refine ⟨μ * d, pauli a b * R, (pauliGroup ι).mul_mem (pauli_mem a b) hR, ?_⟩
      rw [key, Submonoid.coe_mul, hd, mul_smul_comm, smul_smul, Submonoid.coe_mul]
    · intro Q' hQ'
      have h := level_conj j (R := pauli a b) ⟨1, pauli a b, pauli_mem a b, by simp⟩ (hDm Q' hQ')
      convert h using 1
      ext1
      have hμ1 : μ * star μ = 1 := by
        refine smul_unitary_injective (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ?_
        have := hstar (rot e z * Q * (rot e z)⁻¹)
        rw [key, star_smul, smul_mul_smul_comm, hstar] at this
        simpa using this
      simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] at key ⊢
      simp only [key, star_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [show star μ * μ = 1 by rw [mul_comm]; exact hμ1, one_smul, star_mul]
      simp only [mul_assoc]

/-- The angle `e^{πi/4}` of the `π/8` gate. -/
noncomputable def omega : Circle := Circle.exp (Real.pi / 4)

/-- The square of `e^{πi/4}` is `i`. -/
theorem omega_sq : ((omega * omega : Circle) : ℂ) = Complex.I := by
  rw [omega, ← Circle.exp_add, Circle.coe_exp,
    show ((Real.pi / 4 + Real.pi / 4 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- Twice the real part of `e^{πi/4}` is `√2`. -/
theorem omega_add_inv : (Real.sqrt 2 : ℂ) = omega + (omega : ℂ)⁻¹ := by
  rw [← Circle.coe_inv, omega, ← Circle.exp_neg, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four]
  push_cast
  ring

/-- The gate `rot e (e^{πi/4})` is the `π/8` gate. -/
theorem rot_omega_eq_tGate (e : ι) :
    (rot e omega : QubitSpace ι →L[ℂ] QubitSpace ι) = tGate e :=
  clm_ext_single fun y => by
    rw [rot_single, tGate_apply_single, omega, Circle.coe_exp,
      show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I / 4 by push_cast; ring]

/-- The `π/8` gate lies in level `3` but is not a Clifford operator. -/
theorem tGate_mem_three_not_two (e : ι) :
    rot e omega ∈ cliffordHierarchy ι 3 ∧ rot e omega ∉ cliffordGroup ι := by
  have h4 : omega ^ 2 ^ 3 = 1 := by
    refine Circle.ext ?_
    have := omega_sq
    rw [Circle.coe_mul, ← pow_two] at this
    rw [Circle.coe_pow, show (2 : ℕ) ^ 3 = 2 * 4 from rfl, pow_mul, this, Complex.I_pow_four,
      Circle.coe_one]
  refine ⟨rot_mem_level e 2 omega h4, fun h => ?_⟩
  obtain ⟨n, a, b, hab⟩ := (mem_cliffordGroup_iff _).mp h _ (pauli_mem (Pi.single e 1) 0)
  have hco : (rot e omega : QubitSpace ι →L[ℂ] QubitSpace ι) * pauli (Pi.single e 1) 0 =
      Complex.I ^ n • ((pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι) * rot e omega) := by
    have := congrArg (fun O => O * (rot e omega : QubitSpace ι →L[ℂ] QubitSpace ι)) hab
    simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, mul_assoc, smul_mul_assoc] at this
    rw [Unitary.coe_star, Unitary.coe_star_mul_self, mul_one] at this
    simpa [pauli, mul_assoc] using this
  have hval : ∀ y x : ι → ZMod 2, (if y e + 1 = 0 then (1 : ℂ) else omega) *
      (EuclideanSpace.single (y + Pi.single e 1) (1 : ℂ)).ofLp x =
      Complex.I ^ n * ((if y e = 0 then (1 : ℂ) else omega) * (bitSign (b ⬝ᵥ y) *
        (EuclideanSpace.single (y + a) (1 : ℂ)).ofLp x)) := fun y x => by
    have := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι =>
      (O (EuclideanSpace.single y 1)).ofLp x) hco
    simp only [mul_apply_eq_comp, pauli_single, rot_single, map_smul, smul_smul, bitSign_zero,
      smul_apply, PiLp.smul_apply, smul_eq_mul, zero_dotProduct, Pi.add_apply,
      Pi.single_eq_same] at this
    linear_combination this
  have hne : (omega : ℂ) ≠ 0 := by simp
  have ha : a = Pi.single e 1 := by
    by_contra hne'
    have := hval 0 (Pi.single e 1)
    simp [Ne.symm hne', hne] at this
  subst ha
  have h0 := hval 0 (Pi.single e 1)
  simp at h0
  have hδ : (Pi.single e 1 : ι → ZMod 2) + Pi.single e 1 = 0 := ZModModule.add_self _
  have h1 := hval (Pi.single e 1) 0
  simp [hδ, (by decide : (1 : ZMod 2) + 1 = 0)] at h1
  rw [← h0] at h1
  have hI := omega_sq
  rw [Circle.coe_mul] at hI
  rcases bit_eq_zero_or_one (b e) with hb | hb <;> simp [hb, bitSign_one] at h1 <;>
    rw [hI] at h1 <;> simp [Complex.ext_iff] at h1

/-- A unitary that carries every string `X(a) Z(b)` to a power of `i` times another is Clifford. -/
theorem mem_cliffordGroup_of_conj (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A B : (ι → ZMod 2) → (ι → ZMod 2) → (ι → ZMod 2)) (c : (ι → ZMod 2) → (ι → ZMod 2) → ℕ)
    (h : ∀ a b, (W : QubitSpace ι →L[ℂ] QubitSpace ι) * pauli a b =
      Complex.I ^ c a b • ((pauli (A a b) (B a b) : QubitSpace ι →L[ℂ] QubitSpace ι) * W)) :
    W ∈ cliffordGroup ι := by
  rw [mem_cliffordGroup_iff]
  rintro P ⟨n, a, b, hP⟩
  refine ⟨n + c a b, A a b, B a b, ?_⟩
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, hP]
  rw [show pauliXString a * pauliZString b = (pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι) from rfl,
    mul_smul_comm, h, smul_smul, smul_mul_assoc, mul_assoc, Unitary.coe_mul_star_self, mul_one,
    pow_add]
  rfl

/-- The Hadamard gate squares to the identity and is self-adjoint. -/
theorem hadamard_mem_unitary (e : ι) :
    hadamard e ∈ unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := by
  have hs : star (hadamard e) = hadamard e := by
    have hX : ContinuousLinearMap.adjoint (pauliXString (Pi.single e 1 : ι → ZMod 2)) =
        pauliXString (Pi.single e 1) := star_pauliXString _
    have hZ : ContinuousLinearMap.adjoint (pauliZString (Pi.single e 1 : ι → ZMod 2)) =
        pauliZString (Pi.single e 1) := star_pauliZString _
    simp [hadamard, pauliX_eq_pauliXString, pauliZ_eq_pauliZString, hX, hZ,
      ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ]
  have hc : pauliXString (Pi.single e 1) * pauliZString (Pi.single e 1) +
      pauliZString (Pi.single e 1) * pauliXString (Pi.single e 1) = 0 := by
    rw [pauliZString_mul_pauliXString]
    simp only [single_dotProduct, Pi.single_eq_same, one_mul, one_ne_zero, if_false]
    module
  have hsq : hadamard e * hadamard e = 1 := by
    rw [hadamard, smul_mul_smul_comm, pauliX_eq_pauliXString, pauliZ_eq_pauliZString, add_mul,
      mul_add, mul_add, pauliXString_mul_self, pauliZString_mul_self, add_assoc,
      ← add_assoc (pauliXString _ * _), hc, zero_add, ← two_smul ℂ, smul_smul]
    have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
    rw [← mul_inv, h2]
    norm_num
  exact Unitary.mem_iff.mpr ⟨by rw [hs, hsq], by rw [hs, hsq]⟩

/-- The Hadamard gate is Clifford and is not a Pauli operator, however rephased. -/
theorem hadamard_mem_cliffordGroup (e : ι) :
    (⟨hadamard e, hadamard_mem_unitary e⟩ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ∈
        cliffordGroup ι ∧
      (⟨hadamard e, hadamard_mem_unitary e⟩ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ∉
        cliffordHierarchy ι 1 := by
  refine ⟨?_, ?_⟩
  · refine mem_cliffordGroup_of_conj _ (fun a b => a + Pi.single e (a e) + Pi.single e (b e))
      (fun a b => b + Pi.single e (b e) + Pi.single e (a e))
      (fun a b => 2 * (a e * b e).val) fun a b => ?_
    have hsign : Complex.I ^ (2 * (a e * b e).val) = bitSign (a e * b e) := by
      rw [pow_mul, Complex.I_sq]
      rcases bit_eq_zero_or_one (a e * b e) with h | h <;> simp [h, bitSign_one, ZMod.val_one]
    rw [hsign]
    refine clm_ext_single fun y => ?_
    have hcomm : (Pi.single e 1 : ι → ZMod 2) + a = a + Pi.single e 1 := add_comm _ _
    have hcancel : (Pi.single e 1 : ι → ZMod 2) + (a + Pi.single e 1) = a := by
      rw [add_left_comm, ZModModule.add_self, add_zero]
    rcases bit_eq_zero_or_one (a e) with ha | ha <;>
      rcases bit_eq_zero_or_one (b e) with hb | hb <;>
      rcases bit_eq_zero_or_one (y e) with hy | hy <;>
      simp [ha, hb, hy, mul_apply_eq_comp, hadamard_apply_single, pauli_single, map_smul,
        map_add, smul_add, smul_smul, bitSign_add, bitSign_one,
        add_dotProduct, hcomm, hcancel, add_assoc, ZModModule.add_self] <;>
      module
  · rintro ⟨z, P, ⟨n, a, b, hP⟩, h⟩
    have hv : ∀ x, (hadamard e (EuclideanSpace.single 0 1)).ofLp x =
        z * Complex.I ^ n * (EuclideanSpace.single a (1 : ℂ)).ofLp x := fun x => by
      have h' : hadamard e = z • (P : QubitSpace ι →L[ℂ] QubitSpace ι) := h
      rw [h', hP, smul_smul,
        show pauliXString a * pauliZString b = (pauli a b : QubitSpace ι →L[ℂ] QubitSpace ι)
          from rfl, smul_apply, pauli_single]
      simp
    have hs : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by simp
    have h0 := hv 0
    have h1 := hv (Pi.single e 1)
    have hne : (Pi.single e 1 : ι → ZMod 2) ≠ 0 := by simp
    simp [hadamard_apply_single, PiLp.single_apply, hne, hne.symm] at h0 h1
    split_ifs at h0 h1 with p q <;> simp_all

/-- The phase gate `diag(1, i)` is Clifford. -/
theorem phaseGate_mem_cliffordGroup (e : ι) : rot e (omega * omega) ∈ cliffordGroup ι := by
  refine (mem_level_two_iff _).mp (rot_mem_level e 1 _ (Circle.ext ?_))
  rw [Circle.coe_pow, omega_sq, show (2 : ℕ) ^ (1 + 1) = 4 from rfl, Complex.I_pow_four,
    Circle.coe_one]

/-- The controlled-NOT gate is self-inverse and self-adjoint. -/
theorem cnot_mem_unitary {e f : ι} (hef : e ≠ f) :
    cnot e f ∈ unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := by
  have hsq : cnot e f * cnot e f = 1 := clm_ext_single fun y => by
    simp [mul_apply_eq_comp, cnot_apply_single hef, hef, add_assoc,
      ZModModule.add_self]
  have hc : Commute (pauliZString (Pi.single e (1 : ZMod 2)))
      (pauliXString (Pi.single f (1 : ZMod 2))) :=
    (commute_pauliXString_pauliZString (by simp [hef.symm])).symm
  have hs : star (cnot e f) = cnot e f := by
    have hq : Commute (1 - pauliZString (Pi.single e (1 : ZMod 2)))
        (pauliXString (Pi.single f (1 : ZMod 2))) := (Commute.one_left _).sub_left hc
    have hX : ContinuousLinearMap.adjoint (pauliXString (Pi.single f 1 : ι → ZMod 2)) =
        pauliXString (Pi.single f 1) := star_pauliXString _
    have hZ : ContinuousLinearMap.adjoint (pauliZString (Pi.single e 1 : ι → ZMod 2)) =
        pauliZString (Pi.single e 1) := star_pauliZString _
    have hprod : ContinuousLinearMap.adjoint
        ((1 - pauliZString (Pi.single e 1 : ι → ZMod 2)) * pauliXString (Pi.single f 1)) =
        (1 - pauliZString (Pi.single e 1)) * pauliXString (Pi.single f 1) := by
      rw [hq.eq]
      nth_rw 2 [← hq.eq]
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul]
      simp [ContinuousLinearMap.star_eq_adjoint, hX, hZ]
    have h1 : ContinuousLinearMap.adjoint (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = 1 :=
      star_one _
    simp [cnot, pauliX_eq_pauliXString, pauliZ_eq_pauliZString, smul_mul_assoc,
      ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, hZ, hprod, h1, map_ofNat]
  exact Unitary.mem_iff.mpr ⟨by rw [hs, hsq], by rw [hs, hsq]⟩

/-- The controlled-NOT gate is Clifford. -/
theorem cnot_mem_cliffordGroup {e f : ι} (hef : e ≠ f) :
    (⟨cnot e f, cnot_mem_unitary hef⟩ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ∈
      cliffordGroup ι := by
  refine mem_cliffordGroup_of_conj _ (fun a _ => a + Pi.single f (a e))
    (fun _ b => b + Pi.single e (b f)) (fun _ _ => 0) fun a b => clm_ext_single fun y => ?_
  rcases bit_eq_zero_or_one (a e) with ha | ha <;>
    rcases bit_eq_zero_or_one (b f) with hb | hb <;>
    rcases bit_eq_zero_or_one (y e) with hy | hy <;>
    simp [ha, hb, hy, mul_apply_eq_comp, cnot_apply_single hef, pauli_single, map_smul,
      add_dotProduct, hef, add_left_comm, add_comm, ← Pi.single_add, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- Every scalar of absolute value `1` is a Clifford operator. -/
theorem scalar_mem_cliffordGroup (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (z : ℂ)
    (hW : (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • 1) : W ∈ cliffordGroup ι :=
  (mem_level_two_iff W).mp (level_subset_succ 0 ⟨z, 1, (pauliGroup ι).one_mem, by simpa using hW⟩)

/-- The Pauli operators are Clifford. -/
theorem pauli_mem_cliffordGroup (a b : ι → ZMod 2) : pauli a b ∈ cliffordGroup ι :=
  Subgroup.le_normalizer (pauli_mem a b)

/-- Rotations of one qubit compose by adding their angles. -/
theorem rot_mul (e : ι) (z w : Circle) : rot e z * rot e w = rot e (z * w) := by
  refine Subtype.ext (clm_ext_single fun y => ?_)
  rw [Submonoid.coe_mul, mul_apply_eq_comp, rot_single, map_smul, rot_single, rot_single,
    smul_smul]
  split <;> simp [mul_comm]

/-- A level from the second on keeps its elements when they are multiplied by a Clifford operator
on the right. -/
theorem mul_mem_level (j : ℕ) {W C : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : W ∈ cliffordHierarchy ι (j + 2)) (hC : C ∈ cliffordGroup ι) :
    W * C ∈ cliffordHierarchy ι (j + 2) := fun Q hQ => by
  rw [show W * C * Q * (W * C)⁻¹ = W * (C * Q * C⁻¹) * W⁻¹ by group]
  exact hW _ ((mem_level_two_iff C).mpr hC Q hQ)

/-- Level `3` is not a group: for the `π/8` gate `T` and the Hadamard gate `H` it contains `T H`
and `T`, and not their product `T H T`. -/
theorem level_three_not_mul_closed (e : ι) :
    ∃ A ∈ cliffordHierarchy ι 3, ∃ B ∈ cliffordHierarchy ι 3, A * B ∉ cliffordHierarchy ι 3 := by
  set H : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := ⟨hadamard e, hadamard_mem_unitary e⟩
    with hH
  set T := rot e omega with hT
  have hT3 : T ∈ cliffordHierarchy ι 3 := (tGate_mem_three_not_two e).1
  have hTH : T * H ∈ cliffordHierarchy ι 3 :=
    mul_mem_level 1 hT3 (hadamard_mem_cliffordGroup e).1
  refine ⟨T * H, hTH, T, hT3, fun hM => ?_⟩
  set δ : ι → ZMod 2 := Pi.single e 1 with hδ
  have hX : pauli δ 0 ∈ phasedPauli ι := ⟨1, pauli δ 0, pauli_mem _ _, by simp⟩
  set R := T * H * T * pauli δ 0 * (T * H * T)⁻¹ with hRdef
  obtain ⟨z, P, ⟨n, a, b, hP⟩, hW⟩ : R * pauli δ 0 * R⁻¹ ∈ phasedPauli ι := hM _ hX _ hX
  -- both inverses are explicit
  have hTinv : T⁻¹ = rot e omega⁻¹ := inv_eq_of_mul_eq_one_right <| by
    rw [hT, rot_mul, mul_inv_cancel]
    exact Subtype.ext (clm_ext_single fun y => by simp [rot_single])
  have hHinv : H⁻¹ = H := by
    have hs : star (H : QubitSpace ι →L[ℂ] QubitSpace ι) = H := by
      have h1 : ContinuousLinearMap.adjoint (pauliXString δ) = pauliXString δ :=
        star_pauliXString _
      have h2 : ContinuousLinearMap.adjoint (pauliZString δ) = pauliZString δ :=
        star_pauliZString _
      simp [hH, hadamard, pauliX_eq_pauliXString, pauliZ_eq_pauliZString, ← hδ, h1, h2,
        ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ]
    exact Subtype.ext (by rw [← Unitary.star_eq_inv, Unitary.coe_star, hs])
  have hδe : δ e = 1 := by simp [hδ]
  have hR : (R : QubitSpace ι →L[ℂ] QubitSpace ι) = (T : QubitSpace ι →L[ℂ] QubitSpace ι) * H * T *
      pauli δ 0 * rot e omega⁻¹ * H * rot e omega⁻¹ := by
    rw [hRdef, mul_inv_rev, mul_inv_rev, hTinv, hHinv]
    simp only [Submonoid.coe_mul, mul_assoc]
  have hinv : R⁻¹ = R := by
    have hXX : (pauli δ 0)⁻¹ = pauli δ 0 := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
      simp [pauli, pauliZString_zero, pauliXString_mul_self]
    rw [hRdef, conj_inv, hXX]
  -- the two values of `R` on the plane of `0` and `δ`
  have hR0 : (R : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • (EuclideanSpace.single 0 1 +
        (omega : ℂ)⁻¹ • EuclideanSpace.single δ 1) := by
    have ho : (omega : ℂ) ≠ 0 := by simp
    have hI := omega_sq
    rw [Circle.coe_mul] at hI
    have h2 : (Real.sqrt 2 : ℂ) = omega + (omega : ℂ)⁻¹ := omega_add_inv
    have hI2 : (omega : ℂ) ^ 2 = Complex.I := by rw [sq, hI]
    have hI4 : (omega : ℂ) ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI2, Complex.I_sq]
    rw [hR]
    simp [mul_apply_eq_comp, hH, hT, rot_single, hadamard_apply_single, pauli_single, map_smul,
      map_add, smul_add, smul_smul, hδe, ← hδ, ZModModule.add_self, bitSign_zero]
    match_scalars <;> field_simp <;> rw [h2] <;> field_simp <;> ring_nf <;>
      simp only [hI2, hI4] <;> ring
  have hR1 : (R : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single δ 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • ((omega : ℂ) • EuclideanSpace.single 0 1 -
        EuclideanSpace.single δ 1) := by
    have ho : (omega : ℂ) ≠ 0 := by simp
    have hI := omega_sq
    rw [Circle.coe_mul] at hI
    have h2 : (Real.sqrt 2 : ℂ) = omega + (omega : ℂ)⁻¹ := omega_add_inv
    have hI2 : (omega : ℂ) ^ 2 = Complex.I := by rw [sq, hI]
    have hI4 : (omega : ℂ) ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI2, Complex.I_sq]
    rw [hR]
    simp [mul_apply_eq_comp, hH, hT, rot_single, hadamard_apply_single, pauli_single, map_smul,
      map_add, smul_add, smul_smul, hδe, ← hδ, ZModModule.add_self, bitSign_zero]
    match_scalars <;> field_simp <;> rw [h2] <;> field_simp <;> ring_nf <;>
      simp only [hI2, hI4] <;> ring
  -- so `R X R` sends `0` to a superposition
  have hval : ∀ x, ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
      ((omega + (omega : ℂ)⁻¹) * (EuclideanSpace.single 0 (1 : ℂ)).ofLp x +
        ((omega : ℂ)⁻¹ * (omega : ℂ)⁻¹ - 1) * (EuclideanSpace.single δ (1 : ℂ)).ofLp x) =
      z * Complex.I ^ n * (bitSign (b ⬝ᵥ 0) * (EuclideanSpace.single a (1 : ℂ)).ofLp x) := by
    intro x
    have h := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι =>
      (O (EuclideanSpace.single 0 1)).ofLp x) hW
    rw [hinv] at h
    simp only [hP, Submonoid.coe_mul, mul_apply_eq_comp, hR0, map_smul, map_add, pauli_single,
      zero_dotProduct, bitSign_zero, one_smul, zero_add, ZModModule.add_self, hR1,
      smul_apply] at h
    have hp : (pauliXString a) ((pauliZString b) (EuclideanSpace.single 0 1)) =
        bitSign (b ⬝ᵥ 0) • EuclideanSpace.single (0 + a) (1 : ℂ) := pauli_single a b 0
    rw [hp, zero_add] at h
    simp only [smul_add, smul_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at h
    linear_combination h
  have hne : (0 : ι → ZMod 2) ≠ δ := by simp [hδ, eq_comm]
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by simp
  have hI := omega_sq
  rw [Circle.coe_mul] at hI
  have h0 := hval 0
  have h1 := hval δ
  have e1 : (omega : ℂ) + (omega : ℂ)⁻¹ ≠ 0 := by
    rw [← omega_add_inv]
    simp
  have e2 : (omega : ℂ)⁻¹ * (omega : ℂ)⁻¹ - 1 ≠ 0 := by
    rw [← mul_inv, hI, Complex.inv_I]
    simp [Complex.ext_iff]
  simp [PiLp.single_apply, hne, hne.symm] at h0 h1
  split_ifs at h0 h1 with p q <;> simp_all

/-- Only finitely many operators, up to a phase, lie in a level. -/
theorem exists_finite_level (j : ℕ) :
    ∃ F : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)), F.Finite ∧
      ∀ W ∈ cliffordHierarchy ι j, ∃ z : ℂ, ∃ V ∈ F,
        (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (V : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  classical
  induction j with
  | zero => exact ⟨∅, Set.finite_empty, fun W hW => hW.elim⟩
  | succ j ih =>
    rcases j with _ | j
    · exact ⟨pauliGroup ι, Set.finite_coe_iff.mp (inferInstanceAs (Finite (pauliGroup ι))),
        fun W ⟨z, P, hP, hW⟩ => ⟨z, P, hP, hW⟩⟩
    obtain ⟨F, hF, hcov⟩ := ih
    set G : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
      {O | O ∈ cliffordHierarchy ι (j + 1) ∧ O * O = 1} with hGdef
    have hG : G.Finite := by
      refine Set.Finite.subset (hF.biUnion (t := fun V => {O ∈ G | ∃ z : ℂ,
        (O : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (V : QubitSpace ι →L[ℂ] QubitSpace ι)})
        fun V _ => ?_) fun O hO => ?_
      · rcases Set.eq_empty_or_nonempty {O ∈ G | ∃ z : ℂ,
          (O : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (V : QubitSpace ι →L[ℂ] QubitSpace ι)}
          with h | ⟨O₀, ⟨-, h₀⟩, z₀, hz₀⟩
        · rw [h]; exact Set.finite_empty
        refine ((Set.finite_singleton (-O₀)).insert O₀).subset ?_
        rintro O ⟨⟨-, h⟩, z, hz⟩
        have key : ∀ (O : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) (z : ℂ), O * O = 1 →
            (O : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (V : QubitSpace ι →L[ℂ] QubitSpace ι) →
            (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = (z * z) • ((V * V : unitary _) :
              QubitSpace ι →L[ℂ] QubitSpace ι) := fun O z hO he => by
          rw [Submonoid.coe_mul, ← smul_mul_smul_comm, ← he, ← Submonoid.coe_mul, hO,
            OneMemClass.coe_one]
        have hsq := smul_unitary_injective (V * V) ((key O z h hz).symm.trans (key O₀ z₀ h₀ hz₀))
        rcases mul_self_eq_mul_self_iff.mp hsq with rfl | rfl
        · exact Or.inl (Subtype.ext (hz.trans hz₀.symm))
        · exact Or.inr (Subtype.ext (by rw [hz, Unitary.coe_neg, hz₀]; exact neg_smul z₀ (V : QubitSpace ι →L[ℂ] QubitSpace ι)))
      · obtain ⟨z, V, hV, hz⟩ := hcov O hO.1
        exact Set.mem_biUnion hV ⟨hO, z, hz⟩
    let gen : ι × Bool → unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := fun p =>
      if p.2 then pauli (Pi.single p.1 1) 0 else pauli 0 (Pi.single p.1 1)
    let Φ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) →
        ι × Bool → unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := fun W p => W * gen p * W⁻¹
    have hΦ : (Φ '' cliffordHierarchy ι (j + 2)).Finite := by
      refine (Set.Finite.pi fun _ : ι × Bool => hG).subset ?_
      rintro _ ⟨W, hW, rfl⟩ p -
      refine ⟨hW _ ?_, ?_⟩
      · refine ⟨1, gen p, ?_, by simp⟩
        simp only [gen]
        split <;> exact pauli_mem _ _
      · have hg : gen p * gen p = 1 := by
          simp only [gen]
          split <;> refine Subtype.ext ?_ <;>
            simp [pauli, pauliZString_zero, pauliXString_zero, pauliXString_mul_self,
              pauliZString_mul_self]
        simp only [Φ]
        calc W * gen p * W⁻¹ * (W * gen p * W⁻¹) = W * (gen p * gen p) * W⁻¹ := by group
          _ = 1 := by rw [hg, mul_one, mul_inv_cancel]
    refine ⟨_, hΦ.image (Function.invFunOn Φ (cliffordHierarchy ι (j + 2))), fun W hW => ?_⟩
    have hex : ∃ V ∈ cliffordHierarchy ι (j + 2), Φ V = Φ W := ⟨W, hW, rfl⟩
    set V := Function.invFunOn Φ (cliffordHierarchy ι (j + 2)) (Φ W) with hVdef
    have hV : Φ V = Φ W := Function.invFunOn_eq hex
    have hcomm : ∀ p, V⁻¹ * W * gen p = gen p * (V⁻¹ * W) := fun p => by
      have h : V * gen p * V⁻¹ = W * gen p * W⁻¹ := congrFun hV p
      calc V⁻¹ * W * gen p = V⁻¹ * (W * gen p * W⁻¹) * W := by group
        _ = gen p * (V⁻¹ * W) := by rw [← h]; group
    obtain ⟨c, hc⟩ := (LocalOperatorTest.supportedOn_empty_iff _).mp
      ((LocalOperatorTest.supportedOn_iff_commute ∅
        ((V⁻¹ * W : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι)).mpr fun f _ => by
        have hx := congrArg Subtype.val (hcomm (f, true))
        have hz := congrArg Subtype.val (hcomm (f, false))
        simp only [gen, Bool.false_eq_true, if_true, if_false, Submonoid.coe_mul, pauli,
          pauliZString_zero, pauliXString_zero, mul_one, one_mul] at hx hz
        exact ⟨by simpa [pauliX_eq_pauliXString] using hx,
          by simpa [pauliZ_eq_pauliZString] using hz⟩)
    refine ⟨c, V, ⟨Φ W, ⟨W, hW, rfl⟩, rfl⟩, ?_⟩
    calc (W : QubitSpace ι →L[ℂ] QubitSpace ι)
        = (V : QubitSpace ι →L[ℂ] QubitSpace ι) * ((V⁻¹ * W : unitary _) :
            QubitSpace ι →L[ℂ] QubitSpace ι) := by rw [← Submonoid.coe_mul, mul_inv_cancel_left]
      _ = c • (V : QubitSpace ι →L[ℂ] QubitSpace ι) := by rw [hc, mul_smul_comm, mul_one]

/-- From level `1` on a higher level contains the lower ones. -/
theorem level_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    cliffordHierarchy ι i ⊆ cliffordHierarchy ι j := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ k hk ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact ih.trans (level_subset_succ k)

/-- The ratio of two numbers with sum `(1 - ω) / √2` and product `-ω` is not a root of unity:
otherwise `1 / √2` would be an algebraic integer. -/
theorem ratio_pow_ne_one {lam mu : ℂ} (hsum : lam + mu = (Real.sqrt 2 : ℂ)⁻¹ * (1 - omega))
    (hprod : lam * mu = -(omega : ℂ)) {n : ℕ} (hn : 0 < n) : lam ^ n ≠ mu ^ n := by
  intro h
  have ho : (omega : ℂ) ≠ 0 := by simp
  have hl : lam ≠ 0 := fun h0 => by simp [h0] at hprod
  have hm : mu ≠ 0 := fun h0 => by simp [h0] at hprod
  have hs2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := fun h0 => by simp [h0] at hs2
  have hω : (omega : ℂ) * omega + 1 = Real.sqrt 2 * omega := by
    rw [omega_add_inv]
    field_simp
  have hr : ∀ x y : ℂ, y ≠ 0 → x ^ n = y ^ n → IsIntegral ℤ (x / y) := fun x y hy hxy => by
    refine IsIntegral.of_pow hn ?_
    rw [div_pow, hxy, div_self (pow_ne_zero n hy)]
    exact isIntegral_one
  have hid : lam / mu + mu / lam + 1 = -((Real.sqrt 2 : ℂ)⁻¹) := by
    have e : (lam + mu) ^ 2 / (lam * mu) = lam / mu + mu / lam + 2 := by field_simp; ring
    rw [hsum, hprod] at e
    have e' : ((Real.sqrt 2 : ℂ)⁻¹ * (1 - omega)) ^ 2 / -(omega : ℂ) =
        1 - (Real.sqrt 2 : ℂ)⁻¹ := by
      field_simp
      linear_combination (-1 : ℂ) * hω - (omega : ℂ) * hs2
    linear_combination e' - e
  have hint : IsIntegral ℤ ((Real.sqrt 2 : ℂ)⁻¹) := by
    have := (((hr lam mu hm h).add (hr mu lam hl h.symm)).add isIntegral_one).neg
    rwa [hid, neg_neg] at this
  have hhalf : IsIntegral ℤ (algebraMap ℚ ℂ (1 / 2)) := by
    have := hint.mul hint
    rwa [← mul_inv, hs2, show (2 : ℂ)⁻¹ = algebraMap ℚ ℂ (1 / 2) by simp] at this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hhalf)
  have hy' : ((2 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [show (y : ℚ) = 1 / 2 from hy]
    norm_num
  have := Int.cast_injective hy'
  omega

/-- No level from the third on is a group: each contains the `π/8` gate `T` and the Hadamard gate
`H`, it has finitely many elements up to a phase, and the powers of `T H` are all different up to
a phase. -/
theorem level_not_mul_closed (e : ι) (j : ℕ) :
    ∃ A ∈ cliffordHierarchy ι (j + 3), ∃ B ∈ cliffordHierarchy ι (j + 3),
      A * B ∉ cliffordHierarchy ι (j + 3) := by
  by_contra! hcl
  set H : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := ⟨hadamard e, hadamard_mem_unitary e⟩
    with hH
  set T := rot e omega with hT
  set U := T * H with hU
  have hT' : T ∈ cliffordHierarchy ι (j + 3) :=
    level_mono (by omega) (by omega) (tGate_mem_three_not_two e).1
  have hH' : H ∈ cliffordHierarchy ι (j + 3) :=
    level_mono (by omega) (by omega) ((mem_level_two_iff H).mpr (hadamard_mem_cliffordGroup e).1)
  have hpow : ∀ k : ℕ, U ^ (k + 1) ∈ cliffordHierarchy ι (j + 3) := fun k => by
    induction k with
    | zero => simpa using hcl T hT' H hH'
    | succ k ih => exact pow_succ U (k + 1) ▸ hcl _ ih U (hcl T hT' H hH')
  -- two powers are proportional, so some power is a scalar
  obtain ⟨F, hF, hcov⟩ := exists_finite_level (ι := ι) (j + 3)
  have := hF.to_subtype
  choose z V hV hz using fun k => hcov _ (hpow k)
  obtain ⟨n, hn, c, hc⟩ : ∃ n, 0 < n ∧ ∃ c : ℂ,
      ((U ^ n : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1 := by
    obtain ⟨a, b, hab, hVab⟩ :=
      Finite.exists_ne_map_eq_of_infinite fun k => (⟨V k, hV k⟩ : F)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hVab.symm (by omega)
    refine ⟨b - a, by omega, z b / z a, ?_⟩
    have hVab' : V a = V b := congrArg Subtype.val hVab
    have hza : z a ≠ 0 := fun h0 => by
      have h1 := hz a
      have h2 := Unitary.coe_star_mul_self (U ^ (a + 1))
      rw [h1, mul_smul_comm, h0] at h2
      have h3 := congrArg
        (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => (O (EuclideanSpace.single 0 1)).ofLp 0) h2
      simp at h3
    have h1 : ((U ^ (b + 1) : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) =
        (z b / z a) • ((U ^ (a + 1) : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      rw [hz b, hz a, hVab', smul_smul, div_mul_cancel₀ _ hza]
    rw [show U ^ (b - a) = U ^ (b + 1) * (U ^ (a + 1))⁻¹ by
      rw [eq_mul_inv_iff_mul_eq, ← pow_add]; congr 1; omega]
    rw [Submonoid.coe_mul, h1, smul_mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one]
  -- on the plane of `0` and `δ` the scalar gives the two eigenvalues the same power
  set δ : ι → ZMod 2 := Pi.single e 1 with hδ
  set a : ℂ := (Real.sqrt 2 : ℂ)⁻¹ with ha
  have hδe : δ e = 1 := by simp [hδ]
  have hne : (0 : ι → ZMod 2) ≠ δ := by simp [hδ, eq_comm]
  have hU0 : (U : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1) =
      a • ((omega : ℂ) • EuclideanSpace.single δ 1 + EuclideanSpace.single 0 1) := by
    simp [hU, hH, hT, mul_apply_eq_comp, hadamard_apply_single, rot_single, map_add, map_smul,
      ← hδ, hδe, ← ha]
  have hU1 : (U : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single δ 1) =
      a • (EuclideanSpace.single 0 1 - (omega : ℂ) • EuclideanSpace.single δ 1) := by
    simp [hU, hH, hT, mul_apply_eq_comp, hadamard_apply_single, rot_single, map_add, map_smul,
      ← hδ, hδe, ← ha, ZModModule.add_self, sub_eq_add_neg]
  have hval : ∀ l : ℂ, l * (a * (1 - omega) - l) = -(omega : ℂ) → l ^ n = c := fun l hl => by
    set v : QubitSpace ι :=
      a • EuclideanSpace.single 0 1 + (l - a) • EuclideanSpace.single δ 1 with hv
    have haa : 2 * a * a = 1 := by
      have : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
      rw [ha, mul_assoc, ← mul_inv, this]
      norm_num
    have hstep : (U : QubitSpace ι →L[ℂ] QubitSpace ι) v = l • v := by
      rw [hv, map_add, map_smul, map_smul, hU0, hU1]
      match_scalars
      · linear_combination (omega : ℂ) * haa + hl
      · ring
    have hk : ∀ k : ℕ, ((U ^ k : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) v = l ^ k • v :=
      fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Submonoid.coe_mul, mul_apply_eq_comp, hstep, map_smul, ih, smul_smul,
            pow_succ']
    have h := congrArg (fun w : QubitSpace ι => w.ofLp 0) (hk n)
    rw [hc] at h
    simp [hv, hne, ha] at h
    exact h.symm
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l * (a * (1 - omega) - l) = -(omega : ℂ) := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((a * (1 - omega)) ^ 2 + 4 * omega)
    exact ⟨(a * (1 - omega) + s) / 2, by linear_combination (1 / 4 : ℂ) * hs⟩
  refine ratio_pow_ne_one (lam := l) (mu := a * (1 - omega) - l) (by ring) hl hn ?_
  rw [hval l hl, hval _ (by linear_combination hl)]

end CliffordTest

end Quantum
