/-
Tests for the parameter of a root of a Cartan datum.
-/
import Canon.Published3.QuantumGroup.RootParameter
import Canon.CGP.Scalars
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Tests for `v_α` and `{n}_α`

* `(α, α)` is even on the root lattice, and `v_α ^ 2 = v ^ (α, α)`.
* `v_α = v ^ d i` for a simple root; `v_α` is invariant under the simple reflections and under
  `α ↦ -α`, so the parameter of a root is that of a simple root.
* `{n}_α = {1}_α [n]_α`, and `{1}_i (E_i F_i - F_i E_i) = K_i - K_i⁻¹` in `U_q(𝔤)`.
* `{n}_α` vanishes exactly when `v_α ^ (2 n) = 1`.
* Simply laced data, where `v_α = v` for all roots; type `G₂` with the two values `v` and `v ^ 3`;
  the values for `v = -1`.
* At `q = e^{iπ/r}` the symbol of a simple root with `d i = 1` is the symbol `{n}` of the unrolled
  quantum group of `sl(2)`.
-/

namespace Published3.QuantumGroup.RootParameterSanity

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*}

/-- The square length of an element of the root lattice is even, so the exponent `(α, α) / 2` is
not rounded. -/
theorem two_dvd_rootNorm (α : I → ℤ) : 2 ∣ C.rootNorm α := by
  classical
  have h : ∀ s : Finset I, 2 ∣ C.rootNorm (∑ i ∈ s, α i • Pi.single i 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [C.rootNorm_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, C.rootNorm_add, C.rootNorm_smul, C.rootNorm_single]
      exact dvd_add (dvd_add ((Dvd.intro _ rfl).mul_left _) (Dvd.intro _ rfl)) ih
  have h1 := h Finset.univ
  have h2 : ∑ i, α i • (Pi.single i 1 : I → ℤ) = α := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [h2] at h1

/-- `v_α ^ 2 = v ^ (α, α)`: this is the parameter that the source calls `q_α`, for `q = v ^ 2`. -/
theorem rootParameter_sq [Ring k] (v : kˣ) (α : I → ℤ) :
    rootParameter C v α ^ 2 = v ^ C.rootNorm α := by
  rw [rootParameter, ← zpow_natCast, ← zpow_mul]
  congr 1
  exact Int.ediv_mul_cancel (two_dvd_rootNorm C α)

/-- The parameter of the simple root `α_i` is `v ^ d i`. -/
theorem rootParameter_single [DecidableEq I] [Ring k] (v : kˣ) (i : I) :
    rootParameter C v (Pi.single i 1) = v ^ C.d i := by
  rw [rootParameter, C.rootNorm_single, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]

/-- The parameter is invariant under the simple reflections and under `α ↦ -α`. -/
theorem rootParameter_rootReflection_and_neg [DecidableEq I] [Ring k] (v : kˣ) (i : I)
    (α : I → ℤ) :
    rootParameter C v (C.rootReflection i α) = rootParameter C v α ∧
      rootParameter C v (-α) = rootParameter C v α := by
  simp only [rootParameter, C.rootNorm_rootReflection, C.rootNorm_neg, and_self]

/-- The parameter of a root is that of some simple root. -/
theorem exists_rootParameter_eq [Ring k] (v : kˣ) {α : I → ℤ} (hα : α ∈ C.roots) :
    ∃ i, rootParameter C v α = v ^ C.d i := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hα
  exact ⟨i, by rw [rootParameter, hi, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]⟩

/-- `{0}_α = 0`, `{-n}_α = -{n}_α`, and the symbol of `-α` is that of `α`. -/
theorem rootBrace_zero_and_neg [Ring k] (v : kˣ) (α : I → ℤ) (n : ℤ) :
    rootBrace C v α 0 = 0 ∧ rootBrace C v α (-n) = -rootBrace C v α n ∧
      rootBrace C v (-α) n = rootBrace C v α n := by
  refine ⟨by simp [rootBrace], by simp [rootBrace], ?_⟩
  simp only [rootBrace, rootParameter, C.rootNorm_neg]

/-- The addition rule `{m + n}_α = v_α^m {n}_α + v_α^(-n) {m}_α`. -/
theorem rootBrace_add [CommRing k] (v : kˣ) (α : I → ℤ) (m n : ℤ) :
    rootBrace C v α (m + n) =
      ((rootParameter C v α ^ m : kˣ) : k) * rootBrace C v α n +
        ((rootParameter C v α ^ (-n) : kˣ) : k) * rootBrace C v α m := by
  simp only [rootBrace, mul_sub, ← Units.val_mul, ← zpow_add, neg_add]
  rw [add_comm (-n) m, add_comm (-n) (-m)]
  abel

/-- The quantum integer of the root: `{1}_α [n]_α = {n}_α`. -/
theorem rootBrace_one_mul_qInt [CommRing k] (v : kˣ) (α : I → ℤ) (n : ℤ) :
    rootBrace C v α 1 * qInt (rootParameter C v α) n = rootBrace C v α n := by
  rw [rootBrace, zpow_one, zpow_neg_one, sub_inv_mul_qInt, rootBrace]

/-- The symbol `{n}_α` vanishes exactly when `v_α ^ (2 n) = 1`. -/
theorem rootBrace_eq_zero_iff [Ring k] (v : kˣ) (α : I → ℤ) (n : ℤ) :
    rootBrace C v α n = 0 ↔ rootParameter C v α ^ (2 * n) = 1 := by
  rw [rootBrace, sub_eq_zero, Units.val_inj, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, two_mul]

/-- **The commutator of the generators**: `{1}_i (E_i F_i - F_i E_i) = K_i - K_i⁻¹` in the quantized
enveloping algebra, when `q_i` is not its own inverse. -/
theorem rootBrace_one_smul_commutator [DecidableEq I] [Field k] {Λ : Type*} [AddCommGroup Λ]
    (q : kˣ) (R : LatticeDatum C Λ) (i : I) (hq : q ^ C.d i ≠ (q ^ C.d i)⁻¹) :
    rootBrace C q (Pi.single i 1) 1 •
        (Uq.E k q R i * Uq.F k q R i - Uq.F k q R i * Uq.E k q R i) =
      Uq.K k q R (R.root i) - Uq.K k q R (-R.root i) := by
  have h : rootBrace C q (Pi.single i 1) 1 ≠ 0 := by
    rw [rootBrace, zpow_one, zpow_neg_one, rootParameter_single]
    exact fun h => hq (Units.ext (sub_eq_zero.mp h))
  rw [Uq.E_mul_F_sub, smul_smul]
  have h1 : rootBrace C q (Pi.single i 1) 1 =
      ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) := by
    rw [rootBrace, zpow_one, zpow_neg_one, rootParameter_single]
  rw [← h1, mul_inv_cancel₀ h, one_smul]

/-- When all symmetrizers are `1`, as for the types `A`, `D` and `E`, the parameter of every root
is `v`. -/
theorem rootParameter_of_isSymmetric [Ring k] (hC : C.IsSymmetric) (v : kˣ) {α : I → ℤ}
    (hα : α ∈ C.roots) : rootParameter C v α = v := by
  obtain ⟨i, hi⟩ := exists_rootParameter_eq C v hα
  rw [hi, hC i, pow_one]

/-- **Type `G₂`**: the short simple root has the parameter `v`, the long simple root and the
highest root have the parameter `v ^ 3`, and the highest short root has the parameter `v`. -/
theorem typeG2_rootParameter [Ring k] (v : kˣ) :
    rootParameter CartanDatum.typeG2 v ![1, 0] = v ∧
      rootParameter CartanDatum.typeG2 v ![0, 1] = v ^ 3 ∧
      rootParameter CartanDatum.typeG2 v ![3, 2] = v ^ 3 ∧
      rootParameter CartanDatum.typeG2 v ![2, 1] = v := by
  have h1 : CartanDatum.typeG2.rootNorm ![1, 0] / 2 = 1 := by decide
  have h2 : CartanDatum.typeG2.rootNorm ![0, 1] / 2 = (3 : ℕ) := by decide
  have h3 : CartanDatum.typeG2.rootNorm ![3, 2] / 2 = (3 : ℕ) := by decide
  have h4 : CartanDatum.typeG2.rootNorm ![2, 1] / 2 = 1 := by decide
  simp only [rootParameter, h1, h2, h3, h4, zpow_one, zpow_natCast, and_self]

/-- For `v = -1`, where only the parity of `d_α` counts, the two simple roots of type `G₂` have the
parameter `-1`; in type `B₂` the long simple root has the parameter `1`. -/
theorem rootParameter_neg_one :
    rootParameter CartanDatum.typeG2 (-1 : ℤˣ) ![1, 0] = -1 ∧
      rootParameter CartanDatum.typeG2 (-1 : ℤˣ) ![0, 1] = -1 ∧
      rootParameter CartanDatum.typeB2 (-1 : ℤˣ) ![0, 1] = 1 := by
  decide

/-- **Type `G₂`**: `{n} = v^(3n) - v^(-3n)` for the long simple root; it is not `v^n - v^(-n)`. -/
theorem typeG2_rootBrace [Ring k] (v : kˣ) (n : ℤ) :
    rootBrace CartanDatum.typeG2 v ![0, 1] n =
      ((v ^ (3 * n) : kˣ) : k) - ((v ^ (-(3 * n)) : kˣ) : k) := by
  rw [rootBrace, (typeG2_rootParameter v).2.1, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_neg]
  rfl

/-- **A numerical value**: `{2} = 2^2 - 2^(-2) = 15 / 4` for the short simple root of `G₂` and
`v = 2`. -/
theorem typeG2_rootBrace_two :
    rootBrace CartanDatum.typeG2 (Units.mk0 (2 : ℚ) two_ne_zero) ![1, 0] 2 = 15 / 4 := by
  rw [rootBrace, (typeG2_rootParameter _).1]
  norm_num [zpow_ofNat]

theorem qPow_ne_zero (r : ℕ) : CGP.qPow r 1 ≠ 0 :=
  Complex.exp_ne_zero _

/-- The symbol `{n} = q ^ n - q ^ (-n)` of the unrolled quantum group of `sl(2)`, where
`q = e^{iπ/r}`. -/
theorem rootBrace_eq_qBrace [DecidableEq I] (r : ℕ) {i : I} (hi : C.d i = 1) (n : ℤ) :
    rootBrace C (Units.mk0 (CGP.qPow r 1) (qPow_ne_zero r)) (Pi.single i 1) n = CGP.qBrace r n := by
  have h : ∀ m : ℤ, CGP.qPow r 1 ^ m = CGP.qPow r m := fun m => by
    rw [CGP.qPow, CGP.qPow, ← Complex.exp_int_mul]
    congr 1
    ring
  rw [rootBrace, rootParameter_single, hi, pow_one, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, h, h, CGP.qBrace, Int.cast_neg]

end Published3.QuantumGroup.RootParameterSanity
