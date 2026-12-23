/-
Tests for the simple weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.Lemmas.QuantumGroup.UnrolledTensorDecomposition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `typicalModule`, `standardModule`, `oneDimModule`, `sigmaModule`

* `V_α`: dimension `r`; the highest weight vector `v_0` is killed by `E`, has weight
  `α + r - 1` and generates the module under `F`; the actions of `H`, `K`, `F`, `E` on the basis,
  with `E v_j = ({j}{j - α} / {1}²) v_(j-1)`; its degree is the class of `α + r - 1` and not the
  class of `α + r`; it is simple for `α` not an integer or a multiple of `r`, and not simple for
  the other integers.
* `S_i`: dimension `i + 1`, highest weight `i`, the actions on the basis, the degree, simplicity.
* `ℂ^H_(k r)`: dimension one, `E` and `F` act by zero, `H` by `k r` and `K` by `(-1) ^ k`.
* `σ ^ k`: `H` acts by `2 k r` for odd `r` and by `k r` for even `r`; the degree is zero, and the
  `σ ^ k` are exactly the one-dimensional modules of degree zero.
* The coincidences `S_0 = ℂ^H_0` and `S_(r-1) = V_0`.
* Tensor products in the category of weight modules: `V_α ⊗ ℂ^H_(m r) ≅ V_(α + m r)`,
  `V_α ⊗ σ ^ k ≅ V_(α + 2 k r')`, `S_(r-1) ⊗ ℂ^H_(k r) ≅ V_(k r)`,
  `σ ^ k ⊗ σ ^ l ≅ σ ^ (k + l)`, and `ℂ^H_0` is the unit.
* Each family consists of pairwise non-isomorphic modules.
* `V_α` in the category of weight modules: it is projective for `α` not an integer or a multiple
  of `r` and not projective for the other integers; the universal property of its highest weight
  vector; its endomorphisms are the scalars; `V_α ⊗ V_β` is the direct sum of the modules
  `V_(α + β + k)`, `k ∈ {-(r - 1), -(r - 3), …, r - 1}`, when `α + β` is not an integer, and
  for `r ≥ 2` the module `V_0 ⊗ V_0` is not; each space of morphisms `V_α ⟶ V_β ⊗ V_γ` has
  dimension at most one; the open Hopf link of `V_β` around `V_α` is the scalar
  `∑_j q ^ (α (β + r - 1 - 2 j))`; a right trace on the projective modules takes the values
  `d(α)` on the identities of the `V_α`, and every right trace takes values there in the ratio
  `r {α} / {r α}`.
-/

namespace QuantumGroup.UnrolledSl2.SimpleSanity

open CGP CategoryTheory MonoidalCategory
open scoped TensorProduct

section Typical

/-- Value.  The module `V_α` has dimension `r`. -/
theorem finrank_typicalModule (r : ℕ) (α : ℂ) :
    Module.finrank ℂ (typicalModule r α).obj.V = r :=
  Module.finrank_fin_fun ℂ

/-- Value.  The first basis vector of `V_α` is a highest weight vector: `E` kills it. -/
theorem typicalModule_E_highest {r : ℕ} (hr : 0 < r) (α : ℂ) :
    (typicalModule r α).obj.ρ E (Pi.single ⟨0, hr⟩ 1) = 0 :=
  highestWeightRep_E_single_zero _ hr

/-- Value.  The highest weight of `V_α` is `α + r - 1`. -/
theorem typicalModule_H_highest {r : ℕ} (hr : 0 < r) (α : ℂ) :
    (typicalModule r α).obj.ρ H (Pi.single ⟨0, hr⟩ 1) =
      (α + r - 1) • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
  have h := highestWeightRep_H_single (hwCoeff_cast_self r (α + r - 1)) (⟨0, hr⟩ : Fin r)
  simpa using h

/-- Value.  On `V_α` the basis vector `v_j` has weight `α + r - 1 - 2 j`. -/
theorem typicalModule_H_single (r : ℕ) (α : ℂ) (j : Fin r) :
    (typicalModule r α).obj.ρ H (Pi.single j 1) =
      (α + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) :=
  highestWeightRep_H_single _ j

/-- Value.  On `V_α` the generator `K` multiplies `v_j` by `q ^ (α + r - 1 - 2 j)`. -/
theorem typicalModule_K_single (r : ℕ) (α : ℂ) (j : Fin r) :
    (typicalModule r α).obj.ρ K (Pi.single j 1) =
      qPow r (α + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) :=
  highestWeightRep_K_single _ j

/-- Value.  On `V_α` the generator `F` sends `v_j` to `v_(j+1)`. -/
theorem typicalModule_F_single {r : ℕ} (α : ℂ) {j : ℕ} (hj : j + 1 < r) :
    (typicalModule r α).obj.ρ F (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1) =
      (Pi.single ⟨j + 1, hj⟩ 1 : Fin r → ℂ) :=
  highestWeightRep_F_single _ hj

/-- Value.  On `V_α` the generator `F` kills the last basis vector `v_(r-1)`. -/
theorem typicalModule_F_last (m : ℕ) (α : ℂ) :
    (typicalModule (m + 1) α).obj.ρ F (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) = 0 :=
  highestWeightRep_F_single_last _ rfl

/-- Value.  On `V_α` the generator `E` sends `v_(j+1)` to `({j+1}{j+1-α} / {1}²) v_j`, the
form in which the literature writes the action. -/
theorem typicalModule_E_single_succ {r : ℕ} (α : ℂ) {j : ℕ} (hj : j + 1 < r) :
    (typicalModule r α).obj.ρ E (Pi.single ⟨j + 1, hj⟩ 1) =
      (qBrace r ((j + 1 : ℕ) : ℂ) * qBrace r (((j + 1 : ℕ) : ℂ) - α) / qBrace r 1 ^ 2) •
        (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1 : Fin r → ℂ) := by
  rw [← hwCoeff_typical (by omega)]
  exact highestWeightRep_E_single_succ _ hj

/-- Property.  The highest weight vector generates `V_α` under `F`: `F ^ j v_0 = v_j`. -/
theorem typicalModule_F_pow_highest {r : ℕ} (α : ℂ) {j : ℕ} (hj : j < r) :
    ((typicalModule r α).obj.ρ F ^ j) (Pi.single ⟨0, Nat.zero_lt_of_lt hj⟩ 1) =
      (Pi.single ⟨j, hj⟩ 1 : Fin r → ℂ) :=
  highestWeightRep_F_pow_single_zero _ hj

/-- Value.  The degree of `V_α` is the class of `α + r - 1` modulo `2 ℤ`. -/
theorem typicalModule_hasDegree (r : ℕ) (α : ℂ) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk (α + r - 1)) (typicalModule r α) := by
  intro μ hμ
  obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨((j : ℕ) : ℤ), ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- Non-example.  The degree of `V_α` is not the class of `α + r`. -/
theorem not_typicalModule_hasDegree {r : ℕ} (hr : 0 < r) (α : ℂ) :
    ¬ WeightModuleB.hasDegree r (QuotientAddGroup.mk (α + r)) (typicalModule r α) := by
  intro h
  have h1 := h (α + r - 1) ((hasEigenvalue_highestWeightRep_H_iff _ _).2 ⟨⟨0, hr⟩, by simp⟩)
  rw [QuotientAddGroup.eq] at h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [zsmul_eq_mul] at hn
    linear_combination hn
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Property.  For `α` not an integer, or an integer multiple of `r`, the module `V_α` is
simple: a subspace stable under `E` and `F` is zero or everything. -/
theorem typicalModule_simple {r : ℕ} {α : ℂ} (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r)
    (W : Submodule ℂ (typicalModule r α).obj.V)
    (hE : ∀ w ∈ W, (typicalModule r α).obj.ρ E w ∈ W)
    (hF : ∀ w ∈ W, (typicalModule r α).obj.ρ F w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · exact Or.inr (highestWeightRep_eq_top_of_stable _
      (fun j hj hjr => hwCoeff_typical_ne_zero hα hj hjr) W hE hF hW)

/-- Non-example.  For an integer `a` that is not a multiple of `r`, the module with the same
matrices is not simple: some subspace stable under `E`, `F`, `H` is neither zero nor
everything. -/
theorem typicalModule_not_simple {r : ℕ} (hr : r ≠ 0) (a : ℤ) (ha : ¬ (r : ℤ) ∣ a) :
    ∃ W : Submodule ℂ (typicalModule r (a : ℂ)).obj.V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ w ∈ W, (typicalModule r (a : ℂ)).obj.ρ E w ∈ W) ∧
      (∀ w ∈ W, (typicalModule r (a : ℂ)).obj.ρ F w ∈ W) ∧
      (∀ w ∈ W, (typicalModule r (a : ℂ)).obj.ρ H w ∈ W) := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
  have hpos : 0 < (r : ℤ) := by omega
  have h1 : 0 ≤ a % r := Int.emod_nonneg a hr'
  have h2 : a % r < r := Int.emod_lt_of_pos a hpos
  have h3 : a % r ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  have hm : ((a % r).toNat : ℤ) = a % r := Int.toNat_of_nonneg h1
  refine highestWeightRep_exists_stable _ (m := (a % r).toNat) (by omega) (by omega) ?_
  refine hwCoeff_typical_eq_zero hr ?_
  rw [hm]
  exact ⟨a / r, by linarith [Int.mul_ediv_add_emod a r]⟩

/-- Example.  At `r = 2` the module `V_α` has the basis `v_0`, `v_1` with
`E v_1 = ({1}{1 - α} / {1}²) v_0`. -/
theorem typicalModule_two_E (α : ℂ) :
    (typicalModule 2 α).obj.ρ E (Pi.single 1 1) =
      (qBrace 2 1 * qBrace 2 (1 - α) / qBrace 2 1 ^ 2) • (Pi.single 0 1 : Fin 2 → ℂ) := by
  have h := typicalModule_E_single_succ (r := 2) α (j := 0) (by norm_num)
  simpa using h

end Typical

section Standard

/-- Value.  The module `S_i` has dimension `i + 1`. -/
theorem finrank_standardModule (r : ℕ) (i : Fin r) :
    Module.finrank ℂ (standardModule r i).obj.V = i + 1 :=
  Module.finrank_fin_fun ℂ

/-- Value.  The first basis vector of `S_i` is a highest weight vector: `E` kills it. -/
theorem standardModule_E_highest (r : ℕ) (i : Fin r) :
    (standardModule r i).obj.ρ E (Pi.single ⟨0, Nat.succ_pos i⟩ 1) = 0 :=
  highestWeightRep_E_single_zero _ (Nat.succ_pos i)

/-- Value.  On `S_i` the basis vector `v_j` has weight `i - 2 j`; the highest weight is `i`. -/
theorem standardModule_H_single (r : ℕ) (i : Fin r) (j : Fin (Nat.succ i)) :
    (standardModule r i).obj.ρ H (Pi.single j 1) =
      (((i : ℕ) : ℂ) - 2 * (j : ℕ)) • (Pi.single j 1 : Fin (Nat.succ i) → ℂ) :=
  highestWeightRep_H_single _ j

/-- Value.  On `S_i` the generator `K` multiplies `v_j` by `q ^ (i - 2 j)`. -/
theorem standardModule_K_single (r : ℕ) (i : Fin r) (j : Fin (Nat.succ i)) :
    (standardModule r i).obj.ρ K (Pi.single j 1) =
      qPow r (((i : ℕ) : ℂ) - 2 * (j : ℕ)) • (Pi.single j 1 : Fin (Nat.succ i) → ℂ) :=
  highestWeightRep_K_single _ j

/-- Value.  On `S_i` the generator `F` sends `v_j` to `v_(j+1)`. -/
theorem standardModule_F_single {r : ℕ} (i : Fin r) {j : ℕ} (hj : j + 1 < Nat.succ i) :
    (standardModule r i).obj.ρ F (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1) =
      (Pi.single ⟨j + 1, hj⟩ 1 : Fin (Nat.succ i) → ℂ) :=
  highestWeightRep_F_single _ hj

/-- Value.  On `S_i` the generator `F` kills the last basis vector `v_i`. -/
theorem standardModule_F_last (r : ℕ) (i : Fin r) :
    (standardModule r i).obj.ρ F (Pi.single ⟨i, Nat.lt_succ_self i⟩ 1) = 0 :=
  highestWeightRep_F_single_last _ rfl

/-- Value.  On `S_i` the generator `E` sends `v_(j+1)` to `({j+1}{i-j} / {1}²) v_j`. -/
theorem standardModule_E_single_succ {r : ℕ} (i : Fin r) {j : ℕ} (hj : j + 1 < Nat.succ i) :
    (standardModule r i).obj.ρ E (Pi.single ⟨j + 1, hj⟩ 1) =
      (qBrace r ((j + 1 : ℕ) : ℂ) * qBrace r (((i : ℕ) : ℂ) - (j : ℕ)) / qBrace r 1 ^ 2) •
        (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1 : Fin (Nat.succ i) → ℂ) := by
  have h := highestWeightRep_E_single_succ (hwCoeff_natCast_succ r i) hj
  have h1 : ((i : ℕ) : ℂ) + 1 - ((j + 1 : ℕ) : ℂ) = ((i : ℕ) : ℂ) - (j : ℕ) := by
    push_cast
    ring
  rw [hwCoeff, h1] at h
  exact h

/-- Value.  The degree of `S_i` is the class of `i` modulo `2 ℤ`. -/
theorem standardModule_hasDegree (r : ℕ) (i : Fin r) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk ((i : ℕ) : ℂ)) (standardModule r i) := by
  intro μ hμ
  obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨((j : ℕ) : ℤ), ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- Non-example.  The degree of `S_i` is not the class of `i + 1`. -/
theorem not_standardModule_hasDegree (r : ℕ) (i : Fin r) :
    ¬ WeightModuleB.hasDegree r (QuotientAddGroup.mk (((i : ℕ) : ℂ) + 1)) (standardModule r i) := by
  intro h
  have h1 := h ((i : ℕ) : ℂ)
    ((hasEigenvalue_highestWeightRep_H_iff _ _).2 ⟨⟨0, Nat.succ_pos i⟩, by simp⟩)
  rw [QuotientAddGroup.eq] at h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  have h2 : ((2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [zsmul_eq_mul] at hn
    linear_combination hn
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Property.  The module `S_i` is simple: a subspace stable under `E` and `F` is zero or
everything. -/
theorem standardModule_simple {r : ℕ} (i : Fin r) (W : Submodule ℂ (standardModule r i).obj.V)
    (hE : ∀ w ∈ W, (standardModule r i).obj.ρ E w ∈ W)
    (hF : ∀ w ∈ W, (standardModule r i).obj.ρ F w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · exact Or.inr (highestWeightRep_eq_top_of_stable _
      (fun j hj hji => hwCoeff_standard_ne_zero hj (Nat.lt_succ_iff.1 hji) i.2) W hE hF hW)

end Standard

section OneDim

/-- Value.  The module `ℂ^H_(k r)` has dimension one. -/
theorem finrank_oneDimModule (r : ℕ) [NeZero r] (k : ℤ) :
    Module.finrank ℂ (oneDimModule r k).obj.V = 1 :=
  Module.finrank_fin_fun ℂ

/-- Value.  On `ℂ^H_(k r)` the generator `E` acts by zero. -/
theorem oneDimModule_E (r : ℕ) [NeZero r] (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ E v = 0 := by
  funext i
  rw [highestWeightRep_E_apply, dif_neg (by omega)]
  rfl

/-- Value.  On `ℂ^H_(k r)` the generator `F` acts by zero. -/
theorem oneDimModule_F (r : ℕ) [NeZero r] (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ F v = 0 := by
  funext i
  rw [highestWeightRep_F_apply, if_neg (by omega)]
  rfl

/-- Value.  On `ℂ^H_(k r)` the generator `H` acts by the scalar `k r`. -/
theorem oneDimModule_H (r : ℕ) [NeZero r] (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ H v = ((k : ℂ) * r) • v := by
  funext i
  rw [highestWeightRep_H_apply]
  simp

/-- Value.  On `ℂ^H_(k r)` the generator `K` acts by the scalar `q ^ (k r) = (-1) ^ k`. -/
theorem oneDimModule_K (r : ℕ) [NeZero r] (k : ℤ) (v : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ K v = ((-1 : ℂ) ^ k) • v := by
  funext i
  rw [highestWeightRep_K_apply]
  simp [qPow_intCast_mul_cast_self (NeZero.ne r)]

/-- Value.  The degree of `ℂ^H_(k r)` is the class of `k r` modulo `2 ℤ`. -/
theorem oneDimModule_hasDegree (r : ℕ) [NeZero r] (k : ℤ) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk ((k : ℂ) * r)) (oneDimModule r k) := by
  intro μ hμ
  obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
  simp

end OneDim

section Sigma

/-- Value.  The module `σ ^ k` has dimension one. -/
theorem finrank_sigmaModule (r : ℕ) [NeZero r] (k : ℤ) :
    Module.finrank ℂ (sigmaModule r k).obj.V = 1 :=
  Module.finrank_fin_fun ℂ

/-- Value.  For odd `r` the generator `H` acts on `σ ^ k` by the scalar `2 k r`. -/
theorem sigmaModule_H_of_odd {r : ℕ} [NeZero r] (hr : Odd r) (k : ℤ)
    (v : (sigmaModule r k).obj.V) :
    (sigmaModule r k).obj.ρ H v = (2 * (k : ℂ) * r) • v := by
  have h : ¬ Even r := Nat.not_even_iff_odd.2 hr
  funext i
  rw [highestWeightRep_H_apply]
  simp [if_neg h]

/-- Value.  For even `r` the generator `H` acts on `σ ^ k` by the scalar `k r`. -/
theorem sigmaModule_H_of_even {r : ℕ} [NeZero r] (hr : Even r) (k : ℤ)
    (v : (sigmaModule r k).obj.V) :
    (sigmaModule r k).obj.ρ H v = ((k : ℂ) * r) • v := by
  funext i
  rw [highestWeightRep_H_apply]
  simp [if_pos hr]

/-- Value.  For odd `r` the generator `K` acts on `σ ^ k` as the identity. -/
theorem sigmaModule_K_of_odd {r : ℕ} [NeZero r] (hr : Odd r) (k : ℤ)
    (v : (sigmaModule r k).obj.V) : (sigmaModule r k).obj.ρ K v = v := by
  have h : ¬ Even r := Nat.not_even_iff_odd.2 hr
  funext i
  rw [highestWeightRep_K_apply]
  have h2 : qPow r (2 * (k : ℂ) * r) = 1 := by
    have h3 := qPow_intCast_mul_cast_self (NeZero.ne r) (2 * k)
    rw [zpow_mul] at h3
    simpa using h3
  simp [if_neg h, h2]

/-- Value.  For even `r` the generator `K` acts on `σ ^ k` by the sign `(-1) ^ k`. -/
theorem sigmaModule_K_of_even {r : ℕ} [NeZero r] (hr : Even r) (k : ℤ)
    (v : (sigmaModule r k).obj.V) : (sigmaModule r k).obj.ρ K v = ((-1 : ℂ) ^ k) • v := by
  funext i
  rw [highestWeightRep_K_apply]
  simp [if_pos hr, qPow_intCast_mul_cast_self (NeZero.ne r)]

/-- Value.  The degree of `σ ^ k` is zero: its weight `2 k r'` is an even integer. -/
theorem sigmaModule_hasDegree (r : ℕ) [NeZero r] (k : ℤ) :
    WeightModuleB.hasDegree r 0 (sigmaModule r k) := by
  intro μ hμ
  obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
  rw [QuotientAddGroup.eq_zero_iff]
  have hj : ((j : Fin 1) : ℕ) = 0 := by omega
  rw [hj]
  by_cases hr : Even r
  · rw [if_pos hr]
    obtain ⟨s, hs⟩ := hr
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k * s, ?_⟩
    rw [hs, zsmul_eq_mul]
    push_cast
    ring
  · rw [if_neg hr]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k * r, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring

/-- Property.  The one-dimensional modules of degree zero are exactly the modules `σ ^ k`: this
is why `σ` has weight `2 r'` and not `r`. -/
theorem oneDimModule_hasDegree_zero_iff (r : ℕ) [NeZero r] (m : ℤ) :
    WeightModuleB.hasDegree r 0 (oneDimModule r m) ↔
      ∃ k : ℤ, oneDimModule r m = sigmaModule r k := by
  constructor
  · intro h
    have h1 := h ((m : ℂ) * r)
      ((hasEigenvalue_highestWeightRep_H_iff _ _).2 ⟨0, by simp⟩)
    rw [QuotientAddGroup.eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    rw [zsmul_eq_mul] at hn
    have h2 : n * 2 = m * r := by exact_mod_cast hn
    by_cases hr : Even r
    · exact ⟨m, by simp only [sigmaModule, if_pos hr]⟩
    · have h3 : Even (m * r) := ⟨n, by rw [← h2]; ring⟩
      have h4 : Even m := by
        rcases Int.even_mul.1 h3 with h4 | h4
        · exact h4
        · exact absurd ((Int.even_coe_nat r).1 h4) hr
      obtain ⟨k, hk⟩ := h4
      refine ⟨k, ?_⟩
      simp only [sigmaModule, if_neg hr]
      rw [hk, two_mul]
  · rintro ⟨k, hk⟩
    rw [hk]
    exact sigmaModule_hasDegree r k

end Sigma

section Coincidences

/-- Link.  The redundancy `S_0 = ℂ^H_0` of the list of simple modules. -/
theorem standardModule_zero (r : ℕ) [NeZero r] :
    standardModule r ⟨0, NeZero.pos r⟩ = oneDimModule r 0 := by
  apply CategoryTheory.ObjectProperty.FullSubcategory.ext
  exact highestWeightRep_congr (by simp) _ _

/-- Link.  The redundancy `S_(r-1) = V_0` of the list of simple modules. -/
theorem standardModule_last (m : ℕ) :
    standardModule (m + 1) (Fin.last m) = typicalModule (m + 1) 0 := by
  apply CategoryTheory.ObjectProperty.FullSubcategory.ext
  exact highestWeightRep_congr (by push_cast; ring) _ _

/-- Link.  The module `σ ^ 0` is the one-dimensional module `ℂ^H_0`. -/
theorem sigmaModule_zero (r : ℕ) [NeZero r] : sigmaModule r 0 = oneDimModule r 0 := by
  apply CategoryTheory.ObjectProperty.FullSubcategory.ext
  exact highestWeightRep_congr (by simp) _ _

end Coincidences

section Tensor

/-- Property.  Tensoring `V_α` with the one-dimensional module `ℂ^H_(m r)` shifts the parameter:
`V_α ⊗ ℂ^H_(m r) ≅ V_(α + m r)`. -/
theorem typicalModule_tensor_oneDimModule (r : ℕ) [NeZero r] (α : ℂ) (m : ℤ) :
    Nonempty (typicalModule r α ⊗ oneDimModule r m ≅ typicalModule r (α + m * r)) :=
  (nonempty_tensor_oneDim_iso (NeZero.ne r) _ m rfl _ (by ring) _).map
    fun e => ObjectProperty.isoMk _ e

/-- Property.  For odd `r`, where `r' = r`: `V_α ⊗ σ ^ k ≅ V_(α + 2 k r)`. -/
theorem typicalModule_tensor_sigmaModule_of_odd {r : ℕ} [NeZero r] (hr : Odd r) (α : ℂ) (k : ℤ) :
    Nonempty (typicalModule r α ⊗ sigmaModule r k ≅ typicalModule r (α + 2 * k * r)) := by
  have h : ¬ Even r := Nat.not_even_iff_odd.2 hr
  exact (nonempty_tensor_oneDim_iso (NeZero.ne r) _ (2 * k) (by rw [if_neg h]) _
    (by push_cast; ring) _).map fun e => ObjectProperty.isoMk _ e

/-- Property.  For even `r`, where `2 r' = r`: `V_α ⊗ σ ^ k ≅ V_(α + k r)`. -/
theorem typicalModule_tensor_sigmaModule_of_even {r : ℕ} [NeZero r] (hr : Even r) (α : ℂ)
    (k : ℤ) : Nonempty (typicalModule r α ⊗ sigmaModule r k ≅ typicalModule r (α + k * r)) :=
  (nonempty_tensor_oneDim_iso (NeZero.ne r) _ k (by rw [if_pos hr]) _ (by ring) _).map
    fun e => ObjectProperty.isoMk _ e

/-- Property.  The redundancy `S_(r-1) ⊗ ℂ^H_(k r) ≅ V_(k r)` of the list of simple modules. -/
theorem standardModule_last_tensor_oneDimModule (m : ℕ) (k : ℤ) :
    Nonempty (standardModule (m + 1) (Fin.last m) ⊗ oneDimModule (m + 1) k ≅
      typicalModule (m + 1) (k * (m + 1 : ℕ))) :=
  (nonempty_tensor_oneDim_iso (Nat.succ_ne_zero m) _ k rfl _ (by push_cast; ring) _).map
    fun e => ObjectProperty.isoMk _ e

/-- Property.  `ℂ^H_(k r) ⊗ ℂ^H_(l r) ≅ ℂ^H_((k + l) r)`. -/
theorem oneDimModule_tensor_oneDimModule (r : ℕ) [NeZero r] (k l : ℤ) :
    Nonempty (oneDimModule r k ⊗ oneDimModule r l ≅ oneDimModule r (k + l)) :=
  (nonempty_tensor_oneDim_iso (NeZero.ne r) _ l rfl _ (by push_cast; ring) _).map
    fun e => ObjectProperty.isoMk _ e

/-- Property.  The modules `σ ^ k` multiply as powers: `σ ^ k ⊗ σ ^ l ≅ σ ^ (k + l)`. -/
theorem sigmaModule_tensor_sigmaModule (r : ℕ) [NeZero r] (k l : ℤ) :
    Nonempty (sigmaModule r k ⊗ sigmaModule r l ≅ sigmaModule r (k + l)) := by
  have h := oneDimModule_tensor_oneDimModule r (if Even r then k else 2 * k)
    (if Even r then l else 2 * l)
  have h2 : (if Even r then k else 2 * k) + (if Even r then l else 2 * l) =
      if Even r then k + l else 2 * (k + l) := by
    split_ifs <;> ring
  rw [h2] at h
  exact h

/-- Property.  The module `ℂ^H_0` is the unit of the tensor product, the trivial module. -/
theorem oneDimModule_zero_iso_unit (r : ℕ) [NeZero r] :
    Nonempty (oneDimModule r 0 ≅ 𝟙_ (WeightModuleB r)) :=
  (nonempty_oneDim_zero_iso_unit (by simp) _).map fun e => ObjectProperty.isoMk _ e

end Tensor

section Classification

/-- Property.  The modules `V_α` are pairwise non-isomorphic. -/
theorem typicalModule_iso_iff {r : ℕ} (hr : r ≠ 0) (α β : ℂ) :
    Nonempty (typicalModule r α ≅ typicalModule r β) ↔ α = β := by
  constructor
  · rintro ⟨e⟩
    have h := eq_of_highestWeightRep_iso hr _ _ ((ObjectProperty.ι _).mapIso e)
    linear_combination h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Property.  The modules `ℂ^H_(k r)` are pairwise non-isomorphic. -/
theorem oneDimModule_iso_iff (r : ℕ) [NeZero r] (k l : ℤ) :
    Nonempty (oneDimModule r k ≅ oneDimModule r l) ↔ k = l := by
  constructor
  · rintro ⟨e⟩
    have h := eq_of_highestWeightRep_iso one_ne_zero _ _ ((ObjectProperty.ι _).mapIso e)
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    exact_mod_cast mul_right_cancel₀ hr h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Property.  The modules `σ ^ k` are pairwise non-isomorphic. -/
theorem sigmaModule_iso_iff (r : ℕ) [NeZero r] (k l : ℤ) :
    Nonempty (sigmaModule r k ≅ sigmaModule r l) ↔ k = l := by
  rw [oneDimModule_iso_iff]
  split_ifs
  · rfl
  · constructor
    · intro h
      linarith
    · rintro rfl
      rfl

/-- Property.  The modules `S_i` are pairwise non-isomorphic: they have different dimensions. -/
theorem standardModule_iso_iff {r : ℕ} (i j : Fin r) :
    Nonempty (standardModule r i ≅ standardModule r j) ↔ i = j := by
  constructor
  · rintro ⟨e⟩
    have h := finrank_eq_of_fdRep_iso ((ObjectProperty.ι _).mapIso e)
    simp only [ObjectProperty.ι_obj] at h
    rw [finrank_standardModule, finrank_standardModule] at h
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨Iso.refl _⟩

end Classification

section Category

/-- Property.  For `α` not an integer, or an integer multiple of `r`, the module `V_α` is a
projective object of the category of weight modules. -/
theorem typicalModule_projective {r : ℕ} [NeZero r] {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) : Projective (typicalModule r α) :=
  WeightModuleB.projective_typicalModule hα

/-- Non-example.  For an integer `a` that is not a multiple of `r`, the module with the same
matrices is not projective. -/
theorem typicalModule_not_projective {r : ℕ} [NeZero r] (a : ℤ) (ha : ¬ (r : ℤ) ∣ a) :
    ¬ Projective (typicalModule r (a : ℂ)) :=
  not_isProjective_typicalModule ha

/-- Property.  The universal property of a highest weight module: for a vector `x` of weight
`α + r - 1` with `E x = 0` in a weight module `N` there is exactly one morphism `V_α ⟶ N`
sending the highest weight vector `v_0` to `x`. -/
theorem typicalModule_existsUnique_hom {r : ℕ} (hr : 0 < r) (α : ℂ) (N : WeightModuleB r)
    {x : N.obj.V} (hE : N.obj.ρ E x = 0) (hH : N.obj.ρ H x = (α + r - 1) • x) :
    ∃! f : typicalModule r α ⟶ N, f.hom.1 (Pi.single ⟨0, hr⟩ 1) = x :=
  existsUnique_hom_typicalModule hr α N hE hH

/-- Property.  The endomorphisms of `V_α` are the scalars. -/
theorem typicalModule_end_bijective {r : ℕ} (hr : 0 < r) (α : ℂ) :
    Function.Bijective fun a : ℂ => a • 𝟙 (typicalModule r α) :=
  typicalModule_smul_id_bijective hr α

/-- Value.  For `β` in `(ℂ ∖ ℤ) ∪ r ℤ` and `α + β` not an integer, `V_α ⊗ V_β` is the direct sum
of the `r` modules `V_(α + β + k)`, `k = r - 1, r - 3, …, -(r - 1)`: it is the point of a bilimit
bicone over them.  The sources state it for `α` in `(ℂ ∖ ℤ) ∪ r ℤ` as well. -/
theorem typicalModule_tensor_typicalModule {r : ℕ} [NeZero r] (α : ℂ) {β : ℂ}
    (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r) (hαβ : ∀ a : ℤ, α + β ≠ a) :
    ∃ b : Limits.Bicone fun j : Fin r => typicalModule r (α + β + r - 1 - 2 * (j : ℕ)),
      b.pt = typicalModule r α ⊗ typicalModule r β ∧ Nonempty b.IsBilimit :=
  WeightModuleB.exists_bicone_typicalModule_tensor α hβ hαβ

/-- Value.  The same with the inclusions and projections of the summands: morphisms
`ι j : V_(α + β + r - 1 - 2 j) ⟶ V_α ⊗ V_β` and `π j` back with `π j ∘ ι j = 1`, `π j ∘ ι i = 0`
for `i ≠ j` and `∑ ι j ∘ π j = 1`. -/
theorem typicalModule_tensor_typicalModule_split {r : ℕ} [NeZero r] (α : ℂ) {β : ℂ}
    (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r) (hαβ : ∀ a : ℤ, α + β ≠ a) :
    ∃ (ι : ∀ j : Fin r, typicalModule r (α + β + r - 1 - 2 * (j : ℕ)) ⟶
          typicalModule r α ⊗ typicalModule r β)
      (π : ∀ j : Fin r, typicalModule r α ⊗ typicalModule r β ⟶
          typicalModule r (α + β + r - 1 - 2 * (j : ℕ))),
      (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ j, π j ≫ ι j = 𝟙 (typicalModule r α ⊗ typicalModule r β) :=
  WeightModuleB.exists_typicalModule_tensor_decomposition α hβ hαβ

/-- Non-example.  For `r ≥ 2` the module `V_0 ⊗ V_0` is not the direct sum of the modules
`V_(0 + 0 + k)`, `k = r - 1, r - 3, …, -(r - 1)`: it is projective and `V_(r - 1)` is not.  The
condition that `α + β` is not an integer cannot be dropped. -/
theorem not_typicalModule_zero_tensor_zero {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    ¬ ∃ b : Limits.Bicone fun j : Fin r => typicalModule r (0 + 0 + r - 1 - 2 * (j : ℕ)),
      b.pt = typicalModule r 0 ⊗ typicalModule r 0 ∧ Nonempty b.IsBilimit := by
  rintro ⟨b, hpt, -⟩
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have := WeightModuleB.projective_typicalModule (r := r) h0
  have : (tensorRight ((typicalModule r 0)ᘁ : WeightModuleB r)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction
      ((typicalModule r 0)ᘁ : WeightModuleB r) (((typicalModule r 0)ᘁ : WeightModuleB r)ᘁ))
  have hP : Projective (typicalModule r 0 ⊗ typicalModule r 0) :=
    (tensorRightAdjunction (typicalModule r 0)
      ((typicalModule r 0)ᘁ : WeightModuleB r)).map_projective _ inferInstance
  rw [← hpt] at hP
  have hret : Projective
      (typicalModule r (0 + 0 + r - 1 - 2 * (((⟨0, NeZero.pos r⟩ : Fin r) : ℕ) : ℂ))) :=
    ⟨fun {E B} f e _ => ⟨b.ι ⟨0, NeZero.pos r⟩ ≫
      Projective.factorThru (b.π ⟨0, NeZero.pos r⟩ ≫ f) e, by
        rw [Category.assoc, Projective.factorThru_comp, Limits.bicone_ι_π_self_assoc]⟩⟩
  have hnd : ¬ (r : ℤ) ∣ ((r : ℤ) - 1) := by
    intro h
    have := Int.le_of_dvd (by omega) h
    omega
  apply not_isProjective_typicalModule (r := r) hnd
  convert hret using 2
  push_cast
  ring

/-- Property.  Multiplicity one: any two morphisms `V_α ⊗ V_γ^* ⟶ V_β` are proportional, for
`γ` not an integer or a multiple of `r`. -/
theorem typicalModule_tensor_rightDual_hom_proportional {r : ℕ} [NeZero r] (α β : ℂ) {γ : ℂ}
    (hγ : (∀ a : ℤ, γ ≠ a) ∨ ∃ a : ℤ, γ = a * r)
    (f g : typicalModule r α ⊗ ((typicalModule r γ)ᘁ : WeightModuleB r) ⟶ typicalModule r β) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • f = b • g := by
  have hr : 0 < r := NeZero.pos r
  set x0 : (Fin r → ℂ) ⊗[ℂ] Module.Dual ℂ (Fin r → ℂ) :=
    (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ]
      (LinearMap.proj ⟨0, hr⟩ : Module.Dual ℂ (Fin r → ℂ)) with hx0
  -- the image of `v_0 ⊗ v_0^*` has weight `α - γ`
  have hwt : ∀ h : typicalModule r α ⊗ ((typicalModule r γ)ᘁ : WeightModuleB r) ⟶
      typicalModule r β, (typicalModule r β).obj.ρ H (h.hom.1 x0) = (α - γ) • h.hom.1 x0 := by
    intro h
    have h1 := congrArg (fun φ => φ x0) (h.hom.2 H)
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, ← map_smul]
    congr 1
    have e1 : (typicalModule r α ⊗ ((typicalModule r γ)ᘁ : WeightModuleB r)).obj.ρ H x0 =
        Hopf.tensorRep (typicalModule r α).obj.ρ
          ((typicalModule r γ)ᘁ : WeightModuleB r).obj.ρ H x0 := rfl
    rw [e1, tensorRep_H, LinearMap.add_apply, hx0, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
      highestWeightRep_H_single (hwCoeff_cast_self r (α + r - 1)) (⟨0, hr⟩ : Fin r),
      WeightModuleB.rightDual_typicalModule_H_proj, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  -- a weight space of `V_β` is spanned by one basis vector
  have hline : ∀ (j : Fin r) (y : Fin r → ℂ),
      (typicalModule r β).obj.ρ H y = (β + r - 1 - 2 * ((j : ℕ) : ℂ)) • y →
        y = y j • (Pi.single j 1 : Fin r → ℂ) := by
    intro j y hy
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · have h1 := congrFun hy i
      rw [highestWeightRep_H_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (2 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) * y i = 0 := by linear_combination h1
      have h3 : ((j : ℕ) : ℂ) - ((i : ℕ) : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hij (Fin.ext (Nat.cast_injective h.symm))
      have h4 : y i = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero h3)
      simp [h4, hij]
  by_cases hf : f.hom.1 x0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rw [one_smul, zero_smul]
    exact WeightModuleB.typicalModule_tensor_rightDual_hom_ext α hγ (by rw [hf]; rfl)
  · obtain ⟨j, hj⟩ : ∃ j, f.hom.1 x0 j ≠ 0 := by
      by_contra hne
      exact hf (funext fun j => not_not.1 fun hj => hne ⟨j, hj⟩)
    have hμ : α - γ = β + r - 1 - 2 * ((j : ℕ) : ℂ) := by
      have h1 := congrFun (hwt f) j
      rw [highestWeightRep_H_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact (mul_right_cancel₀ hj h1).symm
    have hfj := hline j _ (hμ ▸ hwt f)
    have hgj := hline j _ (hμ ▸ hwt g)
    refine ⟨g.hom.1 x0 j, f.hom.1 x0 j, Or.inr hj, ?_⟩
    refine WeightModuleB.typicalModule_tensor_rightDual_hom_ext α hγ ?_
    calc g.hom.1 x0 j • f.hom.1 x0
        = g.hom.1 x0 j • f.hom.1 x0 j • (Pi.single j 1 : Fin r → ℂ) := by rw [← hfj]
      _ = f.hom.1 x0 j • g.hom.1 x0 j • (Pi.single j 1 : Fin r → ℂ) := smul_comm _ _ _
      _ = f.hom.1 x0 j • g.hom.1 x0 := by rw [← hgj]

/-- Property.  Each space of morphisms `V_α ⟶ V_β ⊗ V_γ` has dimension at most one, for `γ`
not an integer or a multiple of `r`: any two of its morphisms are proportional. -/
theorem typicalModule_hom_tensor_proportional {r : ℕ} [NeZero r] (α β : ℂ) {γ : ℂ}
    (hγ : (∀ a : ℤ, γ ≠ a) ∨ ∃ a : ℤ, γ = a * r)
    (f g : typicalModule r α ⟶ typicalModule r β ⊗ typicalModule r γ) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • f = b • g := by
  have hw : ∀ (W : WeightModuleB r) {X Y : WeightModuleB r} (a : ℂ) (h : X ⟶ Y),
      W ◁ (a • h) = a • (W ◁ h) := by
    intro W X Y a h
    ext1
    refine Hopf.FDRep.hom_ext ?_
    change TensorProduct.map LinearMap.id (a • h.hom.1) =
      a • TensorProduct.map LinearMap.id h.hom.1
    exact TensorProduct.map_smul_right _ _ _
  -- bend the strand `V_γ` down
  let Φ : (typicalModule r α ⟶ typicalModule r β ⊗ typicalModule r γ) →
      (typicalModule r α ⊗ ((typicalModule r γ)ᘁ : WeightModuleB r) ⟶ typicalModule r β) :=
    fun h => (β_ _ _).hom ≫ ((typicalModule r γ)ᘁ : WeightModuleB r) ◁ (h ≫ (β_ _ _).hom) ≫
      (α_ _ _ _).inv ≫ ε_ (typicalModule r γ) ((typicalModule r γ)ᘁ : WeightModuleB r) ▷ _ ≫
        (λ_ _).hom
  have hΦ : ∀ (a : ℂ) h, Φ (a • h) = a • Φ h := by
    intro a h
    simp only [Φ, Linear.smul_comp, Linear.comp_smul, hw]
  have hinj : Function.Injective Φ := by
    intro h h' e
    have e1 : (tensorLeftHomEquiv _ (typicalModule r γ) _ _).symm (h ≫ (β_ _ _).hom) =
        (tensorLeftHomEquiv _ (typicalModule r γ) _ _).symm (h' ≫ (β_ _ _).hom) :=
      (cancel_epi _).1 e
    exact (cancel_mono _).1 ((tensorLeftHomEquiv _ (typicalModule r γ) _ _).symm.injective e1)
  obtain ⟨a, b, hab, h⟩ := typicalModule_tensor_rightDual_hom_proportional α β hγ (Φ f) (Φ g)
  exact ⟨a, b, hab, hinj (by rw [hΦ, hΦ, h])⟩

/-- Value.  The open Hopf link of `V_β` around `V_α`: closing the strand `V_β` of the double
braiding of `V_α ⊗ V_β`, with the twist of the weight modules, leaves the scalar
`∑_{j < r} q ^ (α (β + r - 1 - 2 j))` on `V_α`. -/
theorem typicalModule_openHopfLink (r : ℕ) [NeZero r] (α β : ℂ) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) (typicalModule r β)
        ((β_ (typicalModule r α) (typicalModule r β)).hom ≫
          (β_ (typicalModule r β) (typicalModule r α)).hom) =
      (∑ j : Fin r, qPow r (α * (β + r - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r α) :=
  WeightModuleB.rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist α β

/-- Value.  The modified dimension: the projective weight modules carry a right trace, for the
twist of the category, whose value on the identity of `V_α` is `d(α)`, for each `α` not an
integer or a multiple of `r`. -/
theorem exists_isRightTrace_typicalModule_id (r : ℕ) [NeZero r] :
    ∃ t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ,
      ModifiedTrace.IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t ∧
        ∀ (α : ℂ) (hP : isProjective (WeightModuleB r) (typicalModule r α)),
          ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
            t ⟨typicalModule r α, hP⟩ (𝟙 (typicalModule r α)) = modifiedDim r α :=
  exists_isRightTrace_modifiedDim r

/-- Value.  The modified dimensions are forced by the modules: every right trace `t` on the
projective weight modules satisfies `{r α} t(𝟙 V_α) = r {α} t(𝟙 V_0)`, so that for `α` not an
integer `t(𝟙 V_α) / t(𝟙 V_0)` is `r {α} / {r α}`. -/
theorem isRightTrace_typicalModule_id {r : ℕ} [NeZero r]
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : ModifiedTrace.IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t)
    (α : ℂ) (hα : isProjective (WeightModuleB r) (typicalModule r α))
    (h0 : isProjective (WeightModuleB r) (typicalModule r 0)) :
    qBrace r (r * α) * t ⟨typicalModule r α, hα⟩ (𝟙 (typicalModule r α)) =
      r * qBrace r α * t ⟨typicalModule r 0, h0⟩ (𝟙 (typicalModule r 0)) := by
  have h1 := ht.mul_apply_id_eq ⟨typicalModule r α, hα⟩ ⟨typicalModule r 0, h0⟩
    (WeightModuleB.rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist α 0)
    (WeightModuleB.rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist 0 α)
  have h2 := WeightModuleB.sum_qPow_mul_qBrace (r := r) α
  have h3 : qPow r 0 = 1 := by simp [qPow]
  rw [WeightModuleB.sum_qPow_mul_add_eq, WeightModuleB.sum_qPow_mul_add_eq] at h1
  simp only [zero_mul, mul_zero, h3, one_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h1
  rw [← h2]
  linear_combination qBrace r α * h1

end Category

end QuantumGroup.UnrolledSl2.SimpleSanity
