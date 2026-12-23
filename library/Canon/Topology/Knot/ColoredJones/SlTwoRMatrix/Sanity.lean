import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.GeneratorBraidRelation
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Lift
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped TensorProduct

open Module QuantumSlTwo

namespace QuantumSlTwo.Sanity

open ComplementaryLemmas.SlTwoBraiding

local notation "𝕏" => (RatFunc.X : RatFunc ℚ)

/-- `{j} ≠ 0` in `ℚ(v^{1/2})` for `j > 0` (`v` is not a root of unity). -/
theorem qBracket_ne_zero (j : ℕ) (hj : 0 < j) : qBracket (j : ℤ) ≠ 0 := by
  intro h
  have hX : 𝕏 ^ (2 * j) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : 𝕏 ^ (2 * (j : ℤ)) = 𝕏 ^ (2 * j) := by
    rw [show (2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [qBracket, zpow_neg, e1, sub_eq_zero] at h
  have h1 : 𝕏 ^ (2 * j) * 𝕏 ^ (2 * j) = 1 := by
    calc 𝕏 ^ (2 * j) * 𝕏 ^ (2 * j) = 𝕏 ^ (2 * j) * (𝕏 ^ (2 * j))⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hX
  have h2 : (Polynomial.X : Polynomial ℚ) ^ (4 * j) = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    rw [map_pow, RatFunc.algebraMap_X, map_one, show 4 * j = 2 * j + 2 * j by ring, pow_add, h1]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  omega

/-- `[n choose 0] = 1`: the empty products `{n}_0 = {0}_0 = 1`. -/
@[simp] theorem qBinom_zero_right (n : ℤ) : qBinom n 0 = 1 := by simp [qBinom, qFalling]

/-- `[n choose -1] = 0`, since `{n}_k = 0` for `k < 0`. -/
@[simp] theorem qBinom_neg_one (n : ℤ) : qBinom n (-1) = 0 := by simp [qBinom, qFalling]

/-- `[1 choose 1] = {1} / {1} = 1`, using `{1} ≠ 0`. -/
@[simp] theorem qBinom_one_one : qBinom 1 1 = 1 := by
  have h := qBracket_ne_zero 1 one_pos
  simp only [Nat.cast_one] at h
  simp [qBinom, qFalling, div_self h]

/-- `V(n)` has dimension `n` (not `n + 1`, the highest-weight indexing). -/
theorem finrank_weightRep (K : Type*) [Field K] (n : ℕ) : finrank K (WeightRep K n) = n :=
  Module.finrank_fin_fun K

/-- `V(0)` is the zero space. -/
theorem weightRep_zero_subsingleton (K : Type*) [Field K] : Subsingleton (WeightRep K 0) :=
  inferInstance

/-- `{n - i - 1}{i + 1} - {i}{n - i} = {1}{n - 1 - 2i}`, the identity of quantum integers behind
`E F - F E = (K - K⁻¹) / (v - v⁻¹)` on `V(n)`. -/
theorem qBracket_mul_qBracket_sub (n i : ℤ) :
    qBracket (n - i - 1) * qBracket (i + 1) - qBracket i * qBracket (n - i) =
      qBracket 1 * qBracket (n - 1 - 2 * i) := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  simp only [qBracket]
  rw [show 2 * (n - i - 1) = 2 * n - 2 * i - 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring,
    show 2 * (n - i) = 2 * n - 2 * i by ring,
    show 2 * (n - 1 - 2 * i) = 2 * n - 2 - 2 * i - 2 * i by ring, show (2 * (1 : ℤ)) = 2 by ring]
  simp only [zpow_neg, zpow_sub₀ hX, zpow_add₀ hX]
  have h2 : 𝕏 ^ (2 : ℤ) ≠ 0 := zpow_ne_zero _ hX
  field_simp
  ring

/-- `V(n)` is the simple `n`-dimensional `U_q(sl₂)`-module with standard basis `e_i`
(`v = 𝕏 ^ 2`, `[j] = {j} / {1}`): there are operators with `K e_i = v^(n-1-2i) e_i`,
`E e_i = [n-i] e_{i-1}`, `E e_0 = 0`, `F e_i = [i+1] e_{i+1}`, `F e_{n-1} = 0`,
satisfying `K K⁻¹ = K⁻¹ K = 1`, `K E = v² E K`, `K F = v⁻² F K` and
`(v - v⁻¹)(E F - F E) = K - K⁻¹`, and a subspace stable under `E` and `F` is `0` or `V(n)`. -/
theorem exists_quantumGroup_action (n : ℕ) :
    ∃ E F k k' : Module.End (RatFunc ℚ) (WeightRep (RatFunc ℚ) n),
      (∀ i : Fin n,
        k (weightBasis _ n i) = 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * i)) • weightBasis _ n i) ∧
      (∀ i j : Fin n, (j : ℕ) + 1 = i →
        E (weightBasis _ n i) = (qBracket ((n : ℤ) - i) / qBracket 1) • weightBasis _ n j) ∧
      (∀ i : Fin n, (i : ℕ) = 0 → E (weightBasis _ n i) = 0) ∧
      (∀ i j : Fin n, (i : ℕ) + 1 = j →
        F (weightBasis _ n i) = (qBracket ((i : ℤ) + 1) / qBracket 1) • weightBasis _ n j) ∧
      (∀ i : Fin n, (i : ℕ) + 1 = n → F (weightBasis _ n i) = 0) ∧
      k * k' = 1 ∧ k' * k = 1 ∧
      k * E = 𝕏 ^ 4 • (E * k) ∧ k * F = (𝕏 ^ 4)⁻¹ • (F * k) ∧
      qBracket 1 • (E * F - F * E) = k - k' ∧
      ∀ W : Submodule (RatFunc ℚ) (WeightRep (RatFunc ℚ) n),
        (∀ w ∈ W, E w ∈ W ∧ F w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have h1 : qBracket 1 ≠ 0 := by simpa using qBracket_ne_zero 1 one_pos
  -- the operators, by their coordinates
  let E : Module.End (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) := LinearMap.pi fun i : Fin n =>
    if h : (i : ℕ) + 1 < n then
      (qBracket ((n : ℤ) - ((i : ℕ) + 1 : ℕ)) / qBracket 1) •
        LinearMap.proj (⟨(i : ℕ) + 1, h⟩ : Fin n)
    else 0
  let F : Module.End (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) := LinearMap.pi fun i : Fin n =>
    (qBracket (i : ℕ) / qBracket 1) •
      LinearMap.proj (⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin n)
  let k : Module.End (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) := LinearMap.pi fun i : Fin n =>
    𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * (i : ℕ))) • LinearMap.proj i
  let k' : Module.End (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) := LinearMap.pi fun i : Fin n =>
    𝕏 ^ (-(2 * ((n : ℤ) - 1 - 2 * (i : ℕ)))) • LinearMap.proj i
  have hE : ∀ (w : WeightRep (RatFunc ℚ) n) (i : Fin n), E w i =
      if h : (i : ℕ) + 1 < n then
        qBracket ((n : ℤ) - ((i : ℕ) + 1 : ℕ)) / qBracket 1 * w ⟨(i : ℕ) + 1, h⟩
      else 0 := by
    intro w i
    simp only [E, LinearMap.pi_apply]
    split_ifs <;> simp
  have hF : ∀ (w : WeightRep (RatFunc ℚ) n) (i : Fin n), F w i =
      qBracket (i : ℕ) / qBracket 1 * w ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := by
    intro w i
    simp [F]
  have hk : ∀ (w : WeightRep (RatFunc ℚ) n) (i : Fin n),
      k w i = 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * (i : ℕ))) * w i := by
    intro w i
    simp [k]
  have hk' : ∀ (w : WeightRep (RatFunc ℚ) n) (i : Fin n),
      k' w i = 𝕏 ^ (-(2 * ((n : ℤ) - 1 - 2 * (i : ℕ)))) * w i := by
    intro w i
    simp [k']
  have hb : ∀ i l : Fin n, weightBasis (RatFunc ℚ) n i l = if l = i then 1 else 0 := by
    intro i l
    simp [weightBasis, Pi.single_apply]
  have h0 : qBracket 0 = 0 := by simp [qBracket]
  have hFb : ∀ i j : Fin n, (i : ℕ) + 1 = j →
      F (weightBasis _ n i) = (qBracket ((i : ℤ) + 1) / qBracket 1) • weightBasis _ n j := by
    intro i j hij
    funext l
    rw [hF, Pi.smul_apply, hb, hb, smul_eq_mul]
    by_cases hl : l = j
    · subst hl
      rw [if_pos (Fin.ext (by simp only; omega)), if_pos rfl, ← hij]
      push_cast
      rfl
    · rw [if_neg hl, mul_zero]
      by_cases hl0 : (l : ℕ) = 0
      · have hq : qBracket ((l : ℕ) : ℤ) = 0 := by rw [hl0, Nat.cast_zero, h0]
        rw [hq, zero_div, zero_mul]
      · rw [if_neg, mul_zero]
        intro hc
        exact hl (Fin.ext (by have := congrArg Fin.val hc; simp only at this; omega))
  refine ⟨E, F, k, k', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    funext j
    rw [hk, hb]
    by_cases hij : j = i
    · subst hij; simp [hb]
    · simp [hb, hij]
  · intro i j hji
    funext l
    rw [hE, Pi.smul_apply, hb, smul_eq_mul]
    by_cases hl : l = j
    · subst hl
      have hlt : (l : ℕ) + 1 < n := by have := i.isLt; omega
      rw [dif_pos hlt, hb, if_pos (Fin.ext hji), if_pos rfl, hji]
    · rw [if_neg hl, mul_zero]
      split_ifs with h
      · rw [hb, if_neg, mul_zero]
        intro hc
        exact hl (Fin.ext (by have := congrArg Fin.val hc; simp only at this; omega))
      · rfl
  · intro i hi
    funext l
    rw [hE]
    split_ifs with h
    · rw [hb, if_neg, mul_zero, Pi.zero_apply]
      intro hc
      have := congrArg Fin.val hc
      simp only at this
      omega
    · rfl
  · exact hFb
  · intro i hi
    funext l
    rw [hF, hb, Pi.zero_apply]
    by_cases hl0 : (l : ℕ) = 0
    · have hq : qBracket ((l : ℕ) : ℤ) = 0 := by rw [hl0, Nat.cast_zero, h0]
      rw [hq, zero_div, zero_mul]
    · rw [if_neg, mul_zero]
      intro hc
      have := congrArg Fin.val hc
      have := l.isLt
      simp only at *
      omega
  · refine LinearMap.ext fun w => funext fun i => ?_
    rw [Module.End.mul_apply, hk, hk', ← mul_assoc, ← zpow_add₀ hX]
    simp
  · refine LinearMap.ext fun w => funext fun i => ?_
    rw [Module.End.mul_apply, hk', hk, ← mul_assoc, ← zpow_add₀ hX]
    simp
  · refine LinearMap.ext fun w => funext fun i => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, hk, hE,
      hE, smul_eq_mul]
    split_ifs with h
    · rw [hk]
      have e : 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * (i : ℕ))) =
          𝕏 ^ 4 * 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * ((i : ℕ) + 1 : ℕ))) := by
        rw [← zpow_natCast 𝕏 4, ← zpow_add₀ hX]
        congr 1
        push_cast
        ring
      rw [e]
      ring
    · simp
  · refine LinearMap.ext fun w => funext fun i => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, hk, hF,
      hF, hk, smul_eq_mul]
    by_cases hi0 : (i : ℕ) = 0
    · have hq : qBracket ((i : ℕ) : ℤ) = 0 := by rw [hi0, Nat.cast_zero, h0]
      rw [hq]
      simp
    · have e : 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * ((i : ℕ) - 1 : ℕ))) =
          𝕏 ^ 4 * 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * (i : ℕ))) := by
        rw [← zpow_natCast 𝕏 4, ← zpow_add₀ hX]
        congr 1
        push_cast [Nat.cast_sub (show 1 ≤ (i : ℕ) by omega)]
        ring
      dsimp only
      rw [e]
      have h4 : 𝕏 ^ 4 ≠ 0 := pow_ne_zero _ hX
      field_simp
  · refine LinearMap.ext fun w => funext fun i => ?_
    have hi := i.isLt
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hk, hk', hE, hF,
      smul_eq_mul]
    have hkk : 𝕏 ^ (2 * ((n : ℤ) - 1 - 2 * (i : ℕ))) * w i -
        𝕏 ^ (-(2 * ((n : ℤ) - 1 - 2 * (i : ℕ)))) * w i =
          qBracket ((n : ℤ) - 1 - 2 * (i : ℕ)) * w i := by
      simp only [qBracket]
      ring
    have t1 : (if h : (i : ℕ) + 1 < n then
        qBracket ((n : ℤ) - ((i : ℕ) + 1 : ℕ)) / qBracket 1 * F w ⟨(i : ℕ) + 1, h⟩
      else 0) =
          qBracket ((n : ℤ) - (i : ℕ) - 1) / qBracket 1 *
            (qBracket ((i : ℕ) + 1) / qBracket 1 * w i) := by
      split_ifs with h
      · rw [hF]
        dsimp only
        rw [show (n : ℤ) - ((i : ℕ) + 1 : ℕ) = (n : ℤ) - (i : ℕ) - 1 by push_cast; ring,
          show (((i : ℕ) + 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 by push_cast; ring]
        rfl
      · have hz : (n : ℤ) - (i : ℕ) - 1 = 0 := by omega
        rw [hz, h0]
        simp
    have t2 : qBracket (i : ℕ) / qBracket 1 * E w ⟨(i : ℕ) - 1, by omega⟩ =
        qBracket (i : ℕ) / qBracket 1 *
          (qBracket ((n : ℤ) - (i : ℕ)) / qBracket 1 * w i) := by
      by_cases hi0 : (i : ℕ) = 0
      · have hq : qBracket ((i : ℕ) : ℤ) = 0 := by rw [hi0, Nat.cast_zero, h0]
        rw [hq]
        simp
      · rw [hE, dif_pos (show (i : ℕ) - 1 + 1 < n by omega)]
        have e1 : (n : ℤ) - (((i : ℕ) - 1 + 1 : ℕ) : ℤ) = (n : ℤ) - (i : ℕ) := by
          rw [Nat.sub_add_cancel (by omega)]
        have e2 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
        dsimp only
        rw [e1, e2]
    rw [hkk, t1, t2]
    have key := qBracket_mul_qBracket_sub n (i : ℕ)
    field_simp
    linear_combination w i * key
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).1 hbot
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (Subsingleton.elim w 0) hw0
      · exact h
    -- lowering the top index with `E` reaches a nonzero multiple of `e_0`
    have step : ∀ (d : ℕ) (w : WeightRep (RatFunc ℚ) n), w ∈ W → w ≠ 0 →
        (∀ j : Fin n, d < (j : ℕ) → w j = 0) →
          weightBasis (RatFunc ℚ) n ⟨0, hn⟩ ∈ W := by
      intro d
      induction d with
      | zero =>
        intro w hwW hw0 hsupp
        have hw : w = w ⟨0, hn⟩ • weightBasis (RatFunc ℚ) n ⟨0, hn⟩ := by
          funext j
          rw [Pi.smul_apply, hb, smul_eq_mul]
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            simp
          · rw [if_neg hj, mul_zero]
            exact hsupp j (Nat.pos_of_ne_zero fun h => hj (Fin.ext h))
        have hc : w ⟨0, hn⟩ ≠ 0 := by
          intro hc
          apply hw0
          rw [hw, hc, zero_smul]
        have hmem := W.smul_mem (w ⟨0, hn⟩)⁻¹ hwW
        rw [hw, Pi.smul_apply, hb, if_pos rfl, smul_eq_mul, mul_one, smul_smul,
          inv_mul_cancel₀ hc, one_smul] at hmem
        exact hmem
      | succ d ih =>
        intro w hwW hw0 hsupp
        by_cases hd : ∃ h : d + 1 < n, w ⟨d + 1, h⟩ ≠ 0
        · obtain ⟨h, hne⟩ := hd
          refine ih (E w) (hW w hwW).1 ?_ ?_
          · intro hz
            have hzd := congrFun hz ⟨d, by omega⟩
            rw [hE, dif_pos h, Pi.zero_apply] at hzd
            rcases mul_eq_zero.1 hzd with hc | hc
            · rcases div_eq_zero_iff.1 hc with hc | hc
              · refine qBracket_ne_zero (n - (d + 1)) (by omega) ?_
                rw [← hc]
                congr 1
                push_cast [Nat.cast_sub (show d + 1 ≤ n by omega)]
                ring
              · exact h1 hc
            · exact hne hc
          · intro j hj
            rw [hE]
            split_ifs with h'
            · rw [hsupp ⟨(j : ℕ) + 1, h'⟩ (by simp only; omega), mul_zero]
            · rfl
        · refine ih w hwW hw0 fun j hj => ?_
          by_cases hj' : (j : ℕ) = d + 1
          · by_contra hne
            refine hd ⟨by rw [← hj']; exact j.isLt, ?_⟩
            convert hne using 2
            exact Fin.ext hj'.symm
          · exact hsupp j (by omega)
    have he0 : weightBasis (RatFunc ℚ) n ⟨0, hn⟩ ∈ W :=
      step n w hwW hw0 fun j hj => absurd j.isLt (by omega)
    -- raising with `F` reaches every `e_d`
    have hall : ∀ (d : ℕ) (h : d < n), weightBasis (RatFunc ℚ) n ⟨d, h⟩ ∈ W := by
      intro d
      induction d with
      | zero => intro _; exact he0
      | succ d ih =>
        intro h
        have hd : d < n := by omega
        have hmem := (hW _ (ih hd)).2
        rw [hFb ⟨d, hd⟩ ⟨d + 1, h⟩ rfl] at hmem
        have hc : qBracket (((⟨d, hd⟩ : Fin n) : ℤ) + 1) / qBracket 1 ≠ 0 := by
          refine div_ne_zero ?_ h1
          have := qBracket_ne_zero (d + 1) (by omega)
          simpa using this
        have hmem' :=
          W.smul_mem (qBracket (((⟨d, hd⟩ : Fin n) : ℤ) + 1) / qBracket 1)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem'
    rw [eq_top_iff]
    intro w _
    have hsum : w = ∑ i : Fin n, w i • weightBasis (RatFunc ℚ) n i := by
      funext j
      simp [hb, Finset.sum_apply]
    rw [hsum]
    exact W.sum_mem fun i _ => W.smul_mem _ (hall i i.isLt)

/-- `A(e_{a 0} ⊗ ⋯) = ∑_b A^{b}_{a} e_{b 0} ⊗ ⋯`, with `e_i` the coordinate vector
`Pi.single i 1`. -/
theorem tprod_eq_sum_matrixCoord (K : Type*) [Field K] {m : ℕ} (c c' : Fin m → ℕ)
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a : ∀ j, Fin (c j)) :
    A (⨂ₜ[K] j, (Pi.single (a j) 1 : Fin (c j) → K)) =
      ∑ b : ∀ j, Fin (c' j), matrixCoord K A (fun j => a j) (fun j => b j) •
        ⨂ₜ[K] j, (Pi.single (b j) 1 : Fin (c' j) → K) := by
  have key : ∀ {d : Fin m → ℕ} (x : ∀ j, Fin (d j)),
      tensorBasis K d x = ⨂ₜ[K] j, (Pi.single (x j) 1 : Fin (d j) → K) := by
    intro d x
    simp [tensorBasis, weightBasis]
  rw [← key a]
  conv_lhs => rw [← (tensorBasis K c').sum_repr (A (tensorBasis K c a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← key b, matrixCoord, dif_pos ⟨fun j => (a j).isLt, fun j => (b j).isLt⟩,
    LinearMap.toMatrix_apply]

/-- A coordinate outside the range of the basis is `0`. -/
theorem matrixCoord_of_not_lt (K : Type*) [Field K] {m : ℕ} (c c' : Fin m → ℕ)
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a b : Fin m → ℕ) (j : Fin m) (hj : c j ≤ a j) :
    matrixCoord K A a b = 0 := by
  rw [matrixCoord, dif_neg]
  rintro ⟨h, -⟩
  exact absurd (h j) (not_lt.mpr hj)

/-- `f₊(n₁, n₂; a, b, 0) = v^{-(n₁-1-2a)(n₂-1-2b)/2}`: the Cartan part `q^{H ⊗ H / 4}`. -/
theorem fPlus_zero (n₁ n₂ a b : ℤ) :
    fPlus n₁ n₂ a b 0 = 𝕏 ^ (-((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b))) := by
  simp [fPlus, qFalling]

/-- `f₊(2, 2; 1, 0, 1) = -v^{1/2}(v - v⁻¹)`. -/
theorem fPlus_two_two_one_zero_one : fPlus 2 2 1 0 1 = -(𝕏 * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2)) := by
  simp [fPlus, qFalling, qBracket]

/-- `f₋(2, 2; 0, 1, 1) = v^{-1/2}(v - v⁻¹)`. -/
theorem fMinus_two_two_zero_one_one : fMinus 2 2 0 1 1 = 𝕏⁻¹ * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2) := by
  simp [fMinus, qFalling, qBracket]

/-- `f₋(n₁, n₂; a, b, 0) = v^{(n₁-1-2a)(n₂-1-2b)/2}`, the inverse of `f₊(n₁, n₂; a, b, 0)`. -/
theorem fMinus_zero (n₁ n₂ a b : ℤ) :
    fMinus n₁ n₂ a b 0 = 𝕏 ^ ((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) := by
  simp [fMinus, qFalling]

/-- `f₊(n₁, n₂; a, b, k) = 0` for `k < 0`. -/
theorem fPlus_of_neg (n₁ n₂ a b k : ℤ) (hk : k < 0) : fPlus n₁ n₂ a b k = 0 := by
  simp [fPlus, qFalling, not_le.2 hk]

/-- `f₋(n₁, n₂; a, b, k) = 0` for `k < 0`. -/
theorem fMinus_of_neg (n₁ n₂ a b k : ℤ) (hk : k < 0) : fMinus n₁ n₂ a b k = 0 := by
  simp [fMinus, qFalling, not_le.2 hk]

/-- `f₊(3, 2; 1, 0, 1) = -{2} = -(v² - v⁻²)`: here `n₁ ≠ n₂`, the exponent
`(n₁ - 1 - 2a)(n₂ - 1 - 2b)` is `0 · 1 = 0`, and the falling product is `{n₁ - 1 + k - a}_k = {2}`,
taken from the first colour (`{n₂ - 1 + k - a}_k` would be `{1}`). -/
theorem fPlus_three_two_one_zero_one : fPlus 3 2 1 0 1 = -(𝕏 ^ 4 - 𝕏⁻¹ ^ 4) := by
  simp [fPlus, qFalling, qBracket]

/-- The quantum binomial coefficient `[2 choose 1] = {2}/{1} = v + v⁻¹`. -/
theorem qBinom_two_one : qBinom 2 1 = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by
  have h := qBracket_ne_zero 1 one_pos
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  rw [qBinom, div_eq_iff (by simpa [qFalling] using h)]
  simp [qFalling, qBracket]
  field_simp
  ring

/-- The quantum binomial coefficient `[3 choose 2] = {3}{2}/({2}{1}) = v² + 1 + v⁻²`. -/
theorem qBinom_three_two : qBinom 3 2 = 𝕏 ^ 4 + 1 + 𝕏⁻¹ ^ 4 := by
  have h1 := qBracket_ne_zero 1 one_pos
  have h2 := qBracket_ne_zero 2 two_pos
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have hq : qFalling 2 2 ≠ 0 := by
    simpa [qFalling, Finset.prod_range_succ] using mul_ne_zero h2 h1
  rw [qBinom, div_eq_iff hq]
  simp [qFalling, qBracket, Finset.prod_range_succ]
  field_simp
  ring

/-- `f₊(2, 2; 0, 1, 1) = -v^{1/2} [2 choose 1] {2} = -v^{1/2}(v + v⁻¹)(v² - v⁻²)`: here `b = 1`, so
the quantum binomial coefficient `[b + k choose k]` is not `1`. -/
theorem fPlus_two_two_zero_one_one :
    fPlus 2 2 0 1 1 = -(𝕏 * (𝕏 ^ 2 + 𝕏⁻¹ ^ 2) * (𝕏 ^ 4 - 𝕏⁻¹ ^ 4)) := by
  have h : qBinom (1 + 1) 1 = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by norm_num [qBinom_two_one]
  rw [fPlus, h]
  simp [qFalling, qBracket]

/-- `f₊(3, 3; 0, 1, 2) = v⁻¹ [3 choose 2] {4}{3} = v⁻¹(v² + 1 + v⁻²)(v⁴ - v⁻⁴)(v³ - v⁻³)`: here
`k = 2`, so the sign is `+1`, the exponent has the term `k(k - 1) = 2`, and both the binomial
coefficient and the falling product have two factors. -/
theorem fPlus_three_three_zero_one_two :
    fPlus 3 3 0 1 2 =
      𝕏⁻¹ ^ 2 * (𝕏 ^ 4 + 1 + 𝕏⁻¹ ^ 4) * ((𝕏 ^ 8 - 𝕏⁻¹ ^ 8) * (𝕏 ^ 6 - 𝕏⁻¹ ^ 6)) := by
  have h : qBinom (1 + 2) 2 = 𝕏 ^ 4 + 1 + 𝕏⁻¹ ^ 4 := by norm_num [qBinom_three_two]
  rw [fPlus, h]
  simp [qFalling, qBracket, Finset.prod_range_succ]

/-- `f₋(3, 2; 1, 1, 1) = v⁻¹ [2 choose 1] {1} = v⁻¹(v + v⁻¹)(v - v⁻¹)`: here `n₁ ≠ n₂` and `a = 1`,
so the exponent is `((3 - 1 - 2 - 2)(2 - 1 - 2 + 2) + 0)/2 = -1`, the binomial coefficient
`[a + k choose k]` is not `1`, and the falling product is `{n₂ - 1 + k - b}_k = {1}`, taken from
the second colour (`{n₁ - 1 + k - b}_k` would be `{2}`). -/
theorem fMinus_three_two_one_one_one :
    fMinus 3 2 1 1 1 = 𝕏⁻¹ ^ 2 * (𝕏 ^ 2 + 𝕏⁻¹ ^ 2) * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2) := by
  have h : qBinom (1 + 1) 1 = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by norm_num [qBinom_two_one]
  rw [fMinus, h]
  simp [qFalling, qBracket]

/-- `f₋(3, 3; 1, 0, 2) = v^{-11} [3 choose 2] {4}{3}`: here `k = 2`, so the exponent is
`((3 - 1 - 2 - 4)(3 - 1 + 4) + 2)/2 = -11`. -/
theorem fMinus_three_three_one_zero_two :
    fMinus 3 3 1 0 2 =
      𝕏⁻¹ ^ 22 * (𝕏 ^ 4 + 1 + 𝕏⁻¹ ^ 4) * ((𝕏 ^ 8 - 𝕏⁻¹ ^ 8) * (𝕏 ^ 6 - 𝕏⁻¹ ^ 6)) := by
  have h : qBinom (1 + 2) 2 = 𝕏 ^ 4 + 1 + 𝕏⁻¹ ^ 4 := by norm_num [qBinom_three_two]
  rw [fMinus, h]
  simp [qFalling, qBracket, Finset.prod_range_succ]

/-- `B₋(2, 2) B₊(2, 2) = id` on `V(2) ⊗ V(2)`. -/
theorem braiding_false_comp_braiding_true_two_two :
    braiding false 2 2 ∘ₗ braiding true 2 2 = LinearMap.id := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  apply (LinearMap.toMatrix ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2))
    ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2))).injective
  rw [LinearMap.toMatrix_comp _ ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2)),
    braiding, braiding, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, LinearMap.toMatrix_id]
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, braidingCoeff, fPlus,
      fMinus, qFalling, qBracket]
  all_goals field_simp
  all_goals ring

/-- At unequal colors: `B₋(1, 2) B₊(2, 1) = id` on `V(2) ⊗ V(1)`. -/
theorem braiding_false_comp_braiding_true_two_one :
    braiding false 1 2 ∘ₗ braiding true 2 1 = LinearMap.id := by
  apply (LinearMap.toMatrix ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 1))
    ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 1))).injective
  rw [LinearMap.toMatrix_comp _ ((weightBasis (RatFunc ℚ) 1).tensorProduct (weightBasis _ 2)),
    braiding, braiding, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, LinearMap.toMatrix_id]
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, braidingCoeff, fPlus,
      fMinus, qFalling, qBracket]

/-- The Jones skein relation `v^{1/2} B₋(2, 2) - v^{-1/2} B₊(2, 2) = (v - v⁻¹) id`. -/
theorem braiding_skein_two_two :
    𝕏 • braiding false 2 2 - 𝕏⁻¹ • braiding true 2 2 = (𝕏 ^ 2 - 𝕏⁻¹ ^ 2) • LinearMap.id := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  rw [braiding, braiding,
    ← Matrix.toLin_one ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2)),
    ← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_smul,
    ← map_sub (Matrix.toLin ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2))
      ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis _ 2)))]
  congr 1
  ext ⟨c, d⟩ ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [braidingCoeff, fPlus, fMinus, qFalling, qBracket]
  all_goals field_simp
  all_goals ring

/-- `τ(σ₁)` on `V(2) ⊗ V(2)` sends `e_1 ⊗ e_0` to `v^{1/2} e_0 ⊗ e_1 - v^{1/2}(v - v⁻¹) e_1 ⊗ e_0`:
the entry at `(a, b) = ((1, 0), (1, 0))`. -/
theorem matrixCoord_braidWordRep_diag :
    matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), true)]) ![1, 0] ![1, 0] =
      -(𝕏 * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2)) := by
  show matrixCoord (RatFunc ℚ) (c' := ![2, 2] ∘ strandSwap 0) (braidGenerator ![2, 2] 0 true)
    ![1, 0] ![1, 0] = _
  rw [← fPlus_two_two_one_zero_one, matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide),
    braidGenerator, LinearMap.toMatrix_toLin]
  simp [braidingCoeff, Fin.forall_fin_two]

/-- The entry at `(a, b) = ((1, 0), (0, 1))` of `τ(σ₁)` on `V(2) ⊗ V(2)` is `v^{1/2}`. -/
theorem matrixCoord_braidWordRep_offDiag :
    matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), true)]) ![1, 0] ![0, 1] = 𝕏 := by
  show matrixCoord (RatFunc ℚ) (c' := ![2, 2] ∘ strandSwap 0) (braidGenerator ![2, 2] 0 true)
    ![1, 0] ![0, 1] = _
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [braidingCoeff, Fin.forall_fin_two, fPlus, qFalling]

/-- The target coloring of `σ₁σ₂` (`σ₂` acting first) on colors `(2, 1, 1)` is `(1, 2, 1)`. -/
theorem braidWordColoring_sigma_one_sigma_two :
    braidWordColoring (m := 3) ![2, 1, 1] [((0 : Fin 2), true), ((1 : Fin 2), true)] =
      ![1, 2, 1] := by
  funext j
  fin_cases j <;> rfl

/-- `K e_0 = v e_0` on `V(2)`: `e_0 = Pi.single 0 1` is the highest weight vector. -/
theorem weightOperator_tprod_single_zero :
    weightOperator (m := 1) (fun _ => 2) (⨂ₜ[RatFunc ℚ] _, (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) =
      𝕏 ^ 2 • ⨂ₜ[RatFunc ℚ] _, (Pi.single 0 1 : Fin 2 → RatFunc ℚ) := by
  have key : ∀ x : Fin 1 → Fin 2, tensorBasis (RatFunc ℚ) (fun _ => 2) x =
      ⨂ₜ[RatFunc ℚ] j, (Pi.single (x j) 1 : Fin 2 → RatFunc ℚ) := by
    intro x
    simp [tensorBasis, weightBasis]
  rw [← key fun _ => 0, weightOperator, Matrix.toLin_self]
  simp [Matrix.diagonal_apply, ite_smul]

/-- Degenerate case: `K` on the empty tensor product `V(∅) = ℚ(v^{1/2})` is the identity. -/
theorem matrixCoord_weightOperator_empty :
    matrixCoord _ (weightOperator (m := 0) ![]) ![] ![] = 1 := by
  rw [matrixCoord, dif_pos ⟨finZeroElim, finZeroElim⟩, weightOperator, LinearMap.toMatrix_toLin]
  simp

/-- On `V(2) ⊗ V(2)` the index of the second factor enters the exponent
`n_1 + n_2 - 2 i_1 - 2 i_2 - 2` of `K`: `K(e_0 ⊗ e_0) = v² e_0 ⊗ e_0`, `K(e_0 ⊗ e_1) = e_0 ⊗ e_1`
and `K(e_1 ⊗ e_1) = v⁻² e_1 ⊗ e_1`, with `v = 𝕏 ^ 2`. -/
theorem matrixCoord_weightOperator_two_two :
    matrixCoord _ (weightOperator ![2, 2]) ![0, 0] ![0, 0] = 𝕏 ^ 4 ∧
      matrixCoord _ (weightOperator ![2, 2]) ![0, 1] ![0, 1] = 1 ∧
      matrixCoord _ (weightOperator ![2, 2]) ![1, 1] ![1, 1] = 𝕏⁻¹ ^ 4 := by
  have h : ∀ a : Fin 2 → ℕ, (∀ j, a j < ![2, 2] j) →
      matrixCoord _ (weightOperator ![2, 2]) a a =
        𝕏 ^ (2 * ∑ j : Fin 2, (((![2, 2] : Fin 2 → ℕ) j : ℤ) - 2 * (a j : ℤ) - 1)) := by
    intro a ha
    rw [matrixCoord, dif_pos ⟨ha, ha⟩, weightOperator, LinearMap.toMatrix_toLin]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by intro j; fin_cases j <;> simp)]
    simp [Fin.sum_univ_two]
  · rw [h _ (by intro j; fin_cases j <;> simp)]
    simp [Fin.sum_univ_two]
  · rw [h _ (by intro j; fin_cases j <;> simp)]
    simp [Fin.sum_univ_two]

/-- Quantum dimension: `tr K⁻¹ = v⁻¹ + v = [2]` on `V(2)`. -/
theorem trace_enhancement_two :
    LinearMap.trace _ _ (enhancement (m := 1) fun _ => 2) = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace _ (tensorBasis _ _), enhancement, LinearMap.toMatrix_toLin,
    Matrix.trace_diagonal, ← (Equiv.piUnique fun _ : Fin 1 => Fin 2).symm.sum_comp]
  simp [Fin.sum_univ_two, Equiv.piUnique, add_comm]

/-- Quantum dimension: `tr K = v + v⁻¹ = [2]` on `V(2)`. -/
theorem trace_weightOperator_two :
    LinearMap.trace _ _ (weightOperator (m := 1) fun _ => 2) = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace _ (tensorBasis _ _), weightOperator,
    LinearMap.toMatrix_toLin, Matrix.trace_diagonal,
    ← (Equiv.piUnique fun _ : Fin 1 => Fin 2).symm.sum_comp]
  simp [Fin.sum_univ_two, Equiv.piUnique]

/-- The basis of `V(n)` is `e_0, …, e_{n-1}` in this order: `e_i` is the coordinate vector
`Pi.single i 1`. -/
theorem weightBasis_apply (K : Type*) [Field K] (n : ℕ) (i : Fin n) :
    weightBasis K n i = Pi.single i 1 := by
  simp [weightBasis]

/-- The product basis of `V(n_1) ⊗ ⋯ ⊗ V(n_m)`: its vector with index `(x_1, …, x_m)` is
`e_{x_1} ⊗ ⋯ ⊗ e_{x_m}`. -/
theorem tensorBasis_apply (K : Type*) [Field K] {m : ℕ} (c : Fin m → ℕ) (x : ∀ j, Fin (c j)) :
    tensorBasis K c x = ⨂ₜ[K] j, (Pi.single (x j) 1 : Fin (c j) → K) := by
  simp [tensorBasis, weightBasis]

/-- The factors stand in the order of the strands: in `V(2) ⊗ V(2)` the vector of the product
basis with index `(0, 1)` is `e_0 ⊗ e_1`, the first index belonging to the first factor. -/
theorem tensorBasis_two_two_zero_one (K : Type*) [Field K] :
    tensorBasis K (m := 2) (fun _ => 2) ![0, 1] =
      ⨂ₜ[K] j, (Pi.single ((![0, 1] : Fin 2 → Fin 2) j) 1 : Fin 2 → K) :=
  tensorBasis_apply K (fun _ => 2) ![0, 1]

/-- `V(n_1) ⊗ ⋯ ⊗ V(n_m)` has dimension `n_1 ⋯ n_m`, the number of vectors of the product
basis. -/
theorem finrank_tensorRep (K : Type*) [Field K] {m : ℕ} (c : Fin m → ℕ) :
    finrank K (TensorRep K c) = ∏ j, c j := by
  rw [Module.finrank_eq_card_basis (tensorBasis K c)]
  simp

/-- The coordinates of `e_{a_1} ⊗ ⋯ ⊗ e_{a_m}` in the product basis: `1` at the index `a` and `0`
elsewhere. -/
theorem tensorBasis_repr_tprod (K : Type*) [Field K] {m : ℕ} (c : Fin m → ℕ)
    (a b : ∀ j, Fin (c j)) :
    (tensorBasis K c).repr (⨂ₜ[K] j, (Pi.single (a j) 1 : Fin (c j) → K)) b =
      if a = b then 1 else 0 := by
  rw [← tensorBasis_apply, Basis.repr_self, Finsupp.single_apply]

/-- The matrix entries of the identity: `1` where the superscripts equal the subscripts, `0`
elsewhere. -/
theorem matrixCoord_id (K : Type*) [Field K] {m : ℕ} (c : Fin m → ℕ) (a b : ∀ j, Fin (c j)) :
    matrixCoord K (LinearMap.id : TensorRep K c →ₗ[K] TensorRep K c) (fun j => a j)
      (fun j => b j) = if a = b then 1 else 0 := by
  rw [matrixCoord, dif_pos ⟨fun j => (a j).isLt, fun j => (b j).isLt⟩, LinearMap.toMatrix_id,
    Matrix.one_apply]
  simp only [Fin.eta]
  exact if_congr eq_comm rfl rfl

/-- The family of matrix entries determines the operator. -/
theorem eq_of_matrixCoord_eq (K : Type*) [Field K] {m : ℕ} (c c' : Fin m → ℕ)
    (A B : TensorRep K c →ₗ[K] TensorRep K c')
    (h : ∀ a b : Fin m → ℕ, matrixCoord K A a b = matrixCoord K B a b) : A = B := by
  refine (tensorBasis K c).ext fun a => ?_
  rw [tensorBasis_apply, tprod_eq_sum_matrixCoord, tprod_eq_sum_matrixCoord]
  exact Finset.sum_congr rfl fun b _ => by rw [h]

/-- Subscripts belong to the source and superscripts to the target: `τ(σ₁)` maps
`V(2) ⊗ V(1)` to `V(1) ⊗ V(2)`, and its entry with subscripts `(1, 0)` and superscripts `(0, 1)`,
the coefficient of `e_0 ⊗ e_1` in the image of `e_1 ⊗ e_0`, is `1`. -/
theorem matrixCoord_braidWordRep_two_one :
    matrixCoord _ (braidWordRep (m := 2) ![2, 1] [((0 : Fin 1), true)]) ![1, 0] ![0, 1] = 1 := by
  show matrixCoord (RatFunc ℚ) (c' := ![2, 1] ∘ strandSwap 0) (braidGenerator ![2, 1] 0 true)
    ![1, 0] ![0, 1] = _
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [braidingCoeff, Fin.forall_fin_two, fPlus, qFalling]

/-- With the roles exchanged the coordinates leave the range of the bases: the entry of the same
operator with subscripts `(0, 1)` and superscripts `(1, 0)` is `0`. -/
theorem matrixCoord_braidWordRep_two_one_swap :
    matrixCoord _ (braidWordRep (m := 2) ![2, 1] [((0 : Fin 1), true)]) ![0, 1] ![1, 0] = 0 := by
  show matrixCoord (RatFunc ℚ) (c' := ![2, 1] ∘ strandSwap 0) (braidGenerator ![2, 1] 0 true)
    ![0, 1] ![1, 0] = _
  rw [matrixCoord, dif_neg]
  rintro ⟨h, -⟩
  have h1 := h 1
  simp at h1

/-- On three strands, `σ₁` exchanges the positions `0` and `1`, and `σ₂` the positions `1` and
`2`. -/
theorem strandSwap_three :
    strandSwap (m := 3) (0 : Fin 2) = Equiv.swap 0 1 ∧
      strandSwap (m := 3) (1 : Fin 2) = Equiv.swap 1 2 := by
  decide

/-- With three different colours the permutation of a braid word is visible: the target colouring
of `σ₁σ₂` (`σ₂` acting first) on the colours `(2, 3, 4)` is `(4, 2, 3)`, the strand of colour `4`
being carried from the last position to the first. -/
theorem braidWordColoring_sigma_one_sigma_two_distinct :
    braidWordColoring (m := 3) ![2, 3, 4] [((0 : Fin 2), true), ((1 : Fin 2), true)] =
      ![4, 2, 3] := by
  funext j
  fin_cases j <;> rfl

/-- The exchanges of neighbouring strands that underlie the generators `σ₁, …, σ_m` of the braid
group on `m + 1` strands generate the whole symmetric group: every permutation of the strands is
the permutation of a braid word. -/
theorem closure_range_strandSwap (m : ℕ) :
    Subgroup.closure (Set.range (strandSwap (m := m + 1))) = ⊤ := by
  have h : Set.range (strandSwap (m := m + 1)) =
      Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ := rfl
  rw [h, eq_top_iff]
  intro x _
  have hx : x ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  exact Subgroup.le_closure_toSubmonoid _ hx

/-- The exchanges of neighbouring strands satisfy the relations of the braid group: each is an
involution, exchanges of strands at distance at least two commute, and neighbouring ones satisfy
the braid relation `s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}`. -/
theorem strandSwap_braid_relations (m : ℕ) :
    (∀ i : Fin (m - 1), strandSwap i * strandSwap i = 1) ∧
      (∀ i j : Fin (m - 1), (i : ℕ) + 2 ≤ j →
        strandSwap i * strandSwap j = strandSwap j * strandSwap i) ∧
      ∀ i j : Fin (m - 1), (j : ℕ) = i + 1 →
        strandSwap i * strandSwap j * strandSwap i =
          strandSwap j * strandSwap i * strandSwap j := by
  refine ⟨fun i => Equiv.swap_mul_self _ _, fun i j hij => ?_, fun i j hij => ?_⟩
  · have hd : (strandSwap i).Disjoint (strandSwap j) := by
      apply Equiv.Perm.disjoint_iff_disjoint_support.2
      rw [strandSwap, strandSwap, Equiv.Perm.support_swap (by simp [Fin.ext_iff]),
        Equiv.Perm.support_swap (by simp [Fin.ext_iff])]
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    exact hd.commute.eq
  · have hi := i.isLt
    have hj := j.isLt
    set a : Fin m := ⟨i, by omega⟩ with ha
    set b : Fin m := ⟨i + 1, by omega⟩ with hb
    set c : Fin m := ⟨i + 2, by omega⟩ with hc
    have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
    have hac : a ≠ c := by simp [ha, hc, Fin.ext_iff]
    have hbc : b ≠ c := by simp [hb, hc, Fin.ext_iff]
    have h1 : strandSwap i = Equiv.swap a b := rfl
    have h2 : strandSwap j = Equiv.swap b c := by
      rw [strandSwap]
      congr 1 <;> simp [hb, hc, hij]
    have hl : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
      rw [Equiv.swap_comm a b, Equiv.swap_comm b c]
      exact Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm
    have hr : Equiv.swap b c * Equiv.swap a b * Equiv.swap b c = Equiv.swap c a :=
      Equiv.swap_mul_swap_mul_swap hab hac
    rw [h1, h2, hl, hr, Equiv.swap_comm]

/-- The target colouring of a braid word is the source colouring composed with the product of
the exchanges of its letters, the first letter, which acts last, standing last; by
`strandSwap_braid_relations` it depends only on the braid that the word presents. -/
theorem braidWordColoring_eq_comp_prod {m : ℕ} (c : Fin m → ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    braidWordColoring c w = c ∘ ⇑(w.reverse.map fun l => strandSwap l.1).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [braidWordColoring, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp [Function.comp_assoc, Equiv.Perm.coe_mul]

/-- The source's description of an operator by its entries, for the braidings:
`B_±(e_a ⊗ e_b) = ∑_{c < n₂, d < n₁} (B_±)^{c,d}_{a,b} e_c ⊗ e_d` with
`(B₊)^{c,d}_{a,b} = f₊(n₁, n₂; a, b, c - b) δ_{c-b,a-d}` and
`(B₋)^{c,d}_{a,b} = f₋(n₁, n₂; a, b, b - c) δ_{c-b,a-d}`. -/
theorem braiding_tmul_single (positive : Bool) (n₁ n₂ : ℕ) (a : Fin n₁) (b : Fin n₂) :
    braiding positive n₁ n₂ ((Pi.single a 1 : Fin n₁ → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single b 1 : Fin n₂ → RatFunc ℚ)) =
      ∑ c : Fin n₂, ∑ d : Fin n₁,
        (if (c : ℤ) - b = a - d then
          (if positive then fPlus n₁ n₂ a b ((c : ℤ) - b) else fMinus n₁ n₂ a b ((b : ℤ) - c))
        else 0) • ((Pi.single c 1 : Fin n₂ → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
          (Pi.single d 1 : Fin n₁ → RatFunc ℚ)) := by
  have key : ∀ (m n : ℕ) (i : Fin m) (j : Fin n),
      (Pi.single i 1 : Fin m → RatFunc ℚ) ⊗ₜ[RatFunc ℚ] (Pi.single j 1 : Fin n → RatFunc ℚ) =
        ((weightBasis (RatFunc ℚ) m).tensorProduct (weightBasis (RatFunc ℚ) n)) (i, j) := by
    intro m n i j
    simp [weightBasis, Basis.tensorProduct_apply]
  rw [key, braiding, Matrix.toLin_self, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [key, Matrix.of_apply, braidingCoeff]
  congr 1
  have : ((a : ℕ) + (b : ℕ) = (c : ℕ) + (d : ℕ)) ↔ ((c : ℤ) - b = a - d) := by omega
  simp only [this]

/-- `B₊(2, 2)(e_0 ⊗ e_0) = v^{-1/2} e_0 ⊗ e_0`. -/
theorem braiding_true_two_two_tmul_zero_zero :
    braiding true 2 2 ((Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) =
      𝕏⁻¹ • ((Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) := by
  rw [braiding_tmul_single]
  simp [Fin.sum_univ_two, fPlus, qFalling]

/-- `B₋(2, 2)(e_0 ⊗ e_0) = v^{1/2} e_0 ⊗ e_0`: the entry is `f₋(2, 2; 0, 0, 0)`, the inverse of
the entry `f₊(2, 2; 0, 0, 0)` of `B₊(2, 2)`. -/
theorem braiding_false_two_two_tmul_zero_zero :
    braiding false 2 2 ((Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) =
      𝕏 • ((Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) := by
  rw [braiding_tmul_single]
  simp [Fin.sum_univ_two, fMinus, qFalling]

/-- `B₊(2, 2)(e_1 ⊗ e_0) = v^{1/2} e_0 ⊗ e_1 - v^{1/2}(v - v⁻¹) e_1 ⊗ e_0`: the braiding is not
the flip of the two factors. -/
theorem braiding_true_two_two_tmul_one_zero :
    braiding true 2 2 ((Pi.single 1 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
        (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) =
      𝕏 • ((Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
          (Pi.single 1 1 : Fin 2 → RatFunc ℚ)) +
        (-(𝕏 * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2))) • ((Pi.single 1 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
          (Pi.single 0 1 : Fin 2 → RatFunc ℚ)) := by
  rw [braiding_tmul_single]
  simp [Fin.sum_univ_two, fPlus, qFalling, qBracket]

/-- No positive power of `v^{1/2}` is `1`: it is an indeterminate. -/
theorem X_pow_ne_one (n : ℕ) (hn : 0 < n) : 𝕏 ^ n ≠ 1 := by
  intro h
  have h2 : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    rw [map_pow, RatFunc.algebraMap_X, map_one, h]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  omega

/-- The vector `e_0 ⊗ e_0` of `V(2) ⊗ V(2)` is not zero. -/
theorem single_tmul_single_ne_zero :
    (Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ] (Pi.single 0 1 : Fin 2 → RatFunc ℚ) ≠ 0 := by
  have key : (Pi.single 0 1 : Fin 2 → RatFunc ℚ) ⊗ₜ[RatFunc ℚ]
      (Pi.single 0 1 : Fin 2 → RatFunc ℚ) =
        ((weightBasis (RatFunc ℚ) 2).tensorProduct (weightBasis (RatFunc ℚ) 2)) (0, 0) := by
    simp [weightBasis, Basis.tensorProduct_apply]
  rw [key]
  exact Basis.ne_zero _ _

/-- An operator of the same shape that is not the braiding: the flip `x ⊗ y ↦ y ⊗ x` fixes
`e_0 ⊗ e_0`, which `B₊(2, 2)` multiplies by `v^{-1/2}`. -/
theorem braiding_true_two_two_ne_comm :
    braiding true 2 2 ≠ (TensorProduct.comm (RatFunc ℚ) (WeightRep (RatFunc ℚ) 2)
      (WeightRep (RatFunc ℚ) 2)).toLinearMap := by
  intro h
  have h0 := braiding_true_two_two_tmul_zero_zero
  rw [h, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h0
  have h2 : (1 : RatFunc ℚ) = 𝕏⁻¹ :=
    smul_left_injective (RatFunc ℚ) single_tmul_single_ne_zero (by simpa using h0)
  apply X_pow_ne_one 1 one_pos
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  field_simp at h2
  rw [pow_one, h2]

/-- The two braidings differ: `B₊(2, 2)` and `B₋(2, 2)` multiply `e_0 ⊗ e_0` by `v^{-1/2}` and by
`v^{1/2}`. -/
theorem braiding_true_two_two_ne_braiding_false :
    braiding true 2 2 ≠ braiding false 2 2 := by
  intro h
  have h0 := braiding_true_two_two_tmul_zero_zero
  rw [h, braiding_false_two_two_tmul_zero_zero] at h0
  have h2 : 𝕏 = 𝕏⁻¹ := smul_left_injective (RatFunc ℚ) single_tmul_single_ne_zero h0
  apply X_pow_ne_one 2 two_pos
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  field_simp at h2
  exact h2

/-- The operator of a one-letter braid word is the braid generator `τ(σ_i^{±1})`. -/
theorem braidWordRep_singleton {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) (positive : Bool) :
    braidWordRep c [(i, positive)] = braidGenerator c i positive :=
  LinearMap.comp_id _

/-- `τ(σ₂) = id ⊗ B₊(2, 2)` on `V(2) ⊗ V(2) ⊗ V(2)`: the entry with subscripts `(0, 1, 0)` and
superscripts `(0, 0, 1)` is the entry `(B₊)^{0,1}_{1,0} = v^{1/2}` of the braiding of the last
two factors. -/
theorem matrixCoord_braidGenerator_three :
    matrixCoord _ (braidGenerator (m := 3) ![2, 2, 2] 1 true) ![0, 1, 0] ![0, 0, 1] = 𝕏 := by
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_succ, strandSwap]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [braidingCoeff, Fin.forall_fin_succ, fPlus, qFalling]

/-- `τ(σ₂)` is the identity on the first factor: an entry whose first subscript and superscript
differ is `0`. -/
theorem matrixCoord_braidGenerator_three_spectator :
    matrixCoord _ (braidGenerator (m := 3) ![2, 2, 2] 1 true) ![0, 1, 0] ![1, 0, 1] = 0 := by
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_succ, strandSwap]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [Fin.forall_fin_succ]

/-- `τ(σ₁) = B₊(2, 2) ⊗ id` on `V(2) ⊗ V(2) ⊗ V(2)`: the entry with subscripts `(1, 0, 0)` and
superscripts `(0, 1, 0)` is the entry `(B₊)^{0,1}_{1,0} = v^{1/2}` of the braiding of the first
two factors. -/
theorem matrixCoord_braidGenerator_three_first :
    matrixCoord _ (braidGenerator (m := 3) ![2, 2, 2] 0 true) ![1, 0, 0] ![0, 1, 0] = 𝕏 := by
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_succ, strandSwap]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [braidingCoeff, Fin.forall_fin_succ, fPlus, qFalling]

/-- `τ(σ₁)` is the identity on the last factor: an entry whose last subscript and superscript
differ is `0`. -/
theorem matrixCoord_braidGenerator_three_spectator_last :
    matrixCoord _ (braidGenerator (m := 3) ![2, 2, 2] 0 true) ![1, 0, 0] ![0, 1, 1] = 0 := by
  rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_succ, strandSwap]; decide), braidGenerator,
    LinearMap.toMatrix_toLin]
  simp [Fin.forall_fin_succ]

/-- `τ(σ₁⁻¹)` on `V(2) ⊗ V(2)` is `B₋(2, 2)`: its entry with subscripts and superscripts `(0, 0)`
is `v^{1/2}`, where `τ(σ₁)` has `v^{-1/2}`. -/
theorem matrixCoord_braidGenerator_false :
    matrixCoord _ (braidGenerator (m := 2) ![2, 2] 0 false) ![0, 0] ![0, 0] = 𝕏 ∧
      matrixCoord _ (braidGenerator (m := 2) ![2, 2] 0 true) ![0, 0] ![0, 0] = 𝕏⁻¹ := by
  constructor
  · rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide), braidGenerator,
      LinearMap.toMatrix_toLin]
    simp [braidingCoeff, Fin.forall_fin_two, fMinus, qFalling]
  · rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide), braidGenerator,
      LinearMap.toMatrix_toLin]
    simp [braidingCoeff, Fin.forall_fin_two, fPlus, qFalling]

/-! ### The diagonal operator `K`, the enhancement `K⁻¹` and the enhanced braid maps -/

/-- `K` acts diagonally on the product basis: it sends `e_{a_1} ⊗ ⋯ ⊗ e_{a_m}` to
`v^(n_1 + ⋯ + n_m - 2a_1 - ⋯ - 2a_m - m)` times itself; `𝕏 = v^{1/2}`. -/
theorem weightOperator_apply_tensorBasis {m : ℕ} (c : Fin m → ℕ) (a : ∀ j, Fin (c j)) :
    weightOperator c (tensorBasis (RatFunc ℚ) c a) =
      𝕏 ^ (2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1)) • tensorBasis (RatFunc ℚ) c a := by
  rw [weightOperator, Matrix.toLin_self]
  simp [Matrix.diagonal_apply, ite_smul]

/-- The enhancement scales each vector of the product basis by the reciprocal power of `v`. -/
theorem enhancement_apply_tensorBasis {m : ℕ} (c : Fin m → ℕ) (a : ∀ j, Fin (c j)) :
    enhancement c (tensorBasis (RatFunc ℚ) c a) =
      𝕏 ^ (-(2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1))) • tensorBasis (RatFunc ℚ) c a := by
  rw [enhancement, Matrix.toLin_self]
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- `K K⁻¹ = 1`: the enhancement is a right inverse of `K`. -/
theorem weightOperator_mul_enhancement {m : ℕ} (c : Fin m → ℕ) :
    weightOperator c * enhancement c = 1 := by
  refine (tensorBasis (RatFunc ℚ) c).ext fun a => ?_
  rw [Module.End.mul_apply, enhancement_apply_tensorBasis, map_smul,
    weightOperator_apply_tensorBasis, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
    zpow_zero, one_smul, Module.End.one_apply]

/-- `K⁻¹ K = 1`: the enhancement is a left inverse of `K`. -/
theorem enhancement_mul_weightOperator {m : ℕ} (c : Fin m → ℕ) :
    enhancement c * weightOperator c = 1 := by
  refine (tensorBasis (RatFunc ℚ) c).ext fun a => ?_
  rw [Module.End.mul_apply, weightOperator_apply_tensorBasis, map_smul,
    enhancement_apply_tensorBasis, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel,
    zpow_zero, one_smul, Module.End.one_apply]

/-- The enhancement is the inverse of `K` in the ring of endomorphisms. -/
theorem enhancement_eq_inverse {m : ℕ} (c : Fin m → ℕ) :
    enhancement c = Ring.inverse (weightOperator c) :=
  (Ring.inverse_unit ⟨_, _, weightOperator_mul_enhancement c, enhancement_mul_weightOperator c⟩).symm

/-- The enhancement is invertible: all its diagonal entries are powers of `v`, hence nonzero. -/
theorem isUnit_enhancement {m : ℕ} (c : Fin m → ℕ) : IsUnit (enhancement c) :=
  ⟨⟨_, _, enhancement_mul_weightOperator c, weightOperator_mul_enhancement c⟩, rfl⟩

/-- The enhanced map `τ̃(β) = τ(β) ∘ K⁻¹` on a vector of the product basis: the image under
`τ(β)`, scaled by the reciprocal power of `v`. -/
theorem braidWordRep_comp_enhancement_apply {m : ℕ} (c : Fin m → ℕ)
    (w : List (Fin (m - 1) × Bool)) (a : ∀ j, Fin (c j)) :
    (braidWordRep c w ∘ₗ enhancement c) (tensorBasis (RatFunc ℚ) c a) =
      𝕏 ^ (-(2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1))) •
        braidWordRep c w (tensorBasis (RatFunc ℚ) c a) := by
  rw [LinearMap.comp_apply, enhancement_apply_tensorBasis, map_smul]

/-- The enhanced map of the trivial braid on one strand of colour `2` is `K⁻¹`, with trace
`v + v⁻¹ = [2]`. -/
theorem trace_braidWordRep_comp_enhancement_two :
    LinearMap.trace _ _ (braidWordRep (m := 1) (fun _ => 2) [] ∘ₗ
      enhancement (m := 1) (fun _ => 2) :
        Module.End (RatFunc ℚ) (TensorRep (RatFunc ℚ) fun _ : Fin 1 => 2)) =
      𝕏 ^ 2 + 𝕏⁻¹ ^ 2 :=
  trace_enhancement_two

/-- The entries of a map precomposed with `K⁻¹`: the entry at `(a, b)` is multiplied by the
reciprocal power of `v` at `a`. -/
theorem matrixCoord_comp_enhancement {m : ℕ} (c c' : Fin m → ℕ)
    (F : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c') (a b : Fin m → ℕ) :
    matrixCoord _ (F ∘ₗ enhancement c) a b =
      𝕏 ^ (-(2 * ∑ j, ((c j : ℤ) - 2 * (a j : ℤ) - 1))) * matrixCoord _ F a b := by
  unfold matrixCoord
  split_ifs with h
  · rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      enhancement_apply_tensorBasis, map_smul, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  · rw [mul_zero]

/-- The enhanced map of `σ₁` on `V(2) ⊗ V(2)` has the entry `v^{-5/2}` at
`(a, b) = ((0, 0), (0, 0))`: the entry `v^{-1/2}` of `τ(σ₁)` times the entry `v⁻²` of `K⁻¹`. -/
theorem matrixCoord_braidWordRep_comp_enhancement :
    matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), true)] ∘ₗ
      enhancement ![2, 2]) ![0, 0] ![0, 0] = 𝕏⁻¹ ^ 5 := by
  have h : matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), true)]) ![0, 0] ![0, 0] =
      𝕏⁻¹ := by
    show matrixCoord (RatFunc ℚ) (c' := ![2, 2] ∘ strandSwap 0) (braidGenerator ![2, 2] 0 true)
      ![0, 0] ![0, 0] = _
    rw [matrixCoord, dif_pos (by simp [Fin.forall_fin_two]; decide), braidGenerator,
      LinearMap.toMatrix_toLin]
    simp [braidingCoeff, Fin.forall_fin_two, fPlus, qFalling]
  rw [matrixCoord_comp_enhancement, h]
  simp [Fin.sum_univ_two]
  rw [← mul_inv, ← pow_succ]

/-- The entry of the enhancement of `V(n)` at `e_b`: the power `v^{-(n - 2b - 1)}`. -/
theorem matrixCoord_enhancement_single (n b : ℕ) (hb : b < n) :
    matrixCoord _ (enhancement ![n]) ![b] ![b] = 𝕏 ^ (-(2 * ((n : ℤ) - 2 * b - 1))) := by
  have h : ∀ j : Fin 1, (![b] : Fin 1 → ℕ) j < ![n] j := by simpa [Fin.forall_fin_one] using hb
  rw [matrixCoord, dif_pos ⟨h, h⟩, enhancement, LinearMap.toMatrix_toLin]
  simp

/-- The entries of the operator of `σ₁^{±1}` on two strands of the same colour are the
coefficients of the braiding. -/
theorem matrixCoord_braidWordRep_letter (n : ℕ) (positive : Bool) (a b c d : ℕ) (ha : a < n)
    (hb : b < n) (hc : c < n) (hd : d < n) :
    matrixCoord _ (braidWordRep (m := 2) ![n, n] [((0 : Fin 1), positive)]) ![a, b] ![c, d] =
      braidingCoeff positive n n a b c d := by
  show matrixCoord (RatFunc ℚ) (c' := ![n, n] ∘ strandSwap 0) (braidGenerator ![n, n] 0 positive)
      ![a, b] ![c, d] = _
  have h1 : ∀ j : Fin 2, (![a, b] : Fin 2 → ℕ) j < ![n, n] j := by
    simp [Fin.forall_fin_two, ha, hb]
  have h2 : ∀ j : Fin 2, (![c, d] : Fin 2 → ℕ) j < (![n, n] ∘ strandSwap (m := 2) 0) j := by
    have e : (![n, n] ∘ strandSwap (m := 2) 0 : Fin 2 → ℕ) = ![n, n] := by
      funext j
      simp only [Function.comp_apply]
      generalize strandSwap (m := 2) 0 j = i
      fin_cases i <;> fin_cases j <;> rfl
    rw [e]
    simp [Fin.forall_fin_two, hc, hd]
  rw [matrixCoord, dif_pos ⟨h1, h2⟩, braidGenerator, LinearMap.toMatrix_toLin]
  simp [Fin.forall_fin_two]

/-- The enhancement fits the braiding when a strand is closed on the right: on two strands of
colour `2`, the partial trace over the second strand of `τ(σ₁^{±1})`, composed with the
enhancement of that strand, is the scalar `v^{∓3/2}`. -/
theorem closure_right_two (positive : Bool) (a c : Fin 2) :
    ∑ b : Fin 2, matrixCoord _ (enhancement ![2]) ![(b : ℕ)] ![(b : ℕ)] *
      matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), positive)])
        ![(a : ℕ), b] ![(c : ℕ), b] =
      if a = c then (if positive then 𝕏⁻¹ ^ 3 else 𝕏 ^ 3) else 0 := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  simp only [matrixCoord_braidWordRep_letter _ _ _ _ _ _ a.2 (Fin.is_lt _) c.2 (Fin.is_lt _),
    matrixCoord_enhancement_single _ _ (Fin.is_lt _), Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;> cases positive <;>
    simp [braidingCoeff, fPlus, fMinus, qFalling, qBracket] <;> field_simp <;> ring

/-- With `K` in the place of `K⁻¹` the same partial trace is no scalar: its entries at `e_0` and
`e_1` differ. -/
theorem not_exists_closure_right_weightOperator :
    ¬ ∃ s : RatFunc ℚ, ∀ a : Fin 2,
      ∑ b : Fin 2, matrixCoord _ (weightOperator ![2]) ![(b : ℕ)] ![(b : ℕ)] *
        matrixCoord _ (braidWordRep (m := 2) ![2, 2] [((0 : Fin 1), true)])
          ![(a : ℕ), b] ![(a : ℕ), b] = s := by
  rintro ⟨s, hs⟩
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have key : ∀ b : Fin 2, matrixCoord _ (weightOperator ![2]) ![(b : ℕ)] ![(b : ℕ)] =
      𝕏 ^ (2 * ((2 : ℤ) - 2 * (b : ℕ) - 1)) := by
    intro b
    have h : ∀ j : Fin 1, (![(b : ℕ)] : Fin 1 → ℕ) j < ![2] j := by
      simpa using Nat.le_of_lt_succ b.2
    rw [matrixCoord, dif_pos ⟨h, h⟩, weightOperator, LinearMap.toMatrix_toLin]
    simp
  have h0 := hs 0
  have h1 := hs 1
  simp only [matrixCoord_braidWordRep_letter _ _ _ _ _ _ (Fin.is_lt _) (Fin.is_lt _)
    (Fin.is_lt _) (Fin.is_lt _), key, Fin.sum_univ_two] at h0 h1
  rw [← h0] at h1
  simp [braidingCoeff, fPlus, qFalling, qBracket] at h1
  field_simp at h1
  have h2 : 𝕏 ^ 8 = 1 := by linear_combination -h1
  have h3 : (Polynomial.X : Polynomial ℚ) ^ 8 = 1 := by
    apply RatFunc.algebraMap_injective (K := ℚ)
    rw [map_pow, RatFunc.algebraMap_X, map_one, h2]
  have h4 := congrArg Polynomial.natDegree h3
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h4
  omega

/-- `B₋(n₂, n₁)` is a left inverse of `B₊(n₁, n₂)` at all colours: the entries `f₋` and `f₊`
give mutually inverse braidings, not only on `V(2) ⊗ V(2)` and `V(2) ⊗ V(1)`. -/
theorem braiding_false_comp_braiding_true_all (n₁ n₂ : ℕ) :
    braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id :=
  braiding_false_comp_braiding_true n₁ n₂

/-- `B₊(n₂, n₁)` is a left inverse of `B₋(n₁, n₂)` at all colours. -/
theorem braiding_true_comp_braiding_false_all (n₁ n₂ : ℕ) :
    braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id :=
  braiding_true_comp_braiding_false n₁ n₂

/-- `τ(σ_i^{∓1}) τ(σ_i^{±1}) = id` for every generator, number of strands and colouring. The
composite ends in the colouring swapped twice, which is the colouring itself, so the two sides
are compared across this equality of types. -/
theorem braidGenerator_comp_braidGenerator_not {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1))
    (positive : Bool) :
    braidGenerator (c ∘ strandSwap i) i (!positive) ∘ₗ braidGenerator c i positive ≍
      (LinearMap.id : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c) :=
  ColoredGenerator.braidGenerator_comp_heq_id c i positive

/-- The same cancellation entry by entry: the word `σ_i^{±1} σ_i^{∓1}` has the entries of the
empty word. -/
theorem matrixCoord_braidWordRep_cancel {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1))
    (positive : Bool) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, positive), (i, !positive)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c []) :=
  GeneratorCancel.generatorCancel m c i positive

/-- Far commutation `τ(σ_i) τ(σ_j) = τ(σ_j) τ(σ_i)` for `i + 2 ≤ j`, entry by entry, for every
number of strands and colouring. -/
theorem matrixCoord_braidWordRep_farComm {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1))
    (hij : (i : ℕ) + 2 ≤ j) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true)]) :=
  GeneratorFarComm.farComm m c i j hij

/-- The braid relation `τ(σ_i) τ(σ_{i+1}) τ(σ_i) = τ(σ_{i+1}) τ(σ_i) τ(σ_{i+1})`, that is the
Yang–Baxter equation for the braidings `B₊`, entry by entry, for every number of strands and
colouring. -/
theorem matrixCoord_braidWordRep_braidRel {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1))
    (hj : (j : ℕ) = i + 1) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true), (i, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true), (j, true)]) :=
  BraidRelation.generatorBraidRel m c i j hj

/-- Rule (2): the operator of a product of two words is the composite of their operators, the
left word taken at the colouring that the right word ends in. The two sides have equal types
only after `braidWordColoring` of a product is unfolded. -/
theorem braidWordRep_append {m : ℕ} (c : Fin m → ℕ) (u v : List (Fin (m - 1) × Bool)) :
    braidWordRep c (u ++ v) ≍ braidWordRep (braidWordColoring c v) u ∘ₗ braidWordRep c v :=
  BraidWordCoordinates.braidWordRep_append_heq c u v

/-- Two maps into summands of equal colourings that agree inside the direct sum of all
colourings are equal, across the equality of the colourings. -/
theorem heq_of_directSum_of_eq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁)
    (B : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂)
    (h : ∀ x, DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c) c₁ (A x) =
      DirectSum.of (fun c : Fin m → ℕ => TensorRep (RatFunc ℚ) c) c₂ (B x)) : A ≍ B := by
  subst hc
  exact heq_of_eq (LinearMap.ext fun x => DirectSum.of_injective _ (h x))

/-- The target colouring depends only on the braid: two words in the generators `σ_i^{±1}`
with the same product in the braid group `B_m` end in the same colouring. -/
theorem braidWordColoring_eq_of_prod_eq {m : ℕ} (c : Fin m → ℕ)
    (w₁ w₂ : List (Fin (m - 1) × Bool))
    (h : (w₁.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod =
      (w₂.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod) :
    braidWordColoring c w₁ = braidWordColoring c w₂ := by
  have h' : SlTwoBraidRep.wordBraid w₁ = SlTwoBraidRep.wordBraid w₂ := h
  rw [BraidWordColoring.coloring m c w₁, BraidWordColoring.coloring m c w₂, h']

/-- `τ` is well defined on the braid group `B_m`: two words in the generators `σ_i^{±1}` with
the same product in `B_m` have the same operator, entry by entry. With rules (1) and (2) this
is the existence of `τ(β)` independent of the word chosen for `β`. -/
theorem matrixCoord_braidWordRep_eq_of_prod_eq {m : ℕ} (c : Fin m → ℕ)
    (w₁ w₂ : List (Fin (m - 1) × Bool))
    (h : (w₁.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod =
      (w₂.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod) :
    matrixCoord (RatFunc ℚ) (braidWordRep c w₁) = matrixCoord (RatFunc ℚ) (braidWordRep c w₂) := by
  have h' : SlTwoBraidRep.wordBraid w₁ = SlTwoBraidRep.wordBraid w₂ := h
  have hcol := braidWordColoring_eq_of_prod_eq c w₁ w₂ h
  refine BraidWordCoordinates.matrixCoord_congr_heq hcol
    (heq_of_directSum_of_eq hcol _ _ fun x => ?_)
  have R := ColoredBraidLift.coloredBraidRep BraidRelation.generatorBraidRel m
  rw [← R.map_wordBraid c w₁ x, ← R.map_wordBraid c w₂ x, h']

/-- Every braid in `B_m` is the product of a word in the generators `σ_i^{±1}`, so the
operators of words give `τ(β)` for every braid `β`; the word ends in the colouring `c`
permuted by the permutation underlying `β`. -/
theorem exists_word_prod_eq {m : ℕ} (c : Fin m → ℕ) (β : BraidGroup m) :
    ∃ w : List (Fin (m - 1) × Bool),
      (w.map fun l => if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹).prod = β ∧
        braidWordColoring c w = c ∘ ⇑(BraidGroup.toPerm m β)⁻¹ := by
  obtain ⟨w, rfl⟩ := BraidWordColoring.wordBraid_surjective m β
  exact ⟨w, rfl, BraidWordColoring.coloring m c w⟩

/-! ### The entries lie in `ℤ[v^{±1/2}]` -/

/-- The q-Pascal rule `[n+1 choose k+1] = v^{-(k+1)} [n choose k+1] + v^{n-k} [n choose k]`,
`v = X²`, at every integer `n` and natural `k`. -/
theorem qBinom_pascal (n : ℤ) (k : ℕ) :
    qBinom (n + 1) ((k : ℤ) + 1) = 𝕏 ^ (-(2 * ((k : ℤ) + 1))) * qBinom n ((k : ℤ) + 1) +
      𝕏 ^ (2 * (n - k)) * qBinom n k := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have hF : ∀ (m : ℤ) (j : ℕ), qFalling m j = ∏ i ∈ Finset.range j, qBracket (m - i) := by
    intro m j
    simp [qFalling]
  have hD : qFalling (k : ℤ) k ≠ 0 := by
    rw [hF, Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    have h := qBracket_ne_zero (k - i) (by omega)
    rwa [Nat.cast_sub hi.le] at h
  have hB : qBracket ((k : ℤ) + 1) ≠ 0 := by
    exact_mod_cast qBracket_ne_zero (k + 1) k.succ_pos
  have s1 : ∀ m : ℤ, qFalling (m + 1) ((k : ℤ) + 1) = qBracket (m + 1) * qFalling m k := by
    intro m
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hF, hF,
      Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
  have s2 : qFalling n ((k : ℤ) + 1) = qFalling n k * qBracket (n - k) := by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hF, hF,
      Finset.prod_range_succ]
  have key : qBracket (n + 1) = 𝕏 ^ (-(2 * ((k : ℤ) + 1))) * qBracket (n - k) +
      𝕏 ^ (2 * (n - k)) * qBracket ((k : ℤ) + 1) := by
    simp only [qBracket, mul_sub, ← zpow_add₀ hX]
    ring_nf
  unfold qBinom
  rw [s1 n, s1 (k : ℤ), s2, key]
  field_simp

/-- Every integer power `X ^ e` of `X = v^{1/2}` lies in the subring generated by `X` and `X⁻¹`. -/
theorem zpow_X_mem_closure (e : ℤ) :
    𝕏 ^ e ∈ Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · rw [zpow_natCast]
    exact pow_mem (Subring.subset_closure (by simp)) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (Subring.subset_closure (by simp)) m

/-- The falling factorial `{x}_k` lies in `ℤ[X^{±1}]` at every integer `x` and `k`. -/
theorem qFalling_mem_closure (x k : ℤ) :
    qFalling x k ∈ Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
  unfold qFalling
  split_ifs
  · exact prod_mem fun i _ => sub_mem (zpow_X_mem_closure _) (zpow_X_mem_closure _)
  · exact zero_mem _

/-- The q-binomial `[n choose k] = {n}_k / {k}_k` lies in `ℤ[X^{±1}]` at every integer `n` and
natural `k`, though it is written as a quotient: by `qBinom_pascal`, induction on `k`, and for
each `k` on `n` upwards and downwards from `[0 choose k+1] = 0`. -/
theorem qBinom_mem_closure (k : ℕ) (n : ℤ) :
    qBinom n k ∈ Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  induction k generalizing n with
  | zero =>
    have h0 : qBinom n ((0 : ℕ) : ℤ) = 1 := by simp [qBinom, qFalling]
    rw [h0]
    exact one_mem _
  | succ k ih =>
    push_cast
    induction n using Int.induction_on with
    | zero =>
      have h0 : qBinom 0 ((k : ℤ) + 1) = 0 := by
        rw [qBinom, qFalling, if_pos (by positivity), show ((k : ℤ) + 1).toNat = k + 1 by omega,
          Finset.prod_range_succ']
        simp [qBracket]
      rw [h0]
      exact zero_mem _
    | succ i hi =>
      rw [qBinom_pascal]
      exact add_mem (mul_mem (zpow_X_mem_closure _) hi) (mul_mem (zpow_X_mem_closure _) (ih _))
    | pred i hi =>
      have h := qBinom_pascal (-(i : ℤ) - 1) k
      rw [sub_add_cancel] at h
      have h' : qBinom (-(i : ℤ) - 1) ((k : ℤ) + 1) = 𝕏 ^ (2 * ((k : ℤ) + 1)) *
          (qBinom (-(i : ℤ)) ((k : ℤ) + 1) -
            𝕏 ^ (2 * (-(i : ℤ) - 1 - k)) * qBinom (-(i : ℤ) - 1) k) := by
        rw [h, add_sub_cancel_right, ← mul_assoc, ← zpow_add₀ hX, add_neg_cancel, zpow_zero,
          one_mul]
      rw [h']
      exact mul_mem (zpow_X_mem_closure _)
        (sub_mem hi (mul_mem (zpow_X_mem_closure _) (ih _)))

/-- Under the source's hypotheses (none: every `(n₁, n₂, a, b, k) ∈ ℤ⁵`), `fPlus` takes its values
in the subring of `ℚ(v^{1/2})` generated by `X = v^{1/2}` and `X⁻¹`, the image of `ℤ[v^{±1/2}]`:
`fPlus` is the source's `f₊ : ℤ⁵ → ℤ[v^{±1/2}]`, read in `ℚ(v^{1/2})`. -/
theorem fPlus_mem (n₁ n₂ a b k : ℤ) :
    fPlus n₁ n₂ a b k ∈ Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
  rcases lt_or_ge k 0 with hk | hk
  · have h0 : fPlus n₁ n₂ a b k = 0 := by simp [fPlus, qFalling, not_le.2 hk]
    rw [h0]
    exact zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hs : (-1 : RatFunc ℚ) ^ (m : ℤ) ∈
        Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
      rw [zpow_natCast]
      exact pow_mem (neg_mem (one_mem _)) m
    exact mul_mem (mul_mem (mul_mem hs (zpow_X_mem_closure _)) (qBinom_mem_closure _ _))
      (qFalling_mem_closure _ _)

/-- Under the source's hypotheses (none: every `(n₁, n₂, a, b, k) ∈ ℤ⁵`), `fMinus` takes its values
in the subring of `ℚ(v^{1/2})` generated by `X = v^{1/2}` and `X⁻¹`, the image of `ℤ[v^{±1/2}]`:
`fMinus` is the source's `f₋ : ℤ⁵ → ℤ[v^{±1/2}]`, read in `ℚ(v^{1/2})`. -/
theorem fMinus_mem (n₁ n₂ a b k : ℤ) :
    fMinus n₁ n₂ a b k ∈ Subring.closure ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc ℚ)) := by
  rcases lt_or_ge k 0 with hk | hk
  · have h0 : fMinus n₁ n₂ a b k = 0 := by simp [fMinus, qFalling, not_le.2 hk]
    rw [h0]
    exact zero_mem _
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact mul_mem (mul_mem (zpow_X_mem_closure _) (qBinom_mem_closure _ _))
      (qFalling_mem_closure _ _)

/-- The permutation underlying the standard generator `σ_i` of the braid group `B_m` is
`strandSwap i`, the transposition of the strands `i` and `i + 1`. -/
theorem toPerm_sigma_eq_strandSwap {m : ℕ} (i : Fin (m - 1)) :
    BraidGroup.toPerm m (BraidGroup.sigma i) = strandSwap i := by
  unfold BraidGroup.toPerm BraidGroup.sigma CoxeterMatrix.braidGenerator
  exact PresentedGroup.toGroup.of _

/-- `σ_i⁻¹` has the same underlying permutation `strandSwap i`. -/
theorem toPerm_sigma_inv_eq_strandSwap {m : ℕ} (i : Fin (m - 1)) :
    BraidGroup.toPerm m (BraidGroup.sigma i)⁻¹ = strandSwap i := by
  rw [map_inv, toPerm_sigma_eq_strandSwap, strandSwap, Equiv.swap_inv]

end QuantumSlTwo.Sanity
