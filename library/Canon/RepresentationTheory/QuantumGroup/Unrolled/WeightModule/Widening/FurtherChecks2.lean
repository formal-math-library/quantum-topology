import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace QuantumSl2

open Complex TensorProduct WeightModule

/-- The bracket `{x}` vanishes only on `rℤ`: if `x ∉ rℤ` and `r ≠ 0`, then `{x} ≠ 0`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem qBracket_ne_zero_of_forall_ne (r : ℕ) (hr : r ≠ 0) (x : ℂ)
    (hx : ∀ k : ℤ, x ≠ k * r) : qBracket r x ≠ 0 := by
  intro h0
  rw [qBracket, sub_eq_zero, qPow, qPow, Complex.exp_eq_exp_iff_exists_int] at h0
  obtain ⟨n, hn⟩ := h0
  apply hx n
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : x - n * r = 0 := by
    field_simp at hn
    linear_combination hn / 2
  exact sub_eq_zero.mp h2

/-- For `0 < m < r` and `k : ℤ`, the bracket `{m + kr}` is not `0`.
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem qBracket_natCast_add_ne_zero (r m : ℕ) (h0 : 0 < m) (hm : m < r) (k : ℤ) :
    qBracket r ((m : ℂ) + k * r) ≠ 0 := by
  refine qBracket_ne_zero_of_forall_ne r (by omega) _ fun k' hk' => ?_
  have h2 : ((m : ℤ) : ℂ) = (((k' - k) * r : ℤ) : ℂ) := by
    push_cast
    linear_combination hk'
  have h3 : (m : ℤ) = (k' - k) * r := Int.cast_injective h2
  rcases le_or_gt (k' - k) 0 with h | h
  · nlinarith
  · nlinarith

/-- On `ℂⁿ` with the action `highestWeightAction r μ n`, if `eCoeff r μ m ≠ 0` for `1 ≤ m < n`,
every subspace stable under `E` and `F` is `0` or the whole space.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem eq_bot_or_eq_top_of_highestWeightAction (r : ℕ) (μ : ℂ) (n : ℕ)
    (hc : ∀ m : ℕ, 1 ≤ m → m < n → eCoeff r μ m ≠ 0) (W : Submodule ℂ (Fin n → ℂ))
    (hE : ∀ v ∈ W, highestWeightAction r μ n .E v ∈ W)
    (hF : ∀ v ∈ W, highestWeightAction r μ n .F v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    rcases n with _ | n'
    · exact absurd (funext fun l => l.elim0) hv0
    · exact ⟨n', rfl⟩
  have hEa : ∀ (v : Fin (n' + 1) → ℂ) (i : Fin (n' + 1)), highestWeightAction r μ (n' + 1) .E v i =
      if h : (i : ℕ) + 1 < n' + 1 then eCoeff r μ (i + 1) * v ⟨i + 1, h⟩ else 0 :=
    fun _ _ => rfl
  have hFa : ∀ (v : Fin (n' + 1) → ℂ) (i : Fin (n' + 1)), highestWeightAction r μ (n' + 1) .F v i =
      if h : (i : ℕ) = 0 then 0 else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ :=
    fun _ _ => rfl
  have step : ∀ j : ℕ, ∀ v ∈ W, ∀ hj : j < n' + 1, v ⟨j, hj⟩ ≠ 0 →
      (∀ l : Fin (n' + 1), j < (l : ℕ) → v l = 0) →
        (Pi.single 0 1 : Fin (n' + 1) → ℂ) ∈ W := by
    intro j
    induction j with
    | zero =>
      intro v hv hj hv0 hvl
      have hv0' : v 0 ≠ 0 := hv0
      convert W.smul_mem (v 0)⁻¹ hv using 1
      funext l
      by_cases hl : l = 0
      · subst hl
        simp [hv0']
      · have hl' : 0 < (l : ℕ) := by
          rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
          · exact absurd (Fin.ext h) hl
          · exact h
        simp [hl, hvl l hl']
    | succ j ih =>
      intro v hv hj hv0 hvl
      refine ih _ (hE v hv) (by omega) ?_ ?_
      · rw [hEa, dif_pos hj]
        exact mul_ne_zero (hc _ (by omega) hj) hv0
      · intro l hl
        rw [hEa]
        split_ifs with h'
        · rw [hvl ⟨l + 1, h'⟩ (by simp only; omega), mul_zero]
        · rfl
  have he0 : (Pi.single 0 1 : Fin (n' + 1) → ℂ) ∈ W := by
    classical
    have hne : (Finset.univ.filter fun l => v l ≠ 0).Nonempty := by
      by_contra hc'
      apply hv0
      funext l
      by_contra hl
      exact hc' ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    set j := (Finset.univ.filter fun l => v l ≠ 0).max' hne
    have hj : v j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    refine step j v hv j.isLt hj fun l hl => ?_
    by_contra hl'
    have := Finset.le_max' (Finset.univ.filter fun l => v l ≠ 0) l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'⟩)
    exact absurd hl (not_lt.mpr this)
  have hall : ∀ m : ℕ, ∀ hm : m < n' + 1, (Pi.single ⟨m, hm⟩ 1 : Fin (n' + 1) → ℂ) ∈ W := by
    intro m
    induction m with
    | zero => intro _; exact he0
    | succ m ih =>
      intro hm
      convert hF _ (ih (by omega)) using 1
      funext l
      rw [hFa]
      by_cases h0 : (l : ℕ) = 0
      · simp [h0, Fin.ext_iff]
      · simp only [h0, ↓reduceDIte, Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | (exfalso; omega)
  refine eq_top_iff.mpr fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  refine Submodule.sum_mem _ fun j _ => ?_
  convert W.smul_mem (w j) (hall j j.isLt) using 1
  funext l
  by_cases hl : l = j
  · subst hl
    simp
  · simp [hl]

/-- The generators act on `ofHighestWeight` by `highestWeightAction`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem ofHighestWeight_ρ_gen_apply (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (g : GeneratorH) :
    (ofHighestWeight r μ n hn h).ρ (Restricted.gen g) = highestWeightAction r μ n g := by
  show highestWeightRep r μ n hn h (Restricted.gen g) = highestWeightAction r μ n g
  simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The highest-weight module `ofHighestWeight r μ n` is simple when `eCoeff r μ m ≠ 0` for
`1 ≤ m < n`: every subspace stable under the action is `0` or the whole space.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem ofHighestWeight_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r)
    (hc : ∀ m : ℕ, 1 ≤ m → m < n → eCoeff r μ m ≠ 0)
    (W : Submodule ℂ (ofHighestWeight r μ n hn h))
    (hW : ∀ a, ∀ v ∈ W, (ofHighestWeight r μ n hn h).ρ a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_eq_top_of_highestWeightAction r μ n hc W
    (fun v hv => by
      have := hW (Restricted.gen .E) v hv
      rwa [ofHighestWeight_ρ_gen_apply] at this)
    (fun v hv => by
      have := hW (Restricted.gen .F) v hv
      rwa [ofHighestWeight_ρ_gen_apply] at this)

/-- On `ofHighestWeight r μ n` (`n > 0`) the first basis vector `e₀` is killed by `E` and has
weight `μ`: `E e₀ = 0`, `H e₀ = μ e₀`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem ofHighestWeight_E_H_single_zero (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (hn0 : 0 < n) :
    (ofHighestWeight r μ n hn h).ρ (Restricted.gen .E) (Pi.single ⟨0, hn0⟩ 1 : Fin n → ℂ) = 0 ∧
    (ofHighestWeight r μ n hn h).ρ (Restricted.gen .H) (Pi.single ⟨0, hn0⟩ 1 : Fin n → ℂ) =
      μ • (Pi.single ⟨0, hn0⟩ 1 : Fin n → ℂ) := by
  rw [ofHighestWeight_ρ_gen_apply, ofHighestWeight_ρ_gen_apply]
  constructor
  · funext l
    show (if h : (l : ℕ) + 1 < n then eCoeff r μ (l + 1) *
      (Pi.single (⟨0, hn0⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) ⟨l + 1, h⟩ else 0) = 0
    split_ifs
    · simp [Fin.ext_iff]
    · rfl
  · funext l
    show (μ - 2 * ((l : ℕ) : ℂ)) * (Pi.single (⟨0, hn0⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) l =
      μ * (Pi.single (⟨0, hn0⟩ : Fin n) (1 : ℂ) : Fin n → ℂ) l
    by_cases hl : l = ⟨0, hn0⟩
    · subst hl
      simp
    · simp [hl]

/-- For `r ≥ 2`, `i < r`, `k : ℤ` and `1 ≤ m ≤ i`, the coefficient `eCoeff r (i + kr) m` is not
`0`.
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem eCoeff_natCast_add_ne_zero (r : ℕ) [r.AtLeastTwo] (i : ℕ) (hi : i < r) (k : ℤ) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m < i + 1) : eCoeff r ((i : ℂ) + k * r) m ≠ 0 := by
  have h1 : qBracket r (m : ℂ) ≠ 0 := by
    simpa using qBracket_natCast_add_ne_zero r m (by omega) (by omega) 0
  have h2 : qBracket r ((i : ℂ) + k * r - m + 1) ≠ 0 := by
    have e : (i : ℂ) + k * r - m + 1 = ((i - m + 1 : ℕ) : ℂ) + k * r := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    exact qBracket_natCast_add_ne_zero r _ (by omega) (by omega) k
  exact div_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero 2 (qBracket_one_ne_zero r))

/-- For `r ≥ 2`, `α ∈ C̈` and `1 ≤ m < r`, the coefficient `eCoeff r (α + r − 1) m` is not `0`.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem eCoeff_typical_ne_zero (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m < r) : eCoeff r (α + r - 1) m ≠ 0 := by
  have h1 : qBracket r (m : ℂ) ≠ 0 := by
    simpa using qBracket_natCast_add_ne_zero r m (by omega) hm 0
  have h2 : qBracket r (α + r - 1 - m + 1) ≠ 0 := by
    rcases hα with hα | ⟨k, rfl⟩
    · refine qBracket_ne_zero_of_forall_ne r (by omega) _ fun k hk => hα ⟨k * r - r + m, ?_⟩
      push_cast
      linear_combination -hk
    · have e : (k : ℂ) * r + r - 1 - m + 1 = ((r - m : ℕ) : ℂ) + (k : ℂ) * r := by
        rw [Nat.cast_sub hm.le]
        ring
      rw [e]
      exact qBracket_natCast_add_ne_zero r _ (by omega) (by omega) _
  exact div_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero 2 (qBracket_one_ne_zero r))

namespace WeightModule

/-- `S_i = standardSimple r i` is simple: for `r ≥ 2` and `i < r`, every subspace stable under
the action of `U_q sl(2)` is `0` or the whole space (`{m} ≠ 0` for `0 < m < r`).
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem standardSimple_stable_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (i : Fin r)
    (W : Submodule ℂ (standardSimple r i))
    (hW : ∀ a, ∀ v ∈ W, (standardSimple r i).ρ a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  ofHighestWeight_eq_bot_or_eq_top r _ _ _ _ (fun m hm1 hm => by
    simpa using eCoeff_natCast_add_ne_zero r i i.isLt 0 m hm1 hm) W hW

/-- The weights of `S_i = standardSimple r i` are `i − 2j`, `0 ≤ j ≤ i`.
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem standardSimple_weights_eq (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    (standardSimple r i).weights =
      {μ | ∃ j : ℕ, j ≤ (i : ℕ) ∧ μ = ((i : ℕ) : ℂ) - 2 * (j : ℂ)} := by
  have hH : (standardSimple r i).ρ (Restricted.gen .H) =
      highestWeightAction r ((i : ℕ) : ℂ) ((i : ℕ) + 1) .H :=
    ofHighestWeight_ρ_gen_apply r _ _ _ _ .H
  ext ν
  simp only [weights, Set.mem_ofPred_eq, hH]
  constructor
  · intro hν
    obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra hc
      exact hv0 (funext fun l => by by_contra hl; exact hc ⟨l, hl⟩)
    have := congr_fun hv' l
    change (((i : ℕ) : ℂ) - 2 * ((l : ℕ) : ℂ)) * v l = ν * v l at this
    exact ⟨l, by omega, (mul_right_cancel₀ hl this).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (Pi.single (⟨j, by omega⟩ : Fin ((i : ℕ) + 1)) (1 : ℂ) : Fin ((i : ℕ) + 1) → ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => by
        have h1 := congr_fun h0 ⟨j, by omega⟩
        simp only [Pi.single_eq_same] at h1
        exact one_ne_zero h1⟩
    funext l
    show (((i : ℕ) : ℂ) - 2 * ((l : ℕ) : ℂ)) *
        (Pi.single (⟨j, by omega⟩ : Fin ((i : ℕ) + 1)) (1 : ℂ) : Fin ((i : ℕ) + 1) → ℂ) l =
      (((i : ℕ) : ℂ) - 2 * (j : ℂ)) *
        (Pi.single (⟨j, by omega⟩ : Fin ((i : ℕ) + 1)) (1 : ℂ) : Fin ((i : ℕ) + 1) → ℂ) l
    by_cases hjl : l = ⟨j, by omega⟩
    · rw [hjl]
    · simp [hjl]

/-- In `S_i = standardSimple r i` the vector `e₀` is killed by `E` and has weight `i`
(`E e₀ = 0`, `H e₀ = i e₀`), and it generates `S_i`: every stable subspace containing `e₀` is
the whole space.
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem standardSimple_highestWeightVector (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    (standardSimple r i).ρ (Restricted.gen .E) (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) = 0 ∧
    (standardSimple r i).ρ (Restricted.gen .H) (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) =
      ((i : ℕ) : ℂ) • (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) ∧
    ∀ W : Submodule ℂ (standardSimple r i), (∀ a, ∀ v ∈ W, (standardSimple r i).ρ a v ∈ W) →
      (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) ∈ W → W = ⊤ := by
  obtain ⟨hE, hH⟩ := ofHighestWeight_E_H_single_zero r ((i : ℕ) : ℂ) ((i : ℕ) + 1) i.isLt
    ⟨0, Or.inr (by push_cast; ring)⟩ (Nat.succ_pos _)
  refine ⟨hE, hH, fun W hW h0 => ?_⟩
  rcases standardSimple_stable_eq_bot_or_eq_top r i W hW with hb | ht
  · rw [hb] at h0
    have h1 := congr_fun ((Submodule.mem_bot ℂ).1 h0 :
      (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) = 0) 0
    simp at h1
  · exact ht

/-- `S_i ⊗ C^H_{kr}`, by its model `standardSimpleShift r i k`, is simple: every subspace stable
under the action is `0` or the whole space.
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem standardSimpleShift_stable_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ)
    (W : Submodule ℂ (standardSimpleShift r i k))
    (hW : ∀ a, ∀ v ∈ W, (standardSimpleShift r i k).ρ a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  ofHighestWeight_eq_bot_or_eq_top r _ _ _ _
    (fun m hm1 hm => eCoeff_natCast_add_ne_zero r i i.isLt k m hm1 hm) W hW

/-- `V_α = typical r α hα` (`α ∈ C̈`) is simple: every subspace stable under the action is `0`
or the whole space (`eCoeff r (α + r − 1) m ≠ 0` for `1 ≤ m < r`, which uses `α ∈ C̈`).
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem typical_stable_eq_bot_or_eq_top (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∈ typicalColours r) (W : Submodule ℂ (typical r α hα))
    (hW : ∀ a, ∀ v ∈ W, (typical r α hα).ρ a v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  ofHighestWeight_eq_bot_or_eq_top r _ _ _ _
    (fun m hm1 hm => eCoeff_typical_ne_zero r α hα m hm1 hm) W hW

/-- In `V_α = typical r α hα` the vector `v₀ = e₀` has `E v₀ = 0` and `H v₀ = (α + r − 1) v₀`,
and it generates `V_α`: every stable subspace containing `v₀` is the whole space.
Catalogue: qt-def-the-simple-projective-highest-weight-modules-v-and-the-set-h. -/
theorem typical_highestWeightVector (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∈ typicalColours r) :
    (typical r α hα).ρ (Restricted.gen .E)
        (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1 : Fin r → ℂ) = 0 ∧
    (typical r α hα).ρ (Restricted.gen .H) (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1 : Fin r → ℂ) =
      (α + r - 1) • (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1 : Fin r → ℂ) ∧
    ∀ W : Submodule ℂ (typical r α hα), (∀ a, ∀ v ∈ W, (typical r α hα).ρ a v ∈ W) →
      (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1 : Fin r → ℂ) ∈ W → W = ⊤ := by
  obtain ⟨hE, hH⟩ := ofHighestWeight_E_H_single_zero r (α + r - 1) r le_rfl
    ⟨1, Or.inl (by push_cast; ring)⟩ (Nat.pos_of_neZero r)
  refine ⟨hE, hH, fun W hW h0 => ?_⟩
  rcases typical_stable_eq_bot_or_eq_top r α hα W hW with hb | ht
  · rw [hb] at h0
    have h1 := congr_fun ((Submodule.mem_bot ℂ).1 h0 :
      (Pi.single ⟨0, Nat.pos_of_neZero r⟩ 1 : Fin r → ℂ) = 0) ⟨0, Nat.pos_of_neZero r⟩
    simp at h1
  · exact ht

end WeightModule

/-- `q^{x + y} = q^x q^y`.
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qPow_add_eq_mul (r : ℕ) (a b : ℂ) : qPow r (a + b) = qPow r a * qPow r b := by
  simp only [qPow]
  rw [← exp_add]
  congr 1
  ring

/-- For `r ≠ 0` and `k : ℤ`, `q^{−kr} = q^{kr}` (both are `(−1)^k`).
Catalogue: qt-not-the-q-power-and-bracket-notation-q-x-x. -/
theorem qPow_neg_intCast_mul (r : ℕ) (hr : r ≠ 0) (k : ℤ) :
    qPow r (-(k * r)) = qPow r (k * r) := by
  rw [qPow, qPow, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp
  push_cast
  ring

/-- For `r ≠ 0` and `k : ℤ`, `{x + kr} = q^{kr} {x}`.
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem qBracket_add_intCast_mul (r : ℕ) (hr : r ≠ 0) (x : ℂ) (k : ℤ) :
    qBracket r (x + k * r) = qPow r (k * r) * qBracket r x := by
  rw [qBracket, qBracket, neg_add, qPow_add_eq_mul, qPow_add_eq_mul, qPow_neg_intCast_mul r hr]
  ring

/-- For `r ≠ 0` and `k : ℤ`, `eCoeff r (μ + kr) m = q^{kr} eCoeff r μ m`: on the model of
`S_i ⊗ C^H_{kr}`, `E` acts by `q^{kr} = (−1)^k` times its action on `S_i`.
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem eCoeff_add_intCast_mul (r : ℕ) (hr : r ≠ 0) (μ : ℂ) (k : ℤ) (m : ℕ) :
    eCoeff r (μ + k * r) m = qPow r (k * r) * eCoeff r μ m := by
  have e : μ + k * r - m + 1 = (μ - m + 1) + k * r := by ring
  rw [eCoeff, eCoeff, e, qBracket_add_intCast_mul r hr]
  ring

namespace WeightModule

open CategoryTheory in
/-- For every Hopf structure `Δ` of `U_q sl(2)` (values `Δ E = 1 ⊗ E + E ⊗ K`,
`Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K^{±1} = K^{±1} ⊗ K^{±1}`, `Δ H = H ⊗ 1 + 1 ⊗ H`), the model
`standardSimpleShift r i k` is isomorphic in `C` to the tensor product `S_i ⊗ C^H_{kr}`, by
`e_j ↦ e_j ⊗ e₀`.
Catalogue: qt-def-the-one-dimensional-modules-c-h-kr. -/
theorem standardSimpleShift_iso_tensorObj_of_hopf (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ)
    (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) :
    Nonempty (standardSimpleShift r i k ≅ tensorObj Δ (standardSimple r i) (oneDim r k)) := by
  have hr : r ≠ 0 := NeZero.ne r
  let e0 : (oneDim r k : Type) := fun _ => 1
  let p0 : (oneDim r k : Type) →ₗ[ℂ] ℂ := (LinearMap.proj 0 : (Fin 1 → ℂ) →ₗ[ℂ] ℂ)
  let f : (standardSimple r i : Type) →ₗ[ℂ] (standardSimple r i) ⊗[ℂ] (oneDim r k) :=
    (TensorProduct.mk ℂ _ _).flip e0
  let g : (standardSimple r i) ⊗[ℂ] (oneDim r k) →ₗ[ℂ] (standardSimple r i : Type) :=
    (TensorProduct.rid ℂ _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id p0
  have hf : ∀ v, f v = v ⊗ₜ e0 := fun _ => rfl
  have hg : ∀ a b, g (a ⊗ₜ b) = p0 b • a := fun a b => by
    simp [g, TensorProduct.rid_tmul]
  have hgf : ∀ v, g (f v) = v := fun v => by
    rw [hf, hg]
    exact one_smul ℂ v
  have hfg : ∀ x, f (g x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hg, hf, TensorProduct.smul_tmul]
      congr 1
      funext l
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      show b 0 * 1 = b 0
      ring
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hS : ∀ g, (standardSimple r i).ρ (Restricted.gen g) =
      highestWeightAction r ((i : ℕ) : ℂ) ((i : ℕ) + 1) g :=
    fun g => ofHighestWeight_ρ_gen_apply r _ _ _ _ g
  have hC : ∀ g, (oneDim r k).ρ (Restricted.gen g) = highestWeightAction r ((k : ℂ) * r) 1 g :=
    fun g => ofHighestWeight_ρ_gen_apply r _ _ _ _ g
  have hM : ∀ g, (standardSimpleShift r i k).ρ (Restricted.gen g) =
      highestWeightAction r (((i : ℕ) : ℂ) + k * r) ((i : ℕ) + 1) g :=
    fun g => ofHighestWeight_ρ_gen_apply r _ _ _ _ g
  have hCE : highestWeightAction r ((k : ℂ) * r) 1 .E e0 = 0 := by
    funext l
    show (if h : (l : ℕ) + 1 < 1 then eCoeff r ((k : ℂ) * r) ((l : ℕ) + 1) * e0 ⟨(l : ℕ) + 1, h⟩
      else 0) = 0
    rw [dif_neg (by omega)]
  have hCF : highestWeightAction r ((k : ℂ) * r) 1 .F e0 = 0 := by
    funext l
    show (if h : (l : ℕ) = 0 then 0 else _) = 0
    rw [dif_pos (by omega)]
  have hl0 : ∀ l : Fin 1, ((l : ℕ) : ℂ) = 0 := fun l => by
    rw [show (l : ℕ) = 0 by omega, Nat.cast_zero]
  have hCK : highestWeightAction r ((k : ℂ) * r) 1 .K e0 = qPow r (k * r) • e0 := by
    funext l
    show qPow r ((k : ℂ) * r - 2 * ((l : ℕ) : ℂ)) * 1 = qPow r (k * r) * 1
    rw [hl0, mul_zero, sub_zero]
  have hCKi : highestWeightAction r ((k : ℂ) * r) 1 .Kinv e0 = qPow r (-(k * r)) • e0 := by
    funext l
    show qPow r (-((k : ℂ) * r - 2 * ((l : ℕ) : ℂ))) * 1 = qPow r (-(k * r)) * 1
    rw [hl0, mul_zero, sub_zero]
  have hCH : highestWeightAction r ((k : ℂ) * r) 1 .H e0 = ((k : ℂ) * r) • e0 := by
    funext l
    show ((k : ℂ) * r - 2 * ((l : ℕ) : ℂ)) * 1 = (k * r) * 1
    rw [hl0, mul_zero, sub_zero]
  have hCE' : (oneDim r k).ρ (Restricted.gen .E) e0 = 0 := by rw [hC]; exact hCE
  have hCF' : (oneDim r k).ρ (Restricted.gen .F) e0 = 0 := by rw [hC]; exact hCF
  have hCK' : (oneDim r k).ρ (Restricted.gen .K) e0 = qPow r (k * r) • e0 := by
    rw [hC]; exact hCK
  have hCKi' : (oneDim r k).ρ (Restricted.gen .Kinv) e0 = qPow r (-(k * r)) • e0 := by
    rw [hC]; exact hCKi
  have hCH' : (oneDim r k).ρ (Restricted.gen .H) e0 = ((k : ℂ) * r) • e0 := by
    rw [hC]; exact hCH
  have hgen : ∀ (g : GeneratorH) (v : (standardSimple r i : Type)),
      (standardSimpleShift r i k).ρ (Restricted.gen g) v ⊗ₜ[ℂ] e0 =
        (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ (Restricted.gen g) (v ⊗ₜ[ℂ] e0) := by
    intro g v
    show _ = Module.endTensorEndAlgHom (Algebra.TensorProduct.map (standardSimple r i).ρ
      (oneDim r k).ρ (Δ.comul (Restricted.gen g))) (v ⊗ₜ e0)
    cases g with
    | E =>
      simp only [Δ.comul_E, map_add, Algebra.TensorProduct.map_tmul, map_one,
        Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
        Module.End.one_apply]
      rw [hCE', hCK', tmul_zero, zero_add, tmul_smul, smul_tmul']
      refine congrArg (fun x : (standardSimple r i : Type) => x ⊗ₜ[ℂ] e0) ?_
      rw [hM, hS]
      funext j
      show (if h : (j : ℕ) + 1 < (i : ℕ) + 1 then
          eCoeff r (((i : ℕ) : ℂ) + k * r) (j + 1) * v ⟨j + 1, h⟩ else 0) =
        qPow r (k * r) * (if h : (j : ℕ) + 1 < (i : ℕ) + 1 then
          eCoeff r ((i : ℕ) : ℂ) (j + 1) * v ⟨j + 1, h⟩ else 0)
      split_ifs
      · rw [eCoeff_add_intCast_mul r hr]
        ring
      · ring
    | F =>
      simp only [Δ.comul_F, map_add, Algebra.TensorProduct.map_tmul, map_one,
        Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
        Module.End.one_apply]
      rw [hCF', tmul_zero, zero_add]
      refine congrArg (fun x : (standardSimple r i : Type) => x ⊗ₜ[ℂ] e0) ?_
      rw [hM, hS]
      rfl
    | K =>
      simp only [Δ.comul_K, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_tmul]
      rw [hCK', tmul_smul, smul_tmul']
      refine congrArg (fun x : (standardSimple r i : Type) => x ⊗ₜ[ℂ] e0) ?_
      rw [hM, hS]
      funext j
      show qPow r (((i : ℕ) : ℂ) + k * r - 2 * ((j : ℕ) : ℂ)) * v j =
        qPow r (k * r) * (qPow r (((i : ℕ) : ℂ) - 2 * ((j : ℕ) : ℂ)) * v j)
      rw [show ((i : ℕ) : ℂ) + k * r - 2 * ((j : ℕ) : ℂ) =
        (((i : ℕ) : ℂ) - 2 * ((j : ℕ) : ℂ)) + k * r by ring, qPow_add_eq_mul]
      ring
    | Kinv =>
      simp only [Δ.comul_Kinv, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_tmul]
      rw [hCKi', tmul_smul, smul_tmul']
      refine congrArg (fun x : (standardSimple r i : Type) => x ⊗ₜ[ℂ] e0) ?_
      rw [hM, hS]
      funext j
      show qPow r (-(((i : ℕ) : ℂ) + k * r - 2 * ((j : ℕ) : ℂ))) * v j =
        qPow r (-(k * r)) * (qPow r (-(((i : ℕ) : ℂ) - 2 * ((j : ℕ) : ℂ))) * v j)
      rw [show -(((i : ℕ) : ℂ) + k * r - 2 * ((j : ℕ) : ℂ)) =
        -(((i : ℕ) : ℂ) - 2 * ((j : ℕ) : ℂ)) + -(k * r) by ring, qPow_add_eq_mul]
      ring
    | H =>
      simp only [Δ.comul_H, map_add, Algebra.TensorProduct.map_tmul, map_one,
        Module.endTensorEndAlgHom_apply, LinearMap.add_apply, AlgebraTensorModule.map_tmul,
        Module.End.one_apply]
      rw [hCH', ← smul_tmul, ← add_tmul]
      refine congrArg (fun x : (standardSimple r i : Type) => x ⊗ₜ[ℂ] e0) ?_
      rw [hM, hS]
      funext j
      show (((i : ℕ) : ℂ) + k * r - 2 * ((j : ℕ) : ℂ)) * v j =
        (((i : ℕ) : ℂ) - 2 * ((j : ℕ) : ℂ)) * v j + (k * r) * v j
      ring
  have hcommv : ∀ a (v : (standardSimple r i : Type)),
      (standardSimpleShift r i k).ρ a v ⊗ₜ[ℂ] e0 =
        (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ a (v ⊗ₜ[ℂ] e0) := by
    intro a
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective (S := ℂ) _ a
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro v
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      show (c • v) ⊗ₜ[ℂ] e0 = c • (v ⊗ₜ[ℂ] e0)
      exact (smul_tmul' c v e0).symm
    | grade1 g => exact hgen g
    | mul a b ha hb =>
      intro v
      rw [map_mul, map_mul, map_mul]
      exact (ha _).trans (congrArg (fun x => (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ
        (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (qRootUnit r) r) a) x) (hb v))
    | add a b ha hb =>
      intro v
      rw [map_add, map_add, map_add]
      exact (add_tmul _ _ _).trans (congrArg₂ (· + ·) (ha v) (hb v))
  have hcomm : ∀ a, f ∘ₗ (standardSimpleShift r i k).ρ a =
      (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ a ∘ₗ f :=
    fun a => LinearMap.ext fun v => hcommv a v
  have hcomm' : ∀ a, g ∘ₗ (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ a =
      (standardSimpleShift r i k).ρ a ∘ₗ g := by
    intro a
    refine LinearMap.ext fun x => ?_
    show g ((tensorObj Δ (standardSimple r i) (oneDim r k)).ρ a x) =
      (standardSimpleShift r i k).ρ a (g x)
    have h1 : (tensorObj Δ (standardSimple r i) (oneDim r k)).ρ a x =
        (standardSimpleShift r i k).ρ a (g x) ⊗ₜ[ℂ] e0 := by
      conv_lhs => rw [← hfg x]
      exact (hcommv a (g x)).symm
    rw [h1]
    exact hgf _
  exact ⟨{ hom := ⟨f, hcomm⟩
           inv := ⟨g, hcomm'⟩
           hom_inv_id := Hom.ext (LinearMap.ext fun v => hgf v)
           inv_hom_id := Hom.ext (LinearMap.ext fun x => hfg x) }⟩

end WeightModule

end QuantumSl2
