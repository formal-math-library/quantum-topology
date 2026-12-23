import Canon.Topology.Knot.ColoredJones.MurakamiRepresentation

noncomputable section

namespace MurakamiRepresentationSanity

open ColoredJones AkutsuDeguchiOhtsuki

theorem sPow_two_one : sPow 2 1 = Complex.I := by
  rw [sPow, show (1 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem sPow_two_neg_one : sPow 2 (-1) = -Complex.I := by
  rw [sPow, show (-1 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = -(Real.pi / 2 * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem qBracket_two_one : qBracket 2 1 = 1 := by
  rw [qBracket, sPow_two_one, sPow_two_neg_one, div_self]
  rw [sub_neg_eq_add, ← two_mul]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

theorem smulOfUnit_apply' (c : ℂˣ) (x : ℂ) : LinearEquiv.smulOfUnit c x = (c : ℂ) • x := rfl

/-- `(Xv)_j = [j] v_{j-1}` for `j > 0`, and `(Xv)_0 = 0`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRaising_apply (N : ℕ) (v : Fin N → ℂ) (j : Fin N) :
    jonesRaising N v j = if h : 0 < (j : ℕ) then
      qBracket N ((j : ℕ) : ℂ) * v ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  unfold jonesRaising
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `(Yv)_j = [j + 1] v_{j+1}` for `j + 1 < N`, and `(Yv)_{N-1} = 0`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesLowering_apply (N : ℕ) (v : Fin N → ℂ) (j : Fin N) :
    jonesLowering N v j = if h : (j : ℕ) + 1 < N then
      qBracket N (((j : ℕ) + 1 : ℕ) : ℂ) * v ⟨(j : ℕ) + 1, h⟩ else 0 := by
  unfold jonesLowering
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `(Kv)_j = s^{j-(N-1)/2} v_j`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesCartan_apply (N : ℕ) (v : Fin N → ℂ) (j : Fin N) :
    jonesCartan N v j = sPow N (((j : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) * v j := rfl

/-- Test (`N = 2`): `X e₀ = e₁`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRaising_two_single_zero :
    jonesRaising 2 (Pi.single 0 1) = Pi.single 1 1 := by
  funext j
  fin_cases j <;> simp [jonesRaising_apply, qBracket_two_one]

/-- Test (`N = 2`): `X e₁ = 0` (the top vector is killed, `[2] = 0`).
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRaising_two_single_one :
    jonesRaising 2 (Pi.single 1 1) = 0 := by
  funext j
  fin_cases j <;> simp [jonesRaising_apply]

/-- For `N = 3`: `X e₁ = [2] e₂`, the index going up.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRaising_three_single_one :
    jonesRaising 3 (Pi.single 1 1) = qBracket 3 2 • Pi.single 2 1 := by
  funext j
  fin_cases j <;> simp [jonesRaising_apply]

/-- Agreement with Mathlib's `LinearMap.pi` at `N = 2`: `X = (v ↦ (0, v₀))`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRaising_two_eq_pi :
    jonesRaising 2 = LinearMap.pi (R := ℂ)
      (![0, LinearMap.proj 0] : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  refine LinearMap.ext fun v => funext fun j => ?_
  fin_cases j <;> simp [jonesRaising_apply, qBracket_two_one]

/-- Test (`N = 2`): `Y e₁ = e₀`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesLowering_two_single_one :
    jonesLowering 2 (Pi.single 1 1) = Pi.single 0 1 := by
  funext j
  fin_cases j <;> simp [jonesLowering_apply, qBracket_two_one]

/-- Test (`N = 2`): `Y e₀ = 0`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesLowering_two_single_zero :
    jonesLowering 2 (Pi.single 0 1) = 0 := by
  funext j
  fin_cases j <;> simp [jonesLowering_apply]

/-- For `N = 3`: `Y e₂ = [2] e₁`, the index going down.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesLowering_three_single_two :
    jonesLowering 3 (Pi.single 2 1) = qBracket 3 2 • Pi.single 1 1 := by
  funext j
  fin_cases j <;> simp [jonesLowering_apply]

/-- Agreement with Mathlib's `LinearMap.pi` at `N = 2`: `Y = (v ↦ (v₁, 0))`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesLowering_two_eq_pi :
    jonesLowering 2 = LinearMap.pi (R := ℂ)
      (![LinearMap.proj 1, 0] : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  refine LinearMap.ext fun v => funext fun j => ?_
  fin_cases j <;> simp [jonesLowering_apply, qBracket_two_one]

/-- Agreement with Mathlib's `LinearEquiv.piCongrRight` at `N = 2`: `K = diag(s^{-1/2}, s^{1/2})`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesCartan_two_eq_piCongrRight :
    jonesCartan 2 = LinearEquiv.piCongrRight (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
      (ψ := fun _ : Fin 2 => ℂ)
      ![LinearEquiv.smulOfUnit (Units.mk0 (sPow 2 (-1 / 2)) (Complex.exp_ne_zero _)),
        LinearEquiv.smulOfUnit (Units.mk0 (sPow 2 (1 / 2)) (Complex.exp_ne_zero _))] := by
  refine LinearEquiv.ext fun v => funext fun j => ?_
  rw [jonesCartan_apply]
  fin_cases j
  · show sPow 2 (((0 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2) * v 0 = sPow 2 (-1 / 2) * v 0
    norm_num
  · show sPow 2 (((1 : ℕ) : ℂ) - (((2 : ℕ) : ℂ) - 1) / 2) * v 1 = sPow 2 (1 / 2) * v 1
    norm_num

/-- Test (`N = 2`): `K e₀ = s^{-1/2} e₀`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesCartan_two_single_zero :
    jonesCartan 2 (Pi.single 0 1) = sPow 2 (-1 / 2) • Pi.single 0 1 := by
  rw [jonesCartan_two_eq_piCongrRight]
  funext j
  fin_cases j
  · simp [LinearEquiv.piCongrRight_apply, smulOfUnit_apply']; rfl
  · simp [LinearEquiv.piCongrRight_apply, smulOfUnit_apply']

/-- Test (`N = 2`): `K e₁ = s^{1/2} e₁`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesCartan_two_single_one :
    jonesCartan 2 (Pi.single 1 1) = sPow 2 (1 / 2) • Pi.single 1 1 := by
  rw [jonesCartan_two_eq_piCongrRight]
  funext j
  fin_cases j <;> simp [LinearEquiv.piCongrRight_apply, smulOfUnit_apply']

/-- The generator images: `E ↦ X`, `F ↦ Y`, `k^{1/2} ↦ K`, `k^{-1/2} ↦ K⁻¹`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRepresentation_gen (N : ℕ) (hN : 2 ≤ N) :
    jonesRepresentation N hN (QuantumSl2.UqTilde.gen _ .E) = jonesRaising N ∧
      jonesRepresentation N hN (QuantumSl2.UqTilde.gen _ .F) = jonesLowering N ∧
      jonesRepresentation N hN (QuantumSl2.UqTilde.gen _ .kHalf) = (jonesCartan N).toLinearMap ∧
      jonesRepresentation N hN (QuantumSl2.UqTilde.gen _ .kHalfInv) =
        (jonesCartan N).symm.toLinearMap := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jonesRepresentation, QuantumSl2.UqTilde.gen]

/-- Test (`N = 2`): `E · e₀ = e₁` in `E`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRepresentation_two_E_single_zero :
    jonesRepresentation 2 le_rfl (QuantumSl2.UqTilde.gen _ .E) (Pi.single 0 1) = Pi.single 1 1 := by
  rw [(jonesRepresentation_gen 2 le_rfl).1, jonesRaising_two_single_zero]

/-- Test (`N = 2`): `F · e₁ = e₀` in `E`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jonesRepresentation_two_F_single_one :
    jonesRepresentation 2 le_rfl (QuantumSl2.UqTilde.gen _ .F) (Pi.single 1 1) = Pi.single 0 1 := by
  rw [(jonesRepresentation_gen 2 le_rfl).2.1, jonesLowering_two_single_one]

/-- Agreement with Mathlib's `RingQuot.liftAlgHom` at `N = 2`: the algebra map on the free algebra
that `jonesRepresentation` lifts sends the generator `E` to `v ↦ (0, v₀)`.
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem liftAlgHom_symm_jonesRepresentation_two_E :
    ((RingQuot.liftAlgHom ℂ).symm (jonesRepresentation 2 le_rfl)).1
        (FreeAlgebra.ι ℂ QuantumSl2.HalfLetter.E) =
      LinearMap.pi (R := ℂ) (![0, LinearMap.proj 0] : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  rw [jonesRepresentation, Equiv.symm_apply_apply, FreeAlgebra.lift_ι_apply]
  exact jonesRaising_two_eq_pi

/-- `(s - s⁻¹)(XY - YX) = K² - K⁻²` on `E` for every `N ≥ 2`, the image of the `E_F` relation
(it holds because `s^N = -1`).
Catalogue: qt-con-murakami-murakami-representation-e. -/
theorem jones_commutator (N : ℕ) (hN : 2 ≤ N) :
    (sPow N 1 - (sPow N 1)⁻¹) • (jonesRaising N * jonesLowering N - jonesLowering N * jonesRaising N) =
      (jonesCartan N).toLinearMap ^ 2 - (jonesCartan N).symm.toLinearMap ^ 2 := by
  have h := congrArg (jonesRepresentation N hN) (RingQuot.mkAlgHom_rel ℂ
    (QuantumSl2.HalfRel.E_F (q := halfRoot N)))
  have hq : ((halfRoot N : ℂˣ) : ℂ) = sPow N 1 := rfl
  simpa only [jonesRepresentation, hq, map_mul, map_smul, map_sub, map_pow,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Units.val_inv_eq_inv_val] using h

/-- `s^k ≠ s^{-k}` for an integer `0 < k < N`: `s = exp(π√-1/N)` is a primitive `2N`-th root of
unity. -/
theorem sPow_sub_sPow_neg_ne_zero (N k : ℕ) (hk : 0 < k) (hkN : k < N) :
    sPow N k - sPow N (-(k : ℂ)) ≠ 0 := by
  intro h
  have h1 : sPow N k = sPow N (-(k : ℂ)) := sub_eq_zero.mp h
  rw [sPow, sPow, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have key : (k : ℂ) = n * N := by
    field_simp at hn
    linear_combination hn / 2
  have key' : (k : ℤ) = n * N := by exact_mod_cast key
  have hdvd : (N : ℤ) ∣ (k : ℤ) := ⟨n, by rw [key']; ring⟩
  have := Int.le_of_dvd (by exact_mod_cast hk) hdvd
  omega

/-- The quantum integers `[k]`, `0 < k < N`, are not zero. -/
theorem qBracket_natCast_ne_zero (N k : ℕ) (hk : 0 < k) (hkN : k < N) : qBracket N k ≠ 0 := by
  have h1 := sPow_sub_sPow_neg_ne_zero N 1 one_pos (by omega)
  rw [Nat.cast_one] at h1
  rw [qBracket]
  exact div_ne_zero (sPow_sub_sPow_neg_ne_zero N k hk hkN) h1

/-- The source's formula on the basis: `X(e_i) = [i + 1] e_{i+1}` for `i + 1 < N`. -/
theorem jonesRaising_single (N : ℕ) (i : Fin N) (h : (i : ℕ) + 1 < N) :
    jonesRaising N (Pi.single i 1) =
      qBracket N (((i : ℕ) + 1 : ℕ) : ℂ) • Pi.single (⟨(i : ℕ) + 1, h⟩ : Fin N) (1 : ℂ) := by
  funext j
  rw [jonesRaising_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) = (i : ℕ) + 1
  · have hj' : j = ⟨(i : ℕ) + 1, h⟩ := Fin.ext hj
    have hi : (⟨(j : ℕ) - 1, by omega⟩ : Fin N) = i := Fin.ext (by simp only [hj]; omega)
    rw [dif_pos (by omega), hi, Pi.single_eq_same, hj', Pi.single_eq_same]
  · have hj' : j ≠ ⟨(i : ℕ) + 1, h⟩ := fun h' => hj (congrArg Fin.val h')
    rw [Pi.single_eq_of_ne hj', mul_zero]
    split_ifs with h0
    · have hi : (⟨(j : ℕ) - 1, by omega⟩ : Fin N) ≠ i := fun h' => hj (by
        have := congrArg Fin.val h'
        simp only at this
        omega)
      rw [Pi.single_eq_of_ne hi, mul_zero]
    · rfl

/-- The source's formula on the basis: `X(e_{N-1}) = 0` (`e_N` is read as `0`). -/
theorem jonesRaising_single_last (N : ℕ) (i : Fin N) (h : (i : ℕ) + 1 = N) :
    jonesRaising N (Pi.single i 1) = 0 := by
  funext j
  rw [jonesRaising_apply]
  split_ifs with h0
  · have hi : (⟨(j : ℕ) - 1, by omega⟩ : Fin N) ≠ i := fun h' => by
      have := congrArg Fin.val h'
      simp only at this
      omega
    rw [Pi.single_eq_of_ne hi, mul_zero]
    rfl
  · rfl

/-- The source's formula on the basis: `Y(e_i) = [i] e_{i-1}` for `0 < i`. -/
theorem jonesLowering_single (N : ℕ) (i : Fin N) (h : 0 < (i : ℕ)) :
    jonesLowering N (Pi.single i 1) =
      qBracket N ((i : ℕ) : ℂ) • Pi.single (⟨(i : ℕ) - 1, by omega⟩ : Fin N) (1 : ℂ) := by
  funext j
  rw [jonesLowering_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) + 1 = (i : ℕ)
  · have hj' : j = ⟨(i : ℕ) - 1, by omega⟩ := Fin.ext (by simp only; omega)
    have hi : (⟨(j : ℕ) + 1, by omega⟩ : Fin N) = i := Fin.ext hj
    rw [dif_pos (by omega), hi, Pi.single_eq_same, hj', Pi.single_eq_same]
    simp only [Nat.sub_add_cancel (show 1 ≤ (i : ℕ) by omega)]
  · have hj' : j ≠ ⟨(i : ℕ) - 1, by omega⟩ := fun h' => hj (by
      have := congrArg Fin.val h'
      simp only at this
      omega)
    rw [Pi.single_eq_of_ne hj', mul_zero]
    split_ifs with h0
    · have hi : (⟨(j : ℕ) + 1, h0⟩ : Fin N) ≠ i := fun h' => hj (congrArg Fin.val h')
      rw [Pi.single_eq_of_ne hi, mul_zero]
    · rfl

/-- The source's formula on the basis: `Y(e_0) = 0` (`e_{-1}` is read as `0`). -/
theorem jonesLowering_single_zero (N : ℕ) (i : Fin N) (h : (i : ℕ) = 0) :
    jonesLowering N (Pi.single i 1) = 0 := by
  funext j
  rw [jonesLowering_apply]
  split_ifs with h0
  · have hi : (⟨(j : ℕ) + 1, h0⟩ : Fin N) ≠ i := fun h' => by
      have := congrArg Fin.val h'
      simp only at this
      omega
    rw [Pi.single_eq_of_ne hi, mul_zero]
    rfl
  · rfl

/-- The source's formula on the basis: `K(e_i) = s^{i-(N-1)/2} e_i`. -/
theorem jonesCartan_single (N : ℕ) (i : Fin N) :
    jonesCartan N (Pi.single i 1) =
      sPow N (((i : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) • Pi.single i (1 : ℂ) := by
  funext j
  rw [jonesCartan_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · rw [hj]
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

/-- A nonzero vector of a `Y`-stable subspace, with coordinates zero from `k` on, leads to `e_0`
by applying `Y` repeatedly. -/
theorem single_zero_mem_of_lowering (N : ℕ) (W : Submodule ℂ (Fin N → ℂ))
    (hY : ∀ w ∈ W, jonesLowering N w ∈ W) :
    ∀ k, k ≤ N → ∀ w ∈ W, (∀ i : Fin N, k ≤ (i : ℕ) → w i = 0) → w ≠ 0 →
      ∃ h : 0 < N, Pi.single (⟨0, h⟩ : Fin N) (1 : ℂ) ∈ W := by
  intro k
  induction k with
  | zero =>
    intro _ w _ hw hne
    exact absurd (funext fun i => hw i (Nat.zero_le _)) hne
  | succ k ih =>
    intro hk w hwW hw hne
    have hkN : k < N := hk
    by_cases hwk : w ⟨k, hkN⟩ = 0
    · refine ih (by omega) w hwW (fun i hi => ?_) hne
      rcases Nat.eq_or_lt_of_le hi with h | h
      · have hi' : i = ⟨k, hkN⟩ := Fin.ext h.symm
        rw [hi', hwk]
      · exact hw i h
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        refine ⟨hkN, ?_⟩
        have hw' : w = w ⟨0, hkN⟩ • Pi.single (⟨0, hkN⟩ : Fin N) (1 : ℂ) := by
          funext i
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hi : i = ⟨0, hkN⟩
          · rw [hi, Pi.single_eq_same, mul_one]
          · rw [Pi.single_eq_of_ne hi, mul_zero]
            exact hw i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
        have h1 : (w ⟨0, hkN⟩)⁻¹ • (w ⟨0, hkN⟩ • Pi.single (⟨0, hkN⟩ : Fin N) (1 : ℂ)) ∈ W := by
          rw [← hw']
          exact W.smul_mem _ hwW
        rw [smul_smul, inv_mul_cancel₀ hwk, one_smul] at h1
        exact h1
      · refine ih (by omega) (jonesLowering N w) (hY w hwW) (fun i hi => ?_) (fun h => ?_)
        · rw [jonesLowering_apply]
          split_ifs with h1
          · rw [hw ⟨(i : ℕ) + 1, h1⟩ (by simp only; omega), mul_zero]
          · rfl
        · have h2 := congrFun h ⟨k - 1, by omega⟩
          rw [jonesLowering_apply, dif_pos (by simp only; omega)] at h2
          have h3 : (⟨k - 1 + 1, by omega⟩ : Fin N) = ⟨k, hkN⟩ := Fin.ext (by simp only; omega)
          simp only [h3, Pi.zero_apply] at h2
          rcases mul_eq_zero.mp h2 with h4 | h4
          · refine qBracket_natCast_ne_zero N k hpos hkN ?_
            rw [← h4]
            congr 2
            omega
          · exact hwk h4

/-- Irreducibility: a subspace of `E` that is stable under `X` and `Y` is `0` or `E`. -/
theorem eq_bot_or_eq_top_of_raising_lowering (N : ℕ) (W : Submodule ℂ (Fin N → ℂ))
    (hX : ∀ w ∈ W, jonesRaising N w ∈ W) (hY : ∀ w ∈ W, jonesLowering N w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  refine Or.inr (eq_top_iff.2 ?_)
  obtain ⟨w, hwW, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨hN, h0⟩ := single_zero_mem_of_lowering N W hY N le_rfl w hwW
    (fun i hi => absurd i.isLt (by omega)) hne
  have hall : ∀ i (hi : i < N), Pi.single (⟨i, hi⟩ : Fin N) (1 : ℂ) ∈ W := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have h1 := hX _ (ih (by omega))
      rw [jonesRaising_single N ⟨i, by omega⟩ hi] at h1
      have h2 := W.smul_mem (qBracket N ((i + 1 : ℕ) : ℂ))⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ (qBracket_natCast_ne_zero N (i + 1) (by omega) hi),
        one_smul] at h2
      exact h2
  rw [← (Pi.basisFun ℂ (Fin N)).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact hall i i.isLt

/-- The representation `E` is irreducible: a subspace stable under the action of
`U_q(sl(2, ℂ))` is `0` or `E`. -/
theorem jonesRepresentation_irreducible (N : ℕ) (hN : 2 ≤ N) (W : Submodule ℂ (Fin N → ℂ))
    (hW : ∀ a : QuantumSl2.UqAtRoot N, ∀ w ∈ W, jonesRepresentation N hN a w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine eq_bot_or_eq_top_of_raising_lowering N W (fun w hw => ?_) (fun w hw => ?_)
  · have h := hW (QuantumSl2.UqTilde.gen _ .E) w hw
    rwa [(jonesRepresentation_gen N hN).1] at h
  · have h := hW (QuantumSl2.UqTilde.gen _ .F) w hw
    rwa [(jonesRepresentation_gen N hN).2.1] at h

theorem sPow_four_one :
    sPow 4 1 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [sPow, show (1 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

theorem sPow_four_neg_one :
    sPow 4 (-1) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [sPow, show (-1 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

theorem sPow_four_two : sPow 4 2 = Complex.I := by
  rw [sPow, show (2 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem sPow_four_neg_two : sPow 4 (-2) = -Complex.I := by
  rw [sPow, show (-2 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) = -(Real.pi / 2 * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Value: at `N = 4` the quantum integer `[2] = s + s⁻¹ = 2 cos(π/4)` is `√2`, not `1`. -/
theorem qBracket_four_two : qBracket 4 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [h, zero_mul] at h2
    norm_num at h2
  have hden : ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I -
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [qBracket, sPow_four_two, sPow_four_neg_two, sPow_four_one, sPow_four_neg_one, hden,
    div_eq_iff (mul_ne_zero hne Complex.I_ne_zero)]
  linear_combination (-Complex.I) * h2

/-- Value (`N = 4`): `X e_1 = [2] e_2 = √2 e_2` in `E`, with a quantum integer that is not `1`. -/
theorem jonesRepresentation_four_E_single_one :
    jonesRepresentation 4 (by norm_num) (QuantumSl2.UqTilde.gen _ .E) (Pi.single 1 1) =
      ((Real.sqrt 2 : ℝ) : ℂ) • Pi.single 2 1 := by
  rw [(jonesRepresentation_gen 4 (by norm_num)).1]
  funext j
  fin_cases j <;> simp [jonesRaising_apply, qBracket_four_two]

/-- Value (`N = 4`): `Y e_2 = [2] e_1 = √2 e_1` in `E`. -/
theorem jonesRepresentation_four_F_single_two :
    jonesRepresentation 4 (by norm_num) (QuantumSl2.UqTilde.gen _ .F) (Pi.single 2 1) =
      ((Real.sqrt 2 : ℝ) : ℂ) • Pi.single 1 1 := by
  rw [(jonesRepresentation_gen 4 (by norm_num)).2.1]
  funext j
  fin_cases j <;> simp [jonesLowering_apply, qBracket_four_two]

/-- Value (`N = 3`): the middle basis vector has weight `s^0 = 1`, `K e_1 = e_1`. The
representation with `K` replaced by `-K`, which satisfies the same relations, fails this. -/
theorem jonesRepresentation_three_kHalf_single_one :
    jonesRepresentation 3 (by norm_num) (QuantumSl2.UqTilde.gen _ .kHalf) (Pi.single 1 1) =
      Pi.single 1 1 := by
  rw [(jonesRepresentation_gen 3 (by norm_num)).2.2.1, LinearEquiv.coe_coe, jonesCartan_single]
  have h : sPow 3 ((((1 : Fin 3) : ℕ) : ℂ) - (((3 : ℕ) : ℂ) - 1) / 2) = 1 := by
    rw [show (((1 : Fin 3) : ℕ) : ℂ) - (((3 : ℕ) : ℂ) - 1) / 2 = 0 by norm_num, sPow]
    simp
  rw [h, one_smul]

/-- Value (`N = 3`): the top basis vector has weight `s = exp(π√-1/3) = 1/2 + (√3/2)√-1`. -/
theorem jonesRepresentation_three_kHalf_single_two :
    jonesRepresentation 3 (by norm_num) (QuantumSl2.UqTilde.gen _ .kHalf) (Pi.single 2 1) =
      ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) • Pi.single 2 1 := by
  rw [(jonesRepresentation_gen 3 (by norm_num)).2.2.1, LinearEquiv.coe_coe, jonesCartan_single]
  have h : sPow 3 ((((2 : Fin 3) : ℕ) : ℂ) - (((3 : ℕ) : ℂ) - 1) / 2) =
      (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (((2 : Fin 3) : ℕ) : ℂ) - (((3 : ℕ) : ℂ) - 1) / 2 = 1 by norm_num, sPow,
      show (1 : ℂ) * Real.pi * Complex.I / ((3 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast
    ring
  rw [h]

/-- Value (`N = 2`, a half-integer exponent): `K e_1 = s^{1/2} e_1` with
`s^{1/2} = exp(π√-1/4) = √2/2 + (√2/2)√-1`. -/
theorem jonesRepresentation_two_kHalf_single_one :
    jonesRepresentation 2 le_rfl (QuantumSl2.UqTilde.gen _ .kHalf) (Pi.single 1 1) =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) • Pi.single 1 1 := by
  rw [(jonesRepresentation_gen 2 le_rfl).2.2.1, LinearEquiv.coe_coe, jonesCartan_two_single_one]
  have h : sPow 2 (1 / 2) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [sPow, show (1 / 2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
  rw [h]

/-- The source's relation `KX = sXK` on `E`, for every `N ≥ 2`. -/
theorem jonesCartan_mul_jonesRaising (N : ℕ) (hN : 2 ≤ N) :
    (jonesCartan N).toLinearMap * jonesRaising N =
      sPow N 1 • (jonesRaising N * (jonesCartan N).toLinearMap) := by
  have h := congrArg (jonesRepresentation N hN) (RingQuot.mkAlgHom_rel ℂ
    (QuantumSl2.HalfRel.E_kHalf (q := halfRoot N)))
  have hq : ((halfRoot N : ℂˣ) : ℂ) = sPow N 1 := rfl
  have h' : jonesRaising N * (jonesCartan N).toLinearMap =
      (sPow N 1)⁻¹ • ((jonesCartan N).toLinearMap * jonesRaising N) := by
    simpa only [jonesRepresentation, hq, map_mul, map_smul, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, Units.val_inv_eq_inv_val] using h
  rw [h', smul_smul, mul_inv_cancel₀ (show sPow N 1 ≠ 0 from Complex.exp_ne_zero _), one_smul]

/-- The source's relation `KY = s⁻¹YK` on `E`, for every `N ≥ 2`. -/
theorem jonesCartan_mul_jonesLowering (N : ℕ) (hN : 2 ≤ N) :
    (jonesCartan N).toLinearMap * jonesLowering N =
      (sPow N 1)⁻¹ • (jonesLowering N * (jonesCartan N).toLinearMap) := by
  have h := congrArg (jonesRepresentation N hN) (RingQuot.mkAlgHom_rel ℂ
    (QuantumSl2.HalfRel.F_kHalf (q := halfRoot N)))
  have hq : ((halfRoot N : ℂˣ) : ℂ) = sPow N 1 := rfl
  have h' : jonesLowering N * (jonesCartan N).toLinearMap =
      sPow N 1 • ((jonesCartan N).toLinearMap * jonesLowering N) := by
    simpa only [jonesRepresentation, hq, map_mul, map_smul, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply] using h
  rw [h', smul_smul, inv_mul_cancel₀ (show sPow N 1 ≠ 0 from Complex.exp_ne_zero _), one_smul]

end MurakamiRepresentationSanity

end
