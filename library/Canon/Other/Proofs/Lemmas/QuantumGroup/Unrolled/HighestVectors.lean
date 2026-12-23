import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Braiding

/-!
# Weight modules without integral weights

Such a module is spanned by the images of the vectors killed by `E` under the powers of `F`.
-/

noncomputable section

namespace Canon.UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}

/-- The scalar `[j + 1] [λ - j]` by which `E F^(j+1)` differs from `F^j` on a highest vector of
weight `l`. -/
def loweringCoeff (r : ℕ) (l : ℂ) (j : ℕ) : ℂ :=
  qNat (qRoot r) (j + 1) / qBracket r 1 * qBracket r (l - j)

lemma loweringCoeff_ne_zero {l : ℂ} (hl : ∀ n : ℤ, l ≠ n) {j : ℕ} (hj : j + 1 < r) :
    loweringCoeff r l j ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (qNat_qRoot_ne_zero j.succ_pos hj) qBracket_one_ne_zero) ?_
  rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
  rintro ⟨n, hn⟩
  exact hl (r * n + j) (by push_cast; linear_combination hn)

lemma E_F_pow_highest (hX : isWeightModule r X) {l : ℂ} {h : X} (hh : h ∈ weightSpace X l)
    (hE : X.action E h = 0) (j : ℕ) :
    X.action E (X.action (F ^ (j + 1)) h) = loweringCoeff r l j • X.action (F ^ j) h := by
  rw [← Module.End.mul_apply, ← map_mul, E_mul_F_pow]
  simp only [map_add, map_smul, map_sub, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Module.End.mul_apply, hE, hX.2 l h hh, hX.action_Kinv hh, map_zero,
    zero_add, smul_smul, ← sub_smul]
  congr 1
  simp only [loweringCoeff, qBracket, ← qPow_add]
  ring_nf

lemma exists_E_pow_F_pow_highest (hX : isWeightModule r X) {l : ℂ} {h : X}
    (hh : h ∈ weightSpace X l) (hE : X.action E h = 0) (hl : ∀ n : ℤ, l ≠ n) :
    ∀ j, j < r → ∃ c : ℂ, c ≠ 0 ∧ X.action (E ^ j) (X.action (F ^ j) h) = c • h
  | 0, _ => ⟨1, one_ne_zero, by simp⟩
  | j + 1, hj => by
    obtain ⟨c, hc, e⟩ := exists_E_pow_F_pow_highest hX hh hE hl j (by omega)
    refine ⟨loweringCoeff r l j * c, mul_ne_zero (loweringCoeff_ne_zero hl hj) hc, ?_⟩
    rw [pow_succ (E : UnrolledQuantumGroup.Carrier r), map_mul, Module.End.mul_apply,
      E_F_pow_highest hX hh hE, map_smul, e, smul_smul]

lemma E_pow_succ_F_pow_highest (hX : isWeightModule r X) {l : ℂ} {h : X}
    (hh : h ∈ weightSpace X l) (hE : X.action E h = 0) :
    ∀ j, X.action (E ^ (j + 1)) (X.action (F ^ j) h) = 0
  | 0 => by simpa using hE
  | j + 1 => by
    rw [pow_succ (E : UnrolledQuantumGroup.Carrier r), map_mul, Module.End.mul_apply,
      E_F_pow_highest hX hh hE, map_smul, E_pow_succ_F_pow_highest hX hh hE j, smul_zero]

lemma E_pow_F_pow_highest_of_lt (hX : isWeightModule r X) {l : ℂ} {h : X}
    (hh : h ∈ weightSpace X l) (hE : X.action E h = 0) {j m : ℕ} (hjm : j < m) :
    X.action (E ^ m) (X.action (F ^ j) h) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + (j + 1) := ⟨m - (j + 1), by omega⟩
  rw [pow_add, map_mul, Module.End.mul_apply, E_pow_succ_F_pow_highest hX hh hE, map_zero]

/-- No weight of the module is an integer. -/
def NoIntegralWeight (X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) : Prop :=
  ∀ n : ℤ, weightSpace X (n : ℂ) = ⊥

lemma NoIntegralWeight.ne_intCast (h : NoIntegralWeight X) {μ : ℂ} {x : X}
    (hx : x ∈ weightSpace X μ) (hx0 : x ≠ 0) (n : ℤ) : μ ≠ n := fun e =>
  hx0 ((Submodule.mem_bot ℂ).1 (h n ▸ (e ▸ hx)))

/-- A weight vector of a module without integral weights is a combination of lowered highest
vectors. -/
lemma exists_highest_decomposition (hX : isWeightModule r X) (hw : NoIntegralWeight X) :
    ∀ n μ, ∀ v ∈ weightSpace X μ, X.action (E ^ n) v = 0 →
      ∃ h : ℕ → X, (∀ j : ℕ, h j ∈ weightSpace X (μ + 2 * (j : ℂ)) ∧ X.action E (h j) = 0) ∧
        v = ∑ j ∈ Finset.range r, X.action (F ^ j) (h j)
  | 0, μ, v, _, hn => by
    simp only [pow_zero, map_one, Module.End.one_apply] at hn
    exact ⟨fun _ => 0, fun j => ⟨zero_mem _, map_zero _⟩, by simp [hn]⟩
  | n + 1, μ, v, hv, hn => by
    obtain ⟨h, hh, hsum⟩ := exists_highest_decomposition hX hw n (μ + 2) (X.action E v)
      (E_mem_weightSpace hv) (by rw [← Module.End.mul_apply, ← map_mul, ← pow_succ]; exact hn)
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
    have htop : h m = 0 := by
      by_contra h0
      obtain ⟨c, hc, e⟩ := exists_E_pow_F_pow_highest hX (hh m).1 (hh m).2
        (hw.ne_intCast (hh m).1 h0) m (by omega)
      have h1 : X.action (E ^ m) (X.action E v) = 0 := by
        rw [← Module.End.mul_apply, ← map_mul, ← pow_succ,
          E_pow_eq_zero (show r ≤ m + 1 by omega), map_zero, LinearMap.zero_apply]
      rw [hsum, map_sum, Finset.sum_eq_single m, e, smul_eq_zero] at h1
      · exact h0 (h1.resolve_left hc)
      · intro j hj hjm
        exact E_pow_F_pow_highest_of_lt hX (hh j).1 (hh j).2
          (by have := Finset.mem_range.1 hj; omega)
      · intro hm'; exact absurd (Finset.mem_range.2 (by omega)) hm'
    set g : ℕ → X := fun j : ℕ => (loweringCoeff r (μ + 2 + 2 * (j : ℂ)) j)⁻¹ • h j with hg
    set v' := ∑ j ∈ Finset.range m, X.action (F ^ (j + 1)) (g j) with hv'
    have hv'E : X.action E v' = X.action E v := by
      have e2 : X.action E v = ∑ j ∈ Finset.range m, X.action (F ^ j) (h j) := by
        rw [hsum]
        refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => ?_).symm
        simp only [Finset.mem_range] at hj hj'
        rw [show j = m by omega, htop, map_zero]
      rw [e2, hv', map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases h0 : h j = 0
      · simp [hg, h0]
      · rw [hg, map_smul, map_smul, E_F_pow_highest hX (hh j).1 (hh j).2, smul_smul,
          inv_mul_cancel₀ (loweringCoeff_ne_zero (hw.ne_intCast (hh j).1 h0)
            (by have := Finset.mem_range.1 hj; omega)), one_smul]
    have hgw : ∀ j : ℕ, g j ∈ weightSpace X (μ + 2 * (j + 1 : ℕ)) := fun j => by
      rw [show μ + 2 * ((j + 1 : ℕ) : ℂ) = μ + 2 + 2 * j by push_cast; ring]
      exact Submodule.smul_mem _ _ (hh j).1
    have hv'w : v' ∈ weightSpace X μ := by
      refine Submodule.sum_mem _ fun j _ => ?_
      have e := F_pow_mem_weightSpace (hgw j) (j + 1)
      rwa [add_sub_cancel_right] at e
    refine ⟨fun j => j.casesOn (v - v') g, fun j => ?_, ?_⟩
    · rcases j with _ | j
      · exact ⟨by simpa using Submodule.sub_mem _ hv hv'w, by simp [map_sub, hv'E]⟩
      · exact ⟨hgw j, by simp [hg, (hh j).2]⟩
    · rw [show Finset.range r = Finset.range (m + 1) from congrArg _ hm, Finset.sum_range_succ']
      simp [hv']

/-- Two linear maps on a weight module without integral weights that agree on the powers of `F`
applied to the highest vectors are equal. -/
lemma ext_highest (hX : isWeightModule r X) (hw : NoIntegralWeight X) {W : Type*}
    [AddCommGroup W] [Module ℂ W] {f g : X →ₗ[ℂ] W}
    (H : ∀ l, ∀ h ∈ weightSpace X l, X.action E h = 0 → ∀ j < r,
      f (X.action (F ^ j) h) = g (X.action (F ^ j) h)) : f = g := by
  refine linearMap_ext_of_iSup hX.1 fun μ v hv => ?_
  obtain ⟨h, hh, e⟩ := exists_highest_decomposition hX hw r μ v hv
    (by rw [E_pow, map_zero, LinearMap.zero_apply])
  rw [e, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj => H _ _ (hh j).1 (hh j).2 j (Finset.mem_range.1 hj)

end Canon.UnrolledQuantumGroup
