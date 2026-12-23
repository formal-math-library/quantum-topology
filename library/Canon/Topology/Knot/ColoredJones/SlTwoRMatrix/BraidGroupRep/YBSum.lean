import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.WordCoordinates

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def ybLeft (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) : RatFunc ℚ :=
  ∑ x₁ ∈ Finset.range n₂, ∑ x₂ ∈ Finset.range n₁, ∑ y₂ ∈ Finset.range n₃,
    braidingCoeff true n₁ n₂ a₁ a₂ x₁ x₂ * braidingCoeff true n₁ n₃ x₂ a₃ y₂ z₃ *
      braidingCoeff true n₂ n₃ x₁ y₂ z₁ z₂

def ybRight (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) : RatFunc ℚ :=
  ∑ u₂ ∈ Finset.range n₃, ∑ u₃ ∈ Finset.range n₂, ∑ v₂ ∈ Finset.range n₁,
    braidingCoeff true n₂ n₃ a₂ a₃ u₂ u₃ * braidingCoeff true n₁ n₃ a₁ u₂ z₁ v₂ *
      braidingCoeff true n₁ n₂ v₂ u₃ z₂ z₃

def ybLeftOne (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) : RatFunc ℚ :=
  ∑ x ∈ Finset.range n₂,
    if a₁ + a₂ - x < n₁ ∧ a₁ + a₂ - x + a₃ - z₃ < n₃ then
      braidingCoeff true n₁ n₂ a₁ a₂ x (a₁ + a₂ - x) *
        braidingCoeff true n₁ n₃ (a₁ + a₂ - x) a₃ (a₁ + a₂ - x + a₃ - z₃) z₃ *
          braidingCoeff true n₂ n₃ x (a₁ + a₂ - x + a₃ - z₃) z₁ z₂
    else 0

def ybRightOne (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) : RatFunc ℚ :=
  ∑ u ∈ Finset.range n₃,
    if a₂ + a₃ - u < n₂ ∧ a₁ + u - z₁ < n₁ then
      braidingCoeff true n₂ n₃ a₂ a₃ u (a₂ + a₃ - u) *
        braidingCoeff true n₁ n₃ a₁ u z₁ (a₁ + u - z₁) *
          braidingCoeff true n₁ n₂ (a₁ + u - z₁) (a₂ + a₃ - u) z₂ z₃
    else 0

theorem sum_range_eq_single {M : Type*} [AddCommMonoid M] (n e : ℕ) (G : ℕ → M)
    (h : ∀ d, d ≠ e → G d = 0) :
    ∑ d ∈ Finset.range n, G d = if e < n then G e else 0 := by
  split_ifs with he
  · exact Finset.sum_eq_single e (fun d _ hd => h d hd)
      (fun hn => absurd (Finset.mem_range.2 he) hn)
  · exact Finset.sum_eq_zero fun d hd => h d (by rintro rfl; exact he (Finset.mem_range.1 hd))

theorem braidingCoeff_eq_zero {ε : Bool} {n₁ n₂ a b c d : ℕ} (h : a + b ≠ c + d) :
    braidingCoeff ε n₁ n₂ a b c d = 0 := by
  rw [braidingCoeff, if_neg h]

theorem ybLeft_eq_one (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) :
    ybLeft n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = ybLeftOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ := by
  unfold ybLeft ybLeftOne
  refine Finset.sum_congr rfl fun x _ => ?_
  have hin : ∀ x₂, (∑ y ∈ Finset.range n₃,
      braidingCoeff true n₁ n₂ a₁ a₂ x x₂ * braidingCoeff true n₁ n₃ x₂ a₃ y z₃ *
        braidingCoeff true n₂ n₃ x y z₁ z₂) =
      if x₂ + a₃ - z₃ < n₃ then
        braidingCoeff true n₁ n₂ a₁ a₂ x x₂ *
          braidingCoeff true n₁ n₃ x₂ a₃ (x₂ + a₃ - z₃) z₃ *
            braidingCoeff true n₂ n₃ x (x₂ + a₃ - z₃) z₁ z₂
      else 0 := fun x₂ =>
    sum_range_eq_single _ _ _ fun y hy => by
      have h' : x₂ + a₃ ≠ y + z₃ := by omega
      simp only [braidingCoeff_eq_zero h', mul_zero, zero_mul]
  simp_rw [hin]
  rw [sum_range_eq_single n₁ (a₁ + a₂ - x), ite_and]
  intro x₂ hx₂
  have h' : a₁ + a₂ ≠ x + x₂ := by omega
  simp only [braidingCoeff_eq_zero h', zero_mul, ite_self]

theorem ybRight_eq_one (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ) :
    ybRight n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = ybRightOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ := by
  unfold ybRight ybRightOne
  refine Finset.sum_congr rfl fun u _ => ?_
  have hin : ∀ u₃, (∑ v ∈ Finset.range n₁,
      braidingCoeff true n₂ n₃ a₂ a₃ u u₃ * braidingCoeff true n₁ n₃ a₁ u z₁ v *
        braidingCoeff true n₁ n₂ v u₃ z₂ z₃) =
      if a₁ + u - z₁ < n₁ then
        braidingCoeff true n₂ n₃ a₂ a₃ u u₃ *
          braidingCoeff true n₁ n₃ a₁ u z₁ (a₁ + u - z₁) *
            braidingCoeff true n₁ n₂ (a₁ + u - z₁) u₃ z₂ z₃
      else 0 := fun u₃ =>
    sum_range_eq_single _ _ _ fun v hv => by
      have h' : a₁ + u ≠ z₁ + v := by omega
      simp only [braidingCoeff_eq_zero h', mul_zero, zero_mul]
  simp_rw [hin]
  rw [sum_range_eq_single n₂ (a₂ + a₃ - u), ite_and]
  intro u₃ hu₃
  have h' : a₂ + a₃ ≠ u + u₃ := by omega
  simp only [braidingCoeff_eq_zero h', zero_mul, ite_self]

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def bp (n₁ n₂ a b c : ℕ) : RatFunc ℚ := fPlus n₁ n₂ a b ((c : ℤ) - b)

theorem braidingCoeff_true_eq (n₁ n₂ a b c d : ℕ) :
    braidingCoeff true n₁ n₂ a b c d = if a + b = c + d then bp n₁ n₂ a b c else 0 := by
  simp [braidingCoeff, bp]

def termL (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ x : ℕ) : RatFunc ℚ :=
  bp n₁ n₂ a₁ a₂ x * bp n₁ n₃ (a₁ + a₂ - x) a₃ (a₁ + a₂ - x + a₃ - z₃) *
    bp n₂ n₃ x (a₁ + a₂ - x + a₃ - z₃) z₁

def termR (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ u : ℕ) : RatFunc ℚ :=
  bp n₂ n₃ a₂ a₃ u * bp n₁ n₃ a₁ u z₁ * bp n₁ n₂ (a₁ + u - z₁) (a₂ + a₃ - u) z₂

def sumL (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ : ℕ) : RatFunc ℚ :=
  ∑ x ∈ Finset.range n₂,
    if x ≤ a₁ + a₂ ∧ z₃ ≤ a₁ + a₂ - x + a₃ ∧ a₁ + a₂ - x < n₁ ∧
        a₁ + a₂ - x + a₃ - z₃ < n₃ then
      termL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ x
    else 0

def sumR (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ : ℕ) : RatFunc ℚ :=
  ∑ u ∈ Finset.range n₃,
    if u ≤ a₂ + a₃ ∧ z₁ ≤ a₁ + u ∧ a₂ + a₃ - u < n₂ ∧ a₁ + u - z₁ < n₁ then
      termR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ u
    else 0

def YBSumIdentity : Prop :=
  ∀ n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ, a₁ < n₁ → a₂ < n₂ → a₃ < n₃ → z₁ < n₃ → z₂ < n₂ →
    z₃ < n₁ → a₁ + a₂ + a₃ = z₁ + z₂ + z₃ →
      sumL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ = sumR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂

theorem ybLeftOne_eq_sumL {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) :
    ybLeftOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = sumL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ := by
  unfold ybLeftOne sumL termL
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [braidingCoeff_true_eq]
  split_ifs <;> first | rfl | omega | simp

theorem ybRightOne_eq_sumR {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) :
    ybRightOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = sumR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ := by
  unfold ybRightOne sumR termR
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [braidingCoeff_true_eq]
  split_ifs <;> first | rfl | omega | simp

theorem ybLeftOne_of_not_conserved {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (h : a₁ + a₂ + a₃ ≠ z₁ + z₂ + z₃) : ybLeftOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = 0 := by
  unfold ybLeftOne
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [braidingCoeff_true_eq]
  split_ifs <;> first | omega | simp

theorem ybRightOne_of_not_conserved {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (h : a₁ + a₂ + a₃ ≠ z₁ + z₂ + z₃) : ybRightOne n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = 0 := by
  unfold ybRightOne
  refine Finset.sum_eq_zero fun u _ => ?_
  simp only [braidingCoeff_true_eq]
  split_ifs <;> first | omega | simp

theorem ybLeft_eq_ybRight_of_sum_eq {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (H : a₁ + a₂ + a₃ = z₁ + z₂ + z₃ →
      sumL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ = sumR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂) :
    ybLeft n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = ybRight n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ := by
  rw [ybLeft_eq_one, ybRight_eq_one]
  by_cases h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃
  · rw [ybLeftOne_eq_sumL h, ybRightOne_eq_sumR h]
    exact H h
  · rw [ybLeftOne_of_not_conserved h, ybRightOne_of_not_conserved h]

theorem ybLeft_eq_ybRight_of_identity (H : YBSumIdentity) {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ}
    (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₂) (ha₃ : a₃ < n₃) (hz₁ : z₁ < n₃) (hz₂ : z₂ < n₂)
    (hz₃ : z₃ < n₁) :
    ybLeft n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = ybRight n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ :=
  ybLeft_eq_ybRight_of_sum_eq (H _ _ _ _ _ _ _ _ _ ha₁ ha₂ ha₃ hz₁ hz₂ hz₃)

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def piThreeEquiv (d : Fin 3 → ℕ) : (∀ j, Fin (d j)) ≃ Fin (d 0) × Fin (d 1) × Fin (d 2) where
  toFun y := (y 0, y 1, y 2)
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 fun i => Fin.elim0 i))
  left_inv y := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl

theorem sum_pi_three {M : Type*} [AddCommMonoid M] (d : Fin 3 → ℕ) (G : (Fin 3 → ℕ) → M) :
    ∑ y : (∀ j, Fin (d j)), G (fun j => y j) =
      ∑ x₀ ∈ Finset.range (d 0), ∑ x₁ ∈ Finset.range (d 1), ∑ x₂ ∈ Finset.range (d 2),
        G ![x₀, x₁, x₂] := by
  rw [Fintype.sum_equiv (piThreeEquiv d) _ (fun p => G ![p.1, p.2.1, p.2.2]) fun y => ?_]
  · simp only [Fintype.sum_prod_type]
    simp only [Finset.sum_range]
  · refine congrArg G (funext fun j => ?_)
    fin_cases j <;> rfl

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

theorem fPlus_eq_zero_of_neg {n₁ n₂ a b k : ℤ} (hk : k < 0) : fPlus n₁ n₂ a b k = 0 := by
  have h : ¬ (0 ≤ k) := not_le.mpr hk
  simp [fPlus, qBinom, qFalling, h]

theorem bp_eq_zero_of_lt {n₁ n₂ a b c : ℕ} (h : c < b) : bp n₁ n₂ a b c = 0 :=
  fPlus_eq_zero_of_neg (by omega)

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

theorem sumL_eq_sum_K {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ : ℕ} (ha₁ : a₁ < n₁) :
    sumL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ = ∑ K ∈ Finset.range (a₁ + 1),
      if z₃ + K ≤ a₁ ∧ a₂ + K < n₂ ∧ a₁ - K + a₃ - z₃ < n₃ then
        termL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ (a₂ + K) else 0 := by
  unfold sumL
  symm
  refine Finset.sum_bij_ne_zero (fun K _ _ => a₂ + K) ?_ ?_ ?_ ?_
  · intro K _ hK
    rw [Finset.mem_range]
    by_contra hn
    exact hK (if_neg (by omega))
  · intro K₁ _ _ K₂ _ _ h
    omega
  · intro x hx hg
    rw [Finset.mem_range] at hx
    have hc : x ≤ a₁ + a₂ ∧ z₃ ≤ a₁ + a₂ - x + a₃ ∧ a₁ + a₂ - x < n₁ ∧
        a₁ + a₂ - x + a₃ - z₃ < n₃ := by
      by_contra hn
      exact hg (if_neg hn)
    have hT : termL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ x ≠ 0 := by
      intro h0
      exact hg (by rw [if_pos hc, h0])
    have hax : a₂ ≤ x := by
      by_contra hn
      exact hT (by rw [termL, bp_eq_zero_of_lt (by omega : x < a₂), zero_mul, zero_mul])
    have hzx : z₃ + (x - a₂) ≤ a₁ := by
      by_contra hn
      exact hT (by
        rw [termL, bp_eq_zero_of_lt (by omega : a₁ + a₂ - x + a₃ - z₃ < a₃), mul_zero, zero_mul])
    refine ⟨x - a₂, Finset.mem_range.2 (by omega), ?_, by omega⟩
    have hx' : a₂ + (x - a₂) = x := by omega
    rw [if_pos ⟨hzx, by omega, by omega⟩, hx']
    exact hT
  · intro K _ hK
    have hc : z₃ + K ≤ a₁ ∧ a₂ + K < n₂ ∧ a₁ - K + a₃ - z₃ < n₃ := by
      by_contra hn
      exact hK (if_neg hn)
    have e : a₁ + a₂ - (a₂ + K) = a₁ - K := by omega
    rw [if_pos hc, if_pos ⟨by omega, by omega, by omega, by rw [e]; exact hc.2.2⟩]

theorem sumR_eq_sum_L {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ : ℕ} (ha₂ : a₂ < n₂) :
    sumR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ = ∑ L ∈ Finset.range (a₂ + 1),
      if a₃ + L ≤ z₁ ∧ z₁ ≤ a₁ + (a₃ + L) ∧ a₃ + L < n₃ ∧ a₁ + (a₃ + L) - z₁ < n₁ then
        termR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ (a₃ + L) else 0 := by
  unfold sumR
  symm
  refine Finset.sum_bij_ne_zero (fun L _ _ => a₃ + L) ?_ ?_ ?_ ?_
  · intro L _ hL
    rw [Finset.mem_range]
    by_contra hn
    exact hL (if_neg (by omega))
  · intro L₁ _ _ L₂ _ _ h
    omega
  · intro u hu hg
    rw [Finset.mem_range] at hu
    have hc : u ≤ a₂ + a₃ ∧ z₁ ≤ a₁ + u ∧ a₂ + a₃ - u < n₂ ∧ a₁ + u - z₁ < n₁ := by
      by_contra hn
      exact hg (if_neg hn)
    have hT : termR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ u ≠ 0 := by
      intro h0
      exact hg (by rw [if_pos hc, h0])
    have hau : a₃ ≤ u := by
      by_contra hn
      exact hT (by rw [termR, bp_eq_zero_of_lt (by omega : u < a₃), zero_mul, zero_mul])
    have hzu : u ≤ z₁ := by
      by_contra hn
      exact hT (by rw [termR, bp_eq_zero_of_lt (by omega : z₁ < u), mul_zero, zero_mul])
    refine ⟨u - a₃, Finset.mem_range.2 (by omega), ?_, by omega⟩
    have hu' : a₃ + (u - a₃) = u := by omega
    rw [hu', if_pos ⟨hzu, hc.2.1, hu, hc.2.2.2⟩]
    exact hT
  · intro L hLr hL
    rw [Finset.mem_range] at hLr
    have hc : a₃ + L ≤ z₁ ∧ z₁ ≤ a₁ + (a₃ + L) ∧ a₃ + L < n₃ ∧ a₁ + (a₃ + L) - z₁ < n₁ := by
      by_contra hn
      exact hL (if_neg hn)
    rw [if_pos hc, if_pos ⟨by omega, hc.2.1, by omega, hc.2.2.2⟩]

end SlTwoYangBaxter
