import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBSum
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.QBinomial

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo BraidWordCoordinates

theorem vec_lt {d : Fin 3 → ℕ} {x₀ x₁ x₂ : ℕ} (h₀ : x₀ < d 0) (h₁ : x₁ < d 1) (h₂ : x₂ < d 2) :
    ∀ j, ![x₀, x₁, x₂] j < d j := by
  intro j
  fin_cases j
  exacts [h₀, h₁, h₂]

theorem matrixCoord_gen_zero (d x z : Fin 3 → ℕ) (ε : Bool) (hx : ∀ j, x j < d j)
    (hz : ∀ j, z j < (d ∘ strandSwap (0 : Fin (3 - 1))) j) :
    matrixCoord (RatFunc ℚ) (braidGenerator d (0 : Fin (3 - 1)) ε) x z =
      if z 2 = x 2 then braidingCoeff ε (d 0) (d 1) (x 0) (x 1) (z 0) (z 1) else 0 := by
  rw [matrixCoord_braidGenerator, if_pos ⟨hx, hz⟩]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h₁ 2 (by decide) (by decide)) h₂
  · refine absurd (fun j hj₀ hj₁ => ?_) h₁
    fin_cases j
    exacts [absurd rfl hj₀, absurd rfl hj₁, h₂]
  · rfl

theorem matrixCoord_gen_one (d x z : Fin 3 → ℕ) (ε : Bool) (hx : ∀ j, x j < d j)
    (hz : ∀ j, z j < (d ∘ strandSwap (1 : Fin (3 - 1))) j) :
    matrixCoord (RatFunc ℚ) (braidGenerator d (1 : Fin (3 - 1)) ε) x z =
      if z 0 = x 0 then braidingCoeff ε (d 1) (d 2) (x 1) (x 2) (z 1) (z 2) else 0 := by
  rw [matrixCoord_braidGenerator, if_pos ⟨hx, hz⟩]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (h₁ 0 (by decide) (by decide)) h₂
  · refine absurd (fun j hj₀ hj₁ => ?_) h₁
    fin_cases j
    exacts [h₂, absurd rfl hj₀, absurd rfl hj₁]
  · rfl

theorem sum_pi_three' {M : Type*} [AddCommMonoid M] (d : Fin 3 → ℕ) (G : (Fin 3 → ℕ) → M)
    (n₀ n₁ n₂ : ℕ) (h₀ : d 0 = n₀) (h₁ : d 1 = n₁) (h₂ : d 2 = n₂) :
    ∑ y : (∀ j, Fin (d j)), G (fun j => y j) =
      ∑ x₀ ∈ Finset.range n₀, ∑ x₁ ∈ Finset.range n₁, ∑ x₂ ∈ Finset.range n₂,
        G ![x₀, x₁, x₂] := by
  rw [sum_pi_three, h₀, h₁, h₂]

theorem matrixCoord_left_eq_six (c a z : Fin 3 → ℕ) (ha : ∀ j, a j < c j)
    (hz : ∀ j, z j < ![c 2, c 1, c 0] j) :
    matrixCoord (RatFunc ℚ)
        (braidWordRep c [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) a z =
      ∑ y₀ ∈ Finset.range (c 1), ∑ y₁ ∈ Finset.range (c 2), ∑ y₂ ∈ Finset.range (c 0),
        (if z 2 = y₂ then braidingCoeff true (c 1) (c 2) y₀ y₁ (z 0) (z 1) else 0) *
          ∑ w₀ ∈ Finset.range (c 1), ∑ w₁ ∈ Finset.range (c 0), ∑ w₂ ∈ Finset.range (c 2),
            (if y₀ = w₀ then braidingCoeff true (c 0) (c 2) w₁ w₂ y₁ y₂ else 0) *
              (if w₂ = a 2 then braidingCoeff true (c 0) (c 1) (a 0) (a 1) w₀ w₁ else 0) := by
  have e : braidWordRep c [((0 : Fin (3 - 1)), true), (1, true), (0, true)] =
      braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)]) 0 true ∘ₗ
        (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true)]) 1 true ∘ₗ
          braidGenerator c 0 true) := rfl
  rw [e]
  refine (matrixCoord_comp (c' :=braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)])
    (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)]) 0 true)
    (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true)]) 1 true ∘ₗ
      braidGenerator c 0 true) a z).trans ?_
  refine (sum_pi_three' _ (fun y => matrixCoord (RatFunc ℚ)
    (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)]) 0 true) y z *
      matrixCoord (RatFunc ℚ) (c' := braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)])
        (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true)]) 1 true ∘ₗ
          braidGenerator c 0 true) a y) (c 1) (c 2) (c 0) rfl rfl rfl).trans ?_
  refine Finset.sum_congr rfl fun y₀ hy₀ => Finset.sum_congr rfl fun y₁ hy₁ =>
    Finset.sum_congr rfl fun y₂ hy₂ => ?_
  rw [Finset.mem_range] at hy₀ hy₁ hy₂
  have hz' : ∀ j, z j < (braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)] ∘
      strandSwap (0 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hz 0, hz 1, hz 2]
  have hy' : ∀ j, ![y₀, y₁, y₂] j < (braidWordColoring c [((0 : Fin (3 - 1)), true)] ∘
      strandSwap (1 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hy₀, hy₁, hy₂]
  refine congrArg₂ (· * ·) ((matrixCoord_gen_zero
    (braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true)]) ![y₀, y₁, y₂] z true
    (vec_lt hy₀ hy₁ hy₂) hz').trans rfl) ?_
  refine (matrixCoord_comp (c' :=braidWordColoring c [((0 : Fin (3 - 1)), true)])
    (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true)]) 1 true)
    (braidGenerator c 0 true) a ![y₀, y₁, y₂]).trans ?_
  refine (sum_pi_three' (braidWordColoring c [((0 : Fin (3 - 1)), true)])
    (fun w => matrixCoord (RatFunc ℚ)
    (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true)]) 1 true) w
      ![y₀, y₁, y₂] * matrixCoord (RatFunc ℚ) (braidGenerator c 0 true) a w)
    (c 1) (c 0) (c 2) rfl rfl rfl).trans ?_
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr rfl
    fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
  rw [Finset.mem_range] at hw₀ hw₁ hw₂
  have hw' : ∀ j, ![w₀, w₁, w₂] j < (c ∘ strandSwap (0 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hw₀, hw₁, hw₂]
  rw [matrixCoord_gen_one (braidWordColoring c [((0 : Fin (3 - 1)), true)]) ![w₀, w₁, w₂]
    ![y₀, y₁, y₂] true (vec_lt hw₀ hw₁ hw₂) hy', matrixCoord_gen_zero c a ![w₀, w₁, w₂] true ha hw']
  rfl

theorem six_collapse_left {R : Type*} [CommSemiring R] (n₀ n₁ n₂ a₂ z₂ : ℕ) (ha : a₂ < n₂)
    (hz : z₂ < n₀) (A : ℕ → ℕ → R) (B : ℕ → ℕ → ℕ → ℕ → R) (C : ℕ → ℕ → R) :
    ∑ y₀ ∈ Finset.range n₁, ∑ y₁ ∈ Finset.range n₂, ∑ y₂ ∈ Finset.range n₀,
        (if z₂ = y₂ then A y₀ y₁ else 0) *
          ∑ w₀ ∈ Finset.range n₁, ∑ w₁ ∈ Finset.range n₀, ∑ w₂ ∈ Finset.range n₂,
            (if y₀ = w₀ then B w₁ w₂ y₁ y₂ else 0) * (if w₂ = a₂ then C w₀ w₁ else 0) =
      ∑ x₁ ∈ Finset.range n₁, ∑ x₂ ∈ Finset.range n₀, ∑ y₂ ∈ Finset.range n₂,
        C x₁ x₂ * B x₂ a₂ y₂ z₂ * A x₁ y₂ := by
  refine Finset.sum_congr rfl fun y₀ hy₀ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  refine (sum_range_eq_single n₀ z₂ (fun y₂ => (if z₂ = y₂ then A y₀ y₁ else 0) *
    ∑ w₀ ∈ Finset.range n₁, ∑ w₁ ∈ Finset.range n₀, ∑ w₂ ∈ Finset.range n₂,
      (if y₀ = w₀ then B w₁ w₂ y₁ y₂ else 0) * (if w₂ = a₂ then C w₀ w₁ else 0))
    fun d hd => by rw [if_neg (fun h => hd h.symm), zero_mul]).trans ?_
  rw [if_pos hz, if_pos rfl]
  refine (congrArg (A y₀ y₁ * ·) (sum_range_eq_single n₁ y₀ (fun w₀ =>
    ∑ w₁ ∈ Finset.range n₀, ∑ w₂ ∈ Finset.range n₂,
      (if y₀ = w₀ then B w₁ w₂ y₁ z₂ else 0) * (if w₂ = a₂ then C w₀ w₁ else 0))
    fun d hd => Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => by
      rw [if_neg (fun h => hd h.symm), zero_mul])).trans ?_
  rw [if_pos (Finset.mem_range.1 hy₀), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [sum_range_eq_single n₂ a₂ _ fun d hd => by rw [if_neg hd, mul_zero]]
  rw [if_pos ha, if_pos rfl, if_pos rfl]
  ring

theorem matrixCoord_left (c a z : Fin 3 → ℕ) (ha : ∀ j, a j < c j)
    (hz : ∀ j, z j < ![c 2, c 1, c 0] j) :
    matrixCoord (RatFunc ℚ)
        (braidWordRep c [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) a z =
      ybLeft (c 0) (c 1) (c 2) (a 0) (a 1) (a 2) (z 0) (z 1) (z 2) := by
  rw [matrixCoord_left_eq_six c a z ha hz, six_collapse_left (c 0) (c 1) (c 2) (a 2) (z 2)
    (ha 2) (hz 2)]
  rfl

theorem six_collapse_right {R : Type*} [CommSemiring R] (n₀ n₁ n₂ a₀ z₀ : ℕ) (ha : a₀ < n₀)
    (hz : z₀ < n₂) (A : ℕ → ℕ → R) (B : ℕ → ℕ → ℕ → ℕ → R) (C : ℕ → ℕ → R) :
    ∑ y₀ ∈ Finset.range n₂, ∑ y₁ ∈ Finset.range n₀, ∑ y₂ ∈ Finset.range n₁,
        (if z₀ = y₀ then A y₁ y₂ else 0) *
          ∑ w₀ ∈ Finset.range n₀, ∑ w₁ ∈ Finset.range n₂, ∑ w₂ ∈ Finset.range n₁,
            (if y₂ = w₂ then B w₀ w₁ y₀ y₁ else 0) * (if w₀ = a₀ then C w₁ w₂ else 0) =
      ∑ u₂ ∈ Finset.range n₂, ∑ u₃ ∈ Finset.range n₁, ∑ v₂ ∈ Finset.range n₀,
        C u₂ u₃ * B a₀ u₂ z₀ v₂ * A v₂ u₃ := by
  refine (sum_range_eq_single n₂ z₀ (fun y₀ => ∑ y₁ ∈ Finset.range n₀,
    ∑ y₂ ∈ Finset.range n₁, (if z₀ = y₀ then A y₁ y₂ else 0) *
      ∑ w₀ ∈ Finset.range n₀, ∑ w₁ ∈ Finset.range n₂, ∑ w₂ ∈ Finset.range n₁,
        (if y₂ = w₂ then B w₀ w₁ y₀ y₁ else 0) * (if w₀ = a₀ then C w₁ w₂ else 0))
    fun d hd => Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by
      rw [if_neg (fun h => hd h.symm), zero_mul]).trans ?_
  rw [if_pos hz]
  have hin : ∀ y₁ ∈ Finset.range n₀, ∀ y₂ ∈ Finset.range n₁,
      (if z₀ = z₀ then A y₁ y₂ else 0) *
        ∑ w₀ ∈ Finset.range n₀, ∑ w₁ ∈ Finset.range n₂, ∑ w₂ ∈ Finset.range n₁,
          (if y₂ = w₂ then B w₀ w₁ z₀ y₁ else 0) * (if w₀ = a₀ then C w₁ w₂ else 0) =
      ∑ w₁ ∈ Finset.range n₂, A y₁ y₂ * B a₀ w₁ z₀ y₁ * C w₁ y₂ := by
    intro y₁ _ y₂ hy₂
    rw [if_pos rfl, sum_range_eq_single n₀ a₀ (fun w₀ =>
      ∑ w₁ ∈ Finset.range n₂, ∑ w₂ ∈ Finset.range n₁,
        (if y₂ = w₂ then B w₀ w₁ z₀ y₁ else 0) * (if w₀ = a₀ then C w₁ w₂ else 0))
      fun d hd => Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => by
        rw [if_neg hd, mul_zero], if_pos ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [sum_range_eq_single n₁ y₂ _ fun d hd => by rw [if_neg (fun h => hd h.symm), zero_mul],
      if_pos (Finset.mem_range.1 hy₂), if_pos rfl, if_pos rfl]
    ring
  rw [Finset.sum_congr rfl fun y₁ hy₁ => Finset.sum_congr rfl fun y₂ hy₂ => hin y₁ hy₁ y₂ hy₂]
  calc ∑ y₁ ∈ Finset.range n₀, ∑ y₂ ∈ Finset.range n₁, ∑ w₁ ∈ Finset.range n₂,
        A y₁ y₂ * B a₀ w₁ z₀ y₁ * C w₁ y₂
      = ∑ y₁ ∈ Finset.range n₀, ∑ w₁ ∈ Finset.range n₂, ∑ y₂ ∈ Finset.range n₁,
        A y₁ y₂ * B a₀ w₁ z₀ y₁ * C w₁ y₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w₁ ∈ Finset.range n₂, ∑ y₁ ∈ Finset.range n₀, ∑ y₂ ∈ Finset.range n₁,
        A y₁ y₂ * B a₀ w₁ z₀ y₁ * C w₁ y₂ := Finset.sum_comm
    _ = ∑ w₁ ∈ Finset.range n₂, ∑ y₂ ∈ Finset.range n₁, ∑ y₁ ∈ Finset.range n₀,
        A y₁ y₂ * B a₀ w₁ z₀ y₁ * C w₁ y₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo BraidWordCoordinates

theorem matrixCoord_right_eq_six (c a z : Fin 3 → ℕ) (ha : ∀ j, a j < c j)
    (hz : ∀ j, z j < ![c 2, c 1, c 0] j) :
    matrixCoord (RatFunc ℚ)
        (braidWordRep c [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) a z =
      ∑ y₀ ∈ Finset.range (c 2), ∑ y₁ ∈ Finset.range (c 0), ∑ y₂ ∈ Finset.range (c 1),
        (if z 0 = y₀ then braidingCoeff true (c 0) (c 1) y₁ y₂ (z 1) (z 2) else 0) *
          ∑ w₀ ∈ Finset.range (c 0), ∑ w₁ ∈ Finset.range (c 2), ∑ w₂ ∈ Finset.range (c 1),
            (if y₂ = w₂ then braidingCoeff true (c 0) (c 2) w₀ w₁ y₀ y₁ else 0) *
              (if w₀ = a 0 then braidingCoeff true (c 1) (c 2) (a 1) (a 2) w₁ w₂ else 0) := by
  have e : braidWordRep c [((1 : Fin (3 - 1)), true), (0, true), (1, true)] =
      braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)]) 1 true ∘ₗ
        (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true)]) 0 true ∘ₗ
          braidGenerator c 1 true) := rfl
  rw [e]
  refine (matrixCoord_comp (c' :=braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)])
    (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)]) 1 true)
    (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true)]) 0 true ∘ₗ
      braidGenerator c 1 true) a z).trans ?_
  refine (sum_pi_three' (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)])
    (fun y => matrixCoord (RatFunc ℚ)
      (braidGenerator (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)]) 1 true) y z *
      matrixCoord (RatFunc ℚ) (c' := braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)])
        (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true)]) 0 true ∘ₗ
          braidGenerator c 1 true) a y) (c 2) (c 0) (c 1) rfl rfl rfl).trans ?_
  refine Finset.sum_congr rfl fun y₀ hy₀ => Finset.sum_congr rfl fun y₁ hy₁ =>
    Finset.sum_congr rfl fun y₂ hy₂ => ?_
  rw [Finset.mem_range] at hy₀ hy₁ hy₂
  have hz' : ∀ j, z j < (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)] ∘
      strandSwap (1 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hz 0, hz 1, hz 2]
  have hy' : ∀ j, ![y₀, y₁, y₂] j < (braidWordColoring c [((1 : Fin (3 - 1)), true)] ∘
      strandSwap (0 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hy₀, hy₁, hy₂]
  refine congrArg₂ (· * ·) ((matrixCoord_gen_one
    (braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true)]) ![y₀, y₁, y₂] z true
    (vec_lt hy₀ hy₁ hy₂) hz').trans rfl) ?_
  refine (matrixCoord_comp (c' :=braidWordColoring c [((1 : Fin (3 - 1)), true)])
    (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true)]) 0 true)
    (braidGenerator c 1 true) a ![y₀, y₁, y₂]).trans ?_
  refine (sum_pi_three' (braidWordColoring c [((1 : Fin (3 - 1)), true)])
    (fun w => matrixCoord (RatFunc ℚ)
      (braidGenerator (braidWordColoring c [((1 : Fin (3 - 1)), true)]) 0 true) w
        ![y₀, y₁, y₂] * matrixCoord (RatFunc ℚ) (braidGenerator c 1 true) a w)
    (c 0) (c 2) (c 1) rfl rfl rfl).trans ?_
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr rfl
    fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
  rw [Finset.mem_range] at hw₀ hw₁ hw₂
  have hw' : ∀ j, ![w₀, w₁, w₂] j < (c ∘ strandSwap (1 : Fin (3 - 1))) j := by
    intro j
    fin_cases j
    exacts [hw₀, hw₁, hw₂]
  rw [matrixCoord_gen_zero (braidWordColoring c [((1 : Fin (3 - 1)), true)]) ![w₀, w₁, w₂]
    ![y₀, y₁, y₂] true (vec_lt hw₀ hw₁ hw₂) hy', matrixCoord_gen_one c a ![w₀, w₁, w₂] true ha hw']
  rfl

theorem matrixCoord_right (c a z : Fin 3 → ℕ) (ha : ∀ j, a j < c j)
    (hz : ∀ j, z j < ![c 2, c 1, c 0] j) :
    matrixCoord (RatFunc ℚ)
        (braidWordRep c [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) a z =
      ybRight (c 0) (c 1) (c 2) (a 0) (a 1) (a 2) (z 0) (z 1) (z 2) := by
  rw [matrixCoord_right_eq_six c a z ha hz, six_collapse_right (c 0) (c 1) (c 2) (a 0) (z 0)
    (ha 0) (hz 0)]
  rfl

theorem braidWordColoring_left (c : Fin 3 → ℕ) :
    braidWordColoring c [((0 : Fin (3 - 1)), true), (1, true), (0, true)] = ![c 2, c 1, c 0] := by
  funext j
  fin_cases j <;> rfl

theorem braidWordColoring_right (c : Fin 3 → ℕ) :
    braidWordColoring c [((1 : Fin (3 - 1)), true), (0, true), (1, true)] = ![c 2, c 1, c 0] := by
  funext j
  fin_cases j <;> rfl

theorem matrixCoord_eq_zero_of_not_lt {c c' : Fin 3 → ℕ}
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c')
    (hc' : c' = ![c 2, c 1, c 0]) {a z : Fin 3 → ℕ}
    (h : ¬ ((∀ j, a j < c j) ∧ ∀ j, z j < ![c 2, c 1, c 0] j)) :
    matrixCoord (RatFunc ℚ) A a z = 0 := by
  unfold matrixCoord
  rw [dif_neg]
  rintro ⟨h₁, h₂⟩
  exact h ⟨h₁, fun j => hc' ▸ h₂ j⟩

theorem yangBaxter_of_identity (H : YBSumIdentity) : SlTwoBraidRep.YangBaxterStatement := by
  intro c
  funext a z
  by_cases hin : (∀ j, a j < c j) ∧ ∀ j, z j < ![c 2, c 1, c 0] j
  · calc _ = ybLeft (c 0) (c 1) (c 2) (a 0) (a 1) (a 2) (z 0) (z 1) (z 2) :=
          matrixCoord_left c a z hin.1 hin.2
      _ = ybRight (c 0) (c 1) (c 2) (a 0) (a 1) (a 2) (z 0) (z 1) (z 2) :=
          ybLeft_eq_ybRight_of_identity H (hin.1 0) (hin.1 1) (hin.1 2) (hin.2 0) (hin.2 1)
            (hin.2 2)
      _ = _ := (matrixCoord_right c a z hin.1 hin.2).symm
  · exact (matrixCoord_eq_zero_of_not_lt _ (braidWordColoring_left c) hin).trans
      (matrixCoord_eq_zero_of_not_lt _ (braidWordColoring_right c) hin).symm

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def qFact (m : ℤ) : RatFunc ℚ := qFalling m m

theorem qFact_of_neg {m : ℤ} (hm : m < 0) : qFact m = 0 := QBinomial.qFalling_of_neg hm

theorem qFact_ne_zero {m : ℤ} (hm : 0 ≤ m) : qFact m ≠ 0 := QBinomial.qFalling_self_ne_zero hm

theorem fPlus_eq_fact {n₁ n₂ a b : ℤ} (k : ℤ) (hb : 0 ≤ b) (ha : a < n₁) :
    fPlus n₁ n₂ a b k = (-1) ^ k * RatFunc.X ^ (-((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b) +
      k * (k - 1))) * (qFact (b + k) * qFact (n₁ - 1 + k - a) /
        (qFact b * qFact k * qFact (n₁ - 1 - a))) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [fPlus_eq_zero_of_neg hk, qFact_of_neg hk]
    simp
  have h1 := qFact_ne_zero hb
  have h2 := qFact_ne_zero hk
  have h3 := qFact_ne_zero (show 0 ≤ n₁ - 1 - a by omega)
  have hs := QBinomial.qFalling_self_split (n := n₁ - 1 + k - a) hk (by omega)
  have e : n₁ - 1 + k - a - k = n₁ - 1 - a := by ring
  rw [e] at hs
  have hq : qFalling (n₁ - 1 + k - a) k = qFact (n₁ - 1 + k - a) / qFact (n₁ - 1 - a) := by
    rw [qFact, qFact, hs, mul_div_assoc, div_self (show qFalling (n₁ - 1 - a) (n₁ - 1 - a) ≠ 0
      from h3), mul_one]
  have hB := QBinomial.qBinom_eq_div (n := b + k) hk (by omega)
  have e2 : b + k - k = b := by ring
  rw [e2] at hB
  rw [fPlus, hq, hB]
  simp only [qFact]
  field_simp

end SlTwoYangBaxter
