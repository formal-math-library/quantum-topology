import Canon.Topology.Knot.ColoredJones.Multisum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open QuantumSlTwo GeometricBraid

namespace QuantumSlTwo.MultisumSanity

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

/-- `[n choose 0] = 1`. -/
@[simp] theorem qBinom_zero_right (n : ℤ) : qBinom n 0 = 1 := by simp [qBinom, qFalling]

/-- `[1 choose 1] = 1`, using `{1} ≠ 0`. -/
@[simp] theorem qBinom_one_one : qBinom 1 1 = 1 := by
  have h := qBracket_ne_zero 1 one_pos
  simp only [Nat.cast_one] at h
  simp [qBinom, qFalling, div_self h]

/-- `f₊(n₁, n₂; a, b, 0) = v^{-(n₁-1-2a)(n₂-1-2b)/2}`. -/
theorem fPlus_zero (n₁ n₂ a b : ℤ) :
    fPlus n₁ n₂ a b 0 = 𝕏 ^ (-((n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b))) := by
  simp [fPlus, qFalling]

/-- `f₋(2, 2; 0, 0, 0) = v^{1/2}`. -/
theorem fMinus_two_two_zero : fMinus 2 2 0 0 0 = 𝕏 := by
  simp [fMinus, qFalling]

/-- `f₋(2, 2; 0, 1, 1) = v^{-1/2}(v - v⁻¹)`. -/
theorem fMinus_two_two_zero_one_one : fMinus 2 2 0 1 1 = 𝕏⁻¹ * (𝕏 ^ 2 - 𝕏⁻¹ ^ 2) := by
  simp [fMinus, qFalling, qBracket]

/-- The braid `σ₁` on two strands closes to a knot. -/
theorem sameCycle_sigma_one (j : Fin 2) :
    Equiv.Perm.SameCycle (ofWord (n := 2) [((0 : Fin 1), true)]).perm 0 j := by
  have hp : (ofWord (n := 2) [((0 : Fin 1), true)]).perm = Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  rw [hp]
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- The braid `σ₁⁻¹` on two strands closes to a knot. -/
theorem sameCycle_sigma_one_inv (j : Fin 2) :
    Equiv.Perm.SameCycle (ofWord (n := 2) [((0 : Fin 1), false)]).perm 0 j := by
  have hp : (ofWord (n := 2) [((0 : Fin 1), false)]).perm = Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  rw [hp]
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- The braid `σ₁³` on two strands closes to a knot (the trefoil). -/
theorem sameCycle_sigma_one_cubed (j : Fin 2) :
    Equiv.Perm.SameCycle
      (ofWord (n := 2) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]).perm
      0 j := by
  have hp : (ofWord (n := 2) [((0 : Fin 1), true), ((0 : Fin 1), true),
      ((0 : Fin 1), true)]).perm = Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  rw [hp]
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- The figure-eight braid `σ₁σ₂⁻¹σ₁σ₂⁻¹` on three strands closes to a knot. -/
theorem sameCycle_figureEight (j : Fin 3) :
    Equiv.Perm.SameCycle (ofWord (n := 3) [((0 : Fin 2), true), ((1 : Fin 2), false),
      ((0 : Fin 2), true), ((1 : Fin 2), false)]).perm 0 j := by
  have hp : (ofWord (n := 3) [((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true),
      ((1 : Fin 2), false)]).perm = Equiv.swap 0 2 * Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  have h01 : Equiv.Perm.SameCycle (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) 0 1 :=
    ⟨1, by rw [zpow_one]; rfl⟩
  have h12 : Equiv.Perm.SameCycle (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) 1 2 :=
    ⟨1, by rw [zpow_one]; rfl⟩
  rw [hp]
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact h01
  · exact h01.trans h12

/-- The trivial one-strand braid closes to a knot. -/
theorem sameCycle_nil_one (j : Fin 1) : Equiv.Perm.SameCycle (ofWord (n := 1) []).perm 0 j :=
  Subsingleton.elim 0 j ▸ Equiv.Perm.SameCycle.refl _ _

/-- Climbing a word whose angles all vanish keeps the zero labelling. -/
theorem climbLabels_zero_of_angles {m : ℕ} (d : List ((Fin (m - 1) × Bool) × ℤ))
    (hd : ∀ x ∈ d, x.2 = 0) : climbLabels d 0 = 0 := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    rw [climbLabels_cons, ih fun y hy => hd y (List.mem_cons_of_mem _ hy),
      hd x List.mem_cons_self]
    funext p
    simp [crossingLabels]

/-- Test (Figure 1): on the long trefoil of `σ₁³` colored `k = (0, 5, 0)` every part-arc is
labelled `0` or `5`: `b = (0, 5)`, `x = (5, 5, 0)`, `y = (0, 0, 5)`.
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels-sanity-1. -/
theorem partArcLabels_trefoil :
    (topPartArcLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] 0 = 0 ∧
      topPartArcLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] 1 = 5) ∧
    (leftIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (0 : Fin 3) = 5 ∧
      leftIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (1 : Fin 3) = 5 ∧
      leftIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (2 : Fin 3) = 0) ∧
    (rightIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (0 : Fin 3) = 0 ∧
      rightIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (1 : Fin 3) = 0 ∧
      rightIncomingLabel (m := 1) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]
        sameCycle_sigma_one_cubed ![0, 5, 0] (2 : Fin 3) = 5) := by
  decide

/-- Characterisation (Lemma 3.6, instance): on the long figure-eight knot of `σ₁σ₂⁻¹σ₁σ₂⁻¹`
colored `k = (1, 2, 3, 4)` the incoming labels `(0, -3, -1)` equal the top labels `b` (closure
consistency, lower-left label `0`), with `x = (-2, -3, 0, -3)` and `y = (-1, 1, -5, -1)`.
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels-sanity-2. -/
theorem partArcLabels_figureEight :
    let w : List (Fin 2 × Bool) :=
      [((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
    (incomingPartArcLabels (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 0 = 0 ∧
      incomingPartArcLabels (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 1 = -3 ∧
      incomingPartArcLabels (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 2 = -1) ∧
    (topPartArcLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 0 = 0 ∧
      topPartArcLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 1 = -3 ∧
      topPartArcLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] 2 = -1) ∧
    (leftIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (0 : Fin 4) = -2 ∧
      leftIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (1 : Fin 4) = -3 ∧
      leftIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (2 : Fin 4) = 0 ∧
      leftIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (3 : Fin 4) = -3) ∧
    (rightIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (0 : Fin 4) = -1 ∧
      rightIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (1 : Fin 4) = 1 ∧
      rightIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (2 : Fin 4) = -5 ∧
      rightIncomingLabel (m := 2) w sameCycle_figureEight ![1, 2, 3, 4] (3 : Fin 4) = -1) := by
  decide

/-- Degenerate (Lemma 3.6 normalisation and the zero coloring): for every word whose closure is a
knot, the lower-left incoming part-arc is labelled `0` under every coloring, and under the zero
coloring `k = 0` every incoming, top, left and right label is `0` (the walk only permutes zeros).
Catalogue: qt-not-notation-b-i-k-x-j-k-y-j-k-for-part-arc-labels-sanity-3. -/
theorem partArcLabels_zero {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (h : ∀ j, Equiv.Perm.SameCycle (ofWord w).perm 0 j) :
    (∀ k : LongKnotColoring w h, incomingPartArcLabels w h k 0 = 0) ∧
    incomingPartArcLabels w h (fun _ => 0) = 0 ∧
    (∀ i, topPartArcLabel w h (fun _ => 0) i = 0) ∧
    (∀ j, leftIncomingLabel w h (fun _ => 0) j = 0 ∧
      rightIncomingLabel w h (fun _ => 0) j = 0) := by
  have ha : ∀ x ∈ angledWord w (fun _ => 0), x.2 = 0 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  have hc : climbLabels (angledWord w (fun _ => 0)) 0 = 0 := climbLabels_zero_of_angles _ ha
  have hi : incomingPartArcLabels w h (fun _ => 0) = 0 := by
    unfold incomingPartArcLabels
    exact Function.iterate_fixed (by rw [hc]; simp) _
  have hd : ∀ j : Fin w.length,
      climbLabels ((angledWord w (fun _ => 0)).drop (j + 1)) 0 = 0 :=
    fun j => climbLabels_zero_of_angles _ fun x hx => ha x (List.mem_of_mem_drop hx)
  refine ⟨fun k => ?_, hi, fun i => ?_, fun j => ⟨?_, ?_⟩⟩
  · unfold incomingPartArcLabels
    rw [Function.iterate_succ_apply']
    simp
  · rw [topPartArcLabel, hi, hc]; rfl
  · rw [leftIncomingLabel, hi, hd]; rfl
  · rw [rightIncomingLabel, hi, hd]; rfl

/-- Degenerate: the trivial long knot (empty word on one strand) has `F_w(n, k) = 1`: no crossing
and no closed strand, so no `K⁻¹` weight (the broken strand carries none).
Catalogue: qt-con-the-summand-f-w-n-k-sanity-1. -/
theorem multisumSummand_nil (n : ℕ) (k : Fin 0 → ℕ) :
    multisumSummand (m := 0) [] sameCycle_nil_one n k = 1 := by
  rw [multisumSummand, Fin.prod_univ_zero, one_mul]
  exact Fin.prod_univ_zero _

/-- For the long knot of `σ₁⁻¹` (the `-1`-framed long unknot) at color `2`,
`∑_k F_w(2, k) = F_w(2, 0) + F_w(2, 1) = v^{3/2}`, the framing factor `v^{(n²-1)/2}`, and
`F_w(2, k) = 0` for `k = 2`.
Catalogue: qt-con-the-summand-f-w-n-k-sanity-2. -/
theorem multisumSummand_sigma_one_inv_two :
    multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![0] +
        multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![1] = 𝕏 ^ 3 ∧
      multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![2] = 0 := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have e0 : multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![0] =
      𝕏 ^ (2 * (2 * (0 : ℤ) + 1 - ((2 : ℕ) : ℤ))) * fMinus 2 2 0 0 0 := by
    rw [multisumSummand, Fin.prod_univ_one]
    erw [Fin.prod_univ_one]
    rfl
  have e1 : multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![1] =
      𝕏 ^ (2 * (2 * (1 : ℤ) + 1 - ((2 : ℕ) : ℤ))) * fMinus 2 2 0 1 1 := by
    rw [multisumSummand, Fin.prod_univ_one]
    erw [Fin.prod_univ_one]
    rfl
  have e2 : multisumSummand (m := 1) [((0 : Fin 1), false)] sameCycle_sigma_one_inv 2 ![2] =
      𝕏 ^ (2 * (2 * (2 : ℤ) + 1 - ((2 : ℕ) : ℤ))) * fMinus 2 2 0 2 2 := by
    rw [multisumSummand, Fin.prod_univ_one]
    erw [Fin.prod_univ_one]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e0, e1, fMinus_two_two_zero, fMinus_two_two_zero_one_one]
    norm_num
    field_simp
    ring
  · rw [e2]
    simp [fMinus, qFalling, qBracket, Finset.prod_range_succ]

/-- For the long knot of `σ₁` (the `+1`-framed long unknot) at every color `n`,
`F_w(n, 0) = v^{-(n²-1)/2}` (the framing factor) and `F_w(n, 1) = 0`.
Catalogue: qt-con-the-summand-f-w-n-k-sanity-3. -/
theorem multisumSummand_sigma_one (n : ℕ) :
    multisumSummand (m := 1) [((0 : Fin 1), true)] sameCycle_sigma_one n ![0] =
        𝕏 ^ (-((n : ℤ) ^ 2 - 1)) ∧
      multisumSummand (m := 1) [((0 : Fin 1), true)] sameCycle_sigma_one n ![1] = 0 := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have e0 : multisumSummand (m := 1) [((0 : Fin 1), true)] sameCycle_sigma_one n ![0] =
      𝕏 ^ (2 * (2 * (0 : ℤ) + 1 - (n : ℤ))) * fPlus n n 0 0 0 := by
    rw [multisumSummand, Fin.prod_univ_one]
    erw [Fin.prod_univ_one]
    rfl
  have e1 : multisumSummand (m := 1) [((0 : Fin 1), true)] sameCycle_sigma_one n ![1] =
      𝕏 ^ (2 * (2 * (-1 : ℤ) + 1 - (n : ℤ))) * fPlus n n 0 (-1) 1 := by
    rw [multisumSummand, Fin.prod_univ_one]
    erw [Fin.prod_univ_one]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e0, fPlus_zero, ← zpow_add₀ hX]
    congr 1
    ring
  · rw [e1]
    simp [fPlus, qBinom, qFalling, qBracket]

/-- Degenerate (decided): `S(n, 0) = 0`, from `{·}_{-1} = 0`; Habiro's sum starts at `k = 1`.
Catalogue: qt-def-the-cyclotomic-basis-function-s-n-k-sanity-1. -/
theorem cyclotomicBasis_zero_right (n : ℕ) : cyclotomicBasis n 0 = 0 := by
  simp [cyclotomicBasis, qFalling]

/-- `S(2, 1) = {2} / {1} = [2] = v + v⁻¹`.
Catalogue: qt-def-the-cyclotomic-basis-function-s-n-k-sanity-2. -/
theorem cyclotomicBasis_two_one : cyclotomicBasis 2 1 = 𝕏 ^ 2 + 𝕏⁻¹ ^ 2 := by
  have hX : 𝕏 ≠ 0 := RatFunc.X_ne_zero
  have h1 : qBracket 1 ≠ 0 := by simpa using qBracket_ne_zero 1 one_pos
  rw [cyclotomicBasis, div_eq_iff h1]
  simp [qFalling, qBracket]
  field_simp
  ring

/-- Characterisation (upper triangularity): `S(n, k) = 0` for `k > n`, the factor `{0}` lying in
`∏_{i=n-k+1}^{n+k-1} {i}`; so `J_K(n) = ∑_{k=1}^{n} C_K(k) S(n, k)` is a finite sum.
Catalogue: qt-def-the-cyclotomic-basis-function-s-n-k-sanity-3. -/
theorem cyclotomicBasis_eq_zero_of_lt {n k : ℕ} (h : n < k) : cyclotomicBasis n k = 0 := by
  rw [cyclotomicBasis, qFalling, if_pos (by omega),
    Finset.prod_eq_zero (i := n + k - 1) (by rw [Finset.mem_range]; omega), zero_div]
  show qBracket ((n : ℤ) + k - 1 - ((n + k - 1 : ℕ) : ℤ)) = 0
  rw [show ((n : ℤ) + k - 1 - ((n + k - 1 : ℕ) : ℤ)) = 0 by omega]
  simp [qBracket]

end QuantumSlTwo.MultisumSanity
