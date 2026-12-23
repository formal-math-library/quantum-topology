import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Simplex
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SineJet
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.CellSum

/-!
# The sum of a double twist knot over a simplex

The invariants of a double twist knot are a sum of derivatives over the colours of two bands and an
index.  Here the sum over the index is replaced by a sum of positive weights, so that the terms are
mixed derivatives of `simplexTerm` at the lattice points of a simplex.  The lattice points outside
of the simplex leave a small rest.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.simplexCells`: the cells of the lattice in the simplex.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.sum_bandSum_mul_eq`: the exact sum.
-/

noncomputable section

open Complex Finset
open WRT.FigureEightAsymptotics (factorExponent)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots LatticeSaddle VolumeConjecture.Expansion

variable {n : ℕ}

/-- The factor of the colour of a band. -/
def gaussTerm (N : ℕ) (r : ℤ) (u : ℂ) : ℂ :=
  sin (2 * π * u) * cexp (π * I * N * (r * (u - 1 / 2) ^ 2))

/-- The jet of the product of sines in the term of a band. -/
theorem hasJet_bracketProduct (a i : ℕ) (α β : ℂ) : HasJet (fun x y => (-1) ^ i *
    ∏ m ∈ range i, 4 * sin (π * (a + (m + 1)) / (n + 1) + α * x + β * y) *
      sin (π * (a - m) / (n + 1) + α * x + β * y))
    (bracketProduct (rootPhase (n + 1)) (rootPhase (n + 1) ^ (a : ℤ) * phase (.ofAdd (0, α, β)))
      i) := by
  have h1 : ∀ m : ℤ, HasJet (fun x y => 2 * I * sin (π * (a + m) / (n + 1) + α * x + β * y))
      (bracket (rootPhase (n + 1) ^ (a : ℤ) * phase (.ofAdd (0, α, β)) *
        rootPhase (n + 1) ^ m)) := fun m => by
    have h := hasJet_bracket (π * (a + m : ℤ) / (n + 1 : ℕ) + 0) α β
    rw [← rootPhase_zpow_mul, zpow_add, mul_right_comm] at h
    simpa using h
  have h2 := HasJet.prod (t := range i) fun m _ => (h1 (m + 1)).mul (h1 (-m))
  rw [bracketProduct]
  simp only [zpow_neg, zpow_natCast, ← Nat.cast_add_one] at h2 ⊢
  refine h2.congr (.of_forall fun x => .of_eq (funext fun y => ?_))
  rw [← card_range i, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun m _ => ?_
  push_cast
  rw [← sub_eq_add_neg]
  linear_combination (-4 * sin (π * (a + (m + 1)) / (n + 1) + α * x + β * y) *
    sin (π * (a - m) / (n + 1) + α * x + β * y)) * I_sq

/-- The centre of an interval of length `1 / N`. -/
def colourPoint (n a : ℕ) : ℂ := (2 * a + 1) / (2 * (n + 1))

/-- The term of a band near a lattice colour is a Gaussian term times a product of sines. -/
theorem bandTerm_add_eq (n a i : ℕ) (r : ℤ) (x : ℂ) : bandTerm (n + 1) i r (a + (n + 1) * x) =
    2 * gaussTerm (n + 1) r (colourPoint n a + x) * ∏ m ∈ range i,
      4 * sin (π * (a + (m + 1)) / (n + 1) + π * x) * sin (π * (a - m) / (n + 1) + π * x) := by
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h1 : ∀ m ∈ range i, 4 * sin (π * (a + (n + 1) * x + (m + 1)) / (n + 1 : ℕ)) *
      sin (π * (a + (n + 1) * x - m) / (n + 1 : ℕ)) =
        4 * sin (π * (a + (m + 1)) / (n + 1) + π * x) * sin (π * (a - m) / (n + 1) + π * x) := by
    intro m _
    congr 3 <;> push_cast <;> field_simp <;> ring
  rw [bandTerm, prod_congr rfl h1, sineWeight, gaussTerm, colourPoint]
  have h2 : π * I * r * (a + (n + 1) * x - ((n + 1 : ℕ) - 1) / 2) ^ 2 / (n + 1 : ℕ) =
      π * I * (n + 1 : ℕ) * (r * ((2 * a + 1) / (2 * (n + 1)) + x - 1 / 2) ^ 2) := by
    push_cast
    field_simp
    ring
  have h3 : π * (2 * (a + (n + 1) * x) + 1) / (n + 1 : ℕ) =
      2 * π * ((2 * a + 1) / (2 * (n + 1)) + x) := by
    push_cast
    field_simp
    ring
  rw [h2, h3]
  ring

/-- The jet of the factors of the colours. -/
def gaussJet (n a b : ℕ) (k l : ℤ) : Jet :=
  linearJet (gaussTerm (n + 1) k) (colourPoint n a) 1 0 *
    linearJet (gaussTerm (n + 1) l) (colourPoint n b) 0 1

/-- The jet of a product of two Gaussian terms at a pair of lattice colours. -/
theorem hasJet_gaussJet (n a b : ℕ) (k l : ℤ) : HasJet (fun x y =>
    gaussTerm (n + 1) k (colourPoint n a + x) * gaussTerm (n + 1) l (colourPoint n b + y))
      (gaussJet n a b k l) := by
  have h : ∀ (r : ℤ) (u : ℂ), AnalyticAt ℂ (gaussTerm (n + 1) r) u := fun r u => by
    unfold gaussTerm
    fun_prop
  refine ((HasJet.comp_linear (h k _) 1 0).mul (.comp_linear (h l _) 0 1)).congr ?_
  simp

/-- The jet of a product of the terms of two bands at a pair of lattice colours. -/
theorem hasJet_bandTerm_mul (n a b i : ℕ) (k l : ℤ) : HasJet (fun x y =>
    bandTerm (n + 1) i k (a + (n + 1) * x) * bandTerm (n + 1) i l (b + (n + 1) * y) /
      (4 * sineProduct (n + 1) i ^ 4)) (gaussJet n a b k l *
        (bracketProduct (rootPhase (n + 1)) (rootPhase (n + 1) ^ (a : ℤ) * leftPhase) i *
          bracketProduct (rootPhase (n + 1)) (rootPhase (n + 1) ^ (b : ℤ) * rightPhase) i *
            invSineJet n i ^ 4)) := by
  have h := (hasJet_gaussJet n a b k l).mul (((hasJet_bracketProduct (n := n) a i π 0).mul
    (hasJet_bracketProduct (n := n) b i 0 π)).mul
      ((HasJet.const (I ^ i * sineProduct (n + 1) i)⁻¹).pow 4))
  refine h.congr (.of_forall fun x => .of_eq (funext fun y => ?_))
  have h1 : ((I ^ i * sineProduct (n + 1) i : ℂ)⁻¹) ^ 4 = (sineProduct (n + 1) i ^ 4 : ℂ)⁻¹ := by
    rw [inv_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, I_pow_four, one_pow, one_mul]
  have h2 : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [zero_mul, add_zero, bandTerm_add_eq, h1]
  generalize ∏ m ∈ range i, 4 * sin (π * (a + (m + 1)) / (n + 1) + π * x) *
    sin (π * (a - m) / (n + 1) + π * x) = P
  generalize ∏ m ∈ range i, 4 * sin (π * (b + (m + 1)) / (n + 1) + π * y) *
    sin (π * (b - m) / (n + 1) + π * y) = Q
  rw [div_eq_mul_inv, mul_inv]
  linear_combination -(gaussTerm (n + 1) k (colourPoint n a + x) *
    gaussTerm (n + 1) l (colourPoint n b + y) * P * Q * (sineProduct (n + 1) i ^ 4 : ℂ)⁻¹) * h2

/-- The terms of a band are odd about the middle colour. -/
theorem bandTerm_reflect {N : ℕ} (hN : N ≠ 0) (i : ℕ) (r : ℤ) (x : ℂ) :
    bandTerm N i r (N - 1 - x) = -bandTerm N i r x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 : ∀ y : ℂ, sin (π * (N - y) / N) = sin (π * y / N) := fun y => by
    rw [← sin_pi_sub]
    congr 1
    field_simp
    ring
  have h2 : ∀ m ∈ range i, 4 * sin (π * (N - 1 - x + (m + 1)) / N) * sin (π * (N - 1 - x - m) / N) =
      4 * sin (π * (x + (m + 1)) / N) * sin (π * (x - m) / N) := fun m _ => by
    rw [show (N - 1 - x + (m + 1) : ℂ) = N - (x - m) by ring, h1,
      show (N - 1 - x - m : ℂ) = N - (x + (m + 1)) by ring, h1]
    ring
  have h3 : sineWeight N (N - 1 - x) = -sineWeight N x := by
    rw [sineWeight, sineWeight, show π * (2 * (N - 1 - x) + 1) / N = 2 * π - π * (2 * x + 1) / N by
      field_simp
      ring, sin_two_pi_sub, mul_neg]
  rw [bandTerm, bandTerm, prod_congr rfl h2, h3,
    show (N - 1 - x - (N - 1) / 2 : ℂ) = -(x - (N - 1) / 2) by ring, neg_sq]
  ring

/-- The sum of the terms of a band over the lattice colours vanishes. -/
theorem sum_bandTerm {N : ℕ} (hN : N ≠ 0) (i : ℕ) (r : ℤ) :
    ∑ a ∈ range N, bandTerm N i r a = 0 := by
  have h := sum_range_reflect (fun a : ℕ => bandTerm N i r a) N
  rw [sum_congr rfl fun a ha => by
    rw [Nat.cast_sub (by have := mem_range.1 ha; omega), Nat.cast_sub (by omega), Nat.cast_one,
      bandTerm_reflect hN], sum_neg_distrib] at h
  exact self_eq_neg.1 h.symm

/-- The values of the jets of the summand add up to zero over all pairs of colours. -/
theorem sum_value_gaussJet_mul (n : ℕ) (k l : ℤ) : ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
    (gaussJet n a b k l * colourJet n a b).value = 0 := by
  have h : ∀ a b, (gaussJet n a b k l * colourJet n a b).value = ∑ i ∈ range (n + 1),
      bandTerm (n + 1) i k a * bandTerm (n + 1) i l b / (4 * sineProduct (n + 1) i ^ 4) := by
    intro a b
    rw [colourJet, productSum, mul_sum, Jet.value_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← (hasJet_bandTerm_mul n a b i k l).value]
    simp
  simp only [h]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp only [← sum_div, ← mul_sum, sum_bandTerm n.succ_ne_zero, mul_zero, zero_div, sum_const_zero]

/-- The sum over the index of two bands is the sum of the mixed derivatives over the pairs of
colours. -/
theorem sum_bandSum_mul_eq_mixed (n : ℕ) (k l : ℤ) :
    ∑ i ∈ range (n + 1), bandSum (n + 1) i k * bandSum (n + 1) i l / sineProduct (n + 1) i ^ 4 =
      4 / (n + 1) ^ 2 * ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
        (gaussJet n a b k l * colourJet n a b).mixed := by
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hd : ∀ (i : ℕ) (r : ℤ) (a : ℕ), HasDerivAt (fun x => bandTerm (n + 1) i r (a + (n + 1) * x))
      (deriv (bandTerm (n + 1) i r) a * (n + 1)) 0 := by
    intro i r a
    have h1 : HasDerivAt (fun x : ℂ => (a + (n + 1) * x : ℂ)) (n + 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (n + 1 : ℂ)).const_add (a : ℂ)
    exact HasDerivAt.comp (h₂ := bandTerm (n + 1) i r) 0 (by
      simpa using (differentiable_bandTerm (n + 1) i r a).hasDerivAt) h1
  have h : ∀ a b, (gaussJet n a b k l * colourJet n a b).mixed = ∑ i ∈ range (n + 1),
      (n + 1) ^ 2 * (deriv (bandTerm (n + 1) i k) a * deriv (bandTerm (n + 1) i l) b) /
        (4 * sineProduct (n + 1) i ^ 4) := by
    intro a b
    rw [colourJet, productSum, mul_sum, Jet.mixed_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← (hasJet_bandTerm_mul n a b i k l).deriv_deriv]
    simp only [(((hd i l b).const_mul _).div_const _).deriv]
    rw [(((hd i k a).mul_const _).div_const _).deriv]
    ring
  simp only [h]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_div, ← mul_sum, ← sum_mul, bandSum]
  field_simp

/-- The sum over the index of two bands, with the weights of the simplex in place of the colour
jets. -/
theorem sum_bandSum_mul_eq_weight (n : ℕ) (k l : ℤ) :
    ∑ i ∈ range (n + 1), bandSum (n + 1) i k * bandSum (n + 1) i l / sineProduct (n + 1) i ^ 4 =
      4 / (n + 1) ^ 5 * ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ s ∈ range (n + 1),
        (gaussJet n a b k l * (sineJet n s * edgeJet n (-π) 0 (s - a) * edgeJet n 0 (-π) (s - b) *
          edgeJet n π π (a + b - s)) ^ 2).mixed := by
  obtain ⟨c, hc⟩ := exists_weightJet_eq n
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h : ∀ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ s ∈ range (n + 1),
      (gaussJet n a b k l * (sineJet n s * edgeJet n (-π) 0 (s - a) * edgeJet n 0 (-π) (s - b) *
        edgeJet n π π (a + b - s)) ^ 2).mixed =
          ∑ b ∈ range (n + 1), ((n + 1) ^ 3 * (gaussJet n a b k l * colourJet n a b).mixed +
            c * (gaussJet n a b k l * colourJet n a b).value) := by
    intro a ha
    refine sum_congr rfl fun b hb => ?_
    rw [← Jet.mixed_sum, ← mul_sum, ← weightSum, ← weightJet,
      hc a (Nat.lt_succ_iff.1 (mem_range.1 ha)) b (Nat.lt_succ_iff.1 (mem_range.1 hb)),
      mul_left_comm]
    simp
  rw [sum_congr rfl h]
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_value_gaussJet_mul, sum_bandSum_mul_eq_mixed, mul_zero, add_zero, ← mul_assoc]
  congr 1
  field_simp

/-- The terms of the lattice points of the simplex. -/
theorem simplexTerm_add_eq {p q t : ℕ} (h : p + q + t ≤ n) (k l : ℤ) (x y : ℂ) :
    (n + 1) * simplexTerm (n + 1) k l ![colourPoint n (q + t) + x, colourPoint n (p + t) + y,
        colourPoint n (p + q + t)] =
      gaussTerm (n + 1) k (colourPoint n (q + t) + x) *
        gaussTerm (n + 1) l (colourPoint n (p + t) + y) * (sineProduct (n + 1) (p + q + t) *
          (cexp (factorExponent (2 * (n + 1)) (latticeAngle n p - π * x)) *
            cexp (factorExponent (2 * (n + 1)) (latticeAngle n q - π * y)) *
              cexp (factorExponent (2 * (n + 1)) (latticeAngle n t + π * (x + y))))) ^ 2 := by
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  have h1 := congrArg (· ^ 2) (exp_factorExponent_mul (n := n) (latticeAngle_mem h)
    (w' := latticeAngle n m) (by
      rw [latticeAngle, latticeAngle, hm]
      push_cast
      have : (p + q + t + m + 1 : ℂ) ≠ 0 := by
        rw [hm] at hn
        exact_mod_cast hn
      field_simp
      ring))
  have h2 : (sineProduct (n + 1) (p + q + t) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sineProduct_pos (by omega)).ne'
  simp only [mul_pow, one_pow, exp_latticeAngle_sq h] at h1
  have h3 : (n + 1) * cexp (factorExponent (2 * (n + 1)) (latticeAngle n m)) ^ 2 =
      sineProduct (n + 1) (p + q + t) ^ 2 := by
    field_simp at h1
    exact h1
  have hmC : (n : ℂ) = p + q + t + m := by exact_mod_cast hm
  have h4 : π * (colourPoint n (p + q + t) - (colourPoint n (q + t) + x) + 1 / (2 * (n + 1 : ℕ))) =
      latticeAngle n p - π * x := by
    rw [colourPoint, colourPoint, latticeAngle]
    push_cast
    field_simp
    ring
  have h5 : π * (colourPoint n (p + q + t) - (colourPoint n (p + t) + y) + 1 / (2 * (n + 1 : ℕ))) =
      latticeAngle n q - π * y := by
    rw [colourPoint, colourPoint, latticeAngle]
    push_cast
    field_simp
    ring
  have h6 : π * (colourPoint n (q + t) + x + (colourPoint n (p + t) + y) -
      colourPoint n (p + q + t) + 0) = latticeAngle n t + π * (x + y) := by
    rw [colourPoint, colourPoint, colourPoint, latticeAngle]
    push_cast
    field_simp
    ring
  have h7 : π * (1 - colourPoint n (p + q + t) + 0) = latticeAngle n m := by
    rw [colourPoint, latticeAngle]
    push_cast
    field_simp
    rw [hmC]
    ring
  simp only [simplexTerm, gaussTerm, corner, cornerOffset, Fin.prod_univ_four, Matrix.cons_val,
    mul_add (π * I * _), exp_add, h4, h5, h6, h7]
  linear_combination (sin (2 * π * (colourPoint n (q + t) + x)) *
    sin (2 * π * (colourPoint n (p + t) + y)) *
    cexp (π * I * (n + 1 : ℕ) * (k * (colourPoint n (q + t) + x - 1 / 2) ^ 2)) *
    cexp (π * I * (n + 1 : ℕ) * (l * (colourPoint n (p + t) + y - 1 / 2) ^ 2)) *
    (cexp (factorExponent (2 * (n + 1)) (latticeAngle n p - π * x)) *
      cexp (factorExponent (2 * (n + 1)) (latticeAngle n q - π * y)) *
        cexp (factorExponent (2 * (n + 1)) (latticeAngle n t + π * (x + y)))) ^ 2) * h3

/-- At the points of the simplex the mixed part of the jet is a mixed derivative of the term of the
simplex. -/
theorem mixed_gaussJet_mul_weight {p q t : ℕ} (h : p + q + t ≤ n) (k l : ℤ) :
    (gaussJet n (q + t) (p + t) k l * (sineJet n (p + q + t) * edgeJet n (-π) 0 p *
        edgeJet n 0 (-π) q * edgeJet n π π t) ^ 2).mixed =
      (n + 1) * deriv (fun u => deriv (fun v => simplexTerm (n + 1) k l
        ![u, v, colourPoint n (p + q + t)]) (colourPoint n (p + t))) (colourPoint n (q + t)) := by
  rw [← ((hasJet_gaussJet n (q + t) (p + t) k l).mul (hasJet_weight h)).deriv_deriv]
  simp only [← simplexTerm_add_eq h, deriv_const_mul_field]
  have h1 : ∀ u : ℂ, deriv (fun y => simplexTerm (n + 1) k l
      ![u, colourPoint n (p + t) + y, colourPoint n (p + q + t)]) 0 =
        deriv (fun v => simplexTerm (n + 1) k l ![u, v, colourPoint n (p + q + t)])
          (colourPoint n (p + t)) := fun u => by
    rw [deriv_comp_const_add (f := fun v => simplexTerm (n + 1) k l
      ![u, v, colourPoint n (p + q + t)]), add_zero]
  simp only [h1]
  rw [deriv_comp_const_add (f := fun u => deriv (fun v => simplexTerm (n + 1) k l
      ![u, v, colourPoint n (p + q + t)]) (colourPoint n (p + t))), add_zero]

/-- The terms of the lattice points outside the simplex. -/
theorem mixed_gaussJet_mul_outer {a b r : ℕ} (h : a + b + r + 1 ≤ n) (k l : ℤ) :
    (gaussJet n a b k l * (sineJet n (a + b + r + 1) * edgeJet n (-π) 0 (b + r + 1 : ℕ) *
        edgeJet n 0 (-π) (a + r + 1 : ℕ) * edgeJet n π π (-(r + 1 : ℕ))) ^ 2).mixed =
      gaussTerm (n + 1) k (colourPoint n a) * gaussTerm (n + 1) l (colourPoint n b) *
        (8 * π ^ 2 * (n + 1) ^ 3 * (sineProduct (n + 1) (a + b + r + 1) * sineProduct (n + 1) r /
          (sineProduct (n + 1) (b + r + 1) * sineProduct (n + 1) (a + r + 1))) ^ 2) := by
  have h1 := (hasJet_gaussJet n a b k l).value
  rw [add_zero, add_zero] at h1
  have h2 : ∀ (g X : Jet) (c : ℂ), (g * (X ^ 2 * Jet.of 0 0 0 c)).mixed =
      g.value * (X.value ^ 2 * c) := fun g X c => by simp [sq]
  have h3 : ((-1 : ℂ) ^ (a + b + r + 1) * ((-1) ^ (b + r + 1) * ((-1) ^ (a + r + 1) *
      (-1) ^ (r + 1)))) = 1 := by
    simp only [← pow_add]
    exact Even.neg_one_pow ⟨a + b + 2 * r + 2, by ring⟩
  rw [mul_pow, edgeJet_neg_sq (by omega), h2, ← h1, Jet.value_mul, Jet.value_mul, mul_pow, mul_pow,
    value_edgeJet_sq (by omega), value_edgeJet_sq (by omega), sineJet, Jet.value_of, mul_pow,
    ← pow_mul, mul_comm (a + b + r + 1) 2, pow_mul, I_sq]
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  linear_combination (gaussTerm (n + 1) k (colourPoint n a) *
    gaussTerm (n + 1) l (colourPoint n b) * (8 * π ^ 2 * (n + 1) ^ 3 *
      (sineProduct (n + 1) (a + b + r + 1) ^ 2 * sineProduct (n + 1) r ^ 2 *
        ((sineProduct (n + 1) (b + r + 1) ^ 2)⁻¹ * (sineProduct (n + 1) (a + r + 1) ^ 2)⁻¹)))) * h3

/-- The cells of the lattice in the simplex. -/
def simplexCells (N : ℕ) : Finset (Fin 3 → ℤ) :=
  ((range N ×ˢ range N ×ˢ range N).filter fun κ => κ.1 ≤ κ.2.2 ∧ κ.2.1 ≤ κ.2.2 ∧
    κ.2.2 ≤ κ.1 + κ.2.1).image fun κ => ![(κ.1 : ℤ), κ.2.1, κ.2.2]

/-- A sum over the cells of the simplex, written as a sum over three indices. -/
theorem sum_simplexCells (N : ℕ) (f : (Fin 3 → ℤ) → ℂ) : ∑ κ ∈ simplexCells N, f κ =
    ∑ a ∈ range N, ∑ b ∈ range N, ∑ s ∈ range N,
      if a ≤ s ∧ b ≤ s ∧ s ≤ a + b then f ![a, b, s] else 0 := by
  rw [simplexCells, sum_image, sum_filter, sum_product]
  · simp only [sum_product]
  · rintro ⟨a, b, s⟩ - ⟨a', b', s'⟩ - h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val, Nat.cast_inj] at h0 h1 h2
    rw [h0, h1, h2]

/-- The centre of a cell of the simplex, as a point of the complex space. -/
theorem complexPoint_cellCenter (n a b s : ℕ) : complexPoint (cellCenter (n + 1) ![a, b, s]) 0 =
    ![colourPoint n a, colourPoint n b, colourPoint n s] := by
  funext i
  fin_cases i <;> simp [complexPoint, cellCenter, colourPoint]

/-- **The sum of a double twist knot over the lattice points of a simplex.** -/
theorem sum_bandSum_mul_eq (n : ℕ) (k l : ℤ) :
    ∑ i ∈ range (n + 1), bandSum (n + 1) i k * bandSum (n + 1) i l / sineProduct (n + 1) i ^ 4 =
      4 / (n + 1) ^ 4 * ∑ κ ∈ simplexCells (n + 1),
        mixedDeriv (simplexTerm (n + 1) k l) (complexPoint (cellCenter (n + 1) κ) 0) +
      4 / (n + 1) ^ 2 * ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ s ∈ range (n + 1),
        if a + b < s then gaussTerm (n + 1) k (colourPoint n a) *
          gaussTerm (n + 1) l (colourPoint n b) * (8 * π ^ 2 *
            (sineProduct (n + 1) s * sineProduct (n + 1) (s - a - b - 1) /
              (sineProduct (n + 1) (s - a) * sineProduct (n + 1) (s - b))) ^ 2) else 0 := by
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [sum_bandSum_mul_eq_weight, sum_simplexCells, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at ha hb hs
  rcases lt_or_ge (a + b) s with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, s = a + b + r + 1 := ⟨s - a - b - 1, by omega⟩
    have h1 := mixed_gaussJet_mul_outer (n := n) (a := a) (b := b) (r := r) (by omega) k l
    rw [if_neg (by omega), if_pos h, show ((a + b + r + 1 : ℕ) : ℤ) - a = (b + r + 1 : ℕ) by
      push_cast; ring, show ((a + b + r + 1 : ℕ) : ℤ) - b = (a + r + 1 : ℕ) by push_cast; ring,
      show (a + b - (a + b + r + 1 : ℕ) : ℤ) = -(r + 1 : ℕ) by push_cast; ring, h1,
      show a + b + r + 1 - a - b - 1 = r by omega, show a + b + r + 1 - a = b + r + 1 by omega,
      show a + b + r + 1 - b = a + r + 1 by omega]
    field_simp
    ring
  rw [if_neg h.not_gt]
  by_cases h1 : a ≤ s ∧ b ≤ s
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1.1
    obtain ⟨t, rfl⟩ : ∃ t, b = p + t := ⟨b - p, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, a = q + t := ⟨a - t, by omega⟩
    have h2 := mixed_gaussJet_mul_weight (n := n) (p := p) (q := q) (t := t) (by omega) k l
    rw [show q + t + p = p + q + t by ring, if_pos (by omega), complexPoint_cellCenter, mixedDeriv,
      show ((p + q + t : ℕ) : ℤ) - (q + t : ℕ) = p by push_cast; ring,
      show ((p + q + t : ℕ) : ℤ) - (p + t : ℕ) = q by push_cast; ring,
      show ((q + t : ℕ) : ℤ) + (p + t : ℕ) - (p + q + t : ℕ) = t by push_cast; ring, h2]
    simp only [Matrix.cons_val]
    field_simp
    ring
  · have h2 : (edgeJet n (-π) 0 (s - a) * edgeJet n 0 (-π) (s - b)) ^ 2 = 0 := by
      rw [mul_pow]
      rcases not_and_or.1 h1 with h1 | h1
      · rw [(isInverseProduct_edgeJet n (-π) 0).sq_eq_zero
          (by rw [bracket_phase_sq, mul_zero, Jet.zero_eq]) (by omega), zero_mul]
      · rw [(isInverseProduct_edgeJet n 0 (-π)).sq_eq_zero
          (by rw [bracket_phase_sq, mul_zero, zero_mul, Jet.zero_eq]) (by omega), mul_zero]
    rw [if_neg (by omega), mul_assoc (sineJet n s), mul_pow, mul_pow, h2, mul_zero, zero_mul,
      mul_zero, Jet.zero_eq, Jet.mixed_of]
    simp

end KashaevVolumeConjecture.DoubleTwist

end
