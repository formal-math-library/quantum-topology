import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Jet
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.WeightIdentity
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.Road.TetrahedronWeight
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SineFactor

/-!
# The weights of a double twist knot in perturbed colours

The two sums of `DoubleTwist.productSum_mul_weightSum` at the root of unity `exp (π i / N)`, with
colours that are perturbed by the two variables.  The inverse products of sines are interpolated by
the exponential of `factorExponent (2 N)`.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.phase`: the exponentials of linear forms.
* `KashaevVolumeConjecture.DoubleTwist.edgeJet`: the interpolated inverse products of sines.
* `KashaevVolumeConjecture.DoubleTwist.colourJet`: the sum over the index of the products of bands.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_weightJet_eq`: this sum is a sum of weights, up to a
  factor with a constant mixed derivative.
-/

noncomputable section

open Complex Finset Filter Topology
open WRT.FigureEightAsymptotics (factorExponent)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

/-- The exponential of `I (c + α x + β y)`. -/
def phase : Multiplicative (ℂ × ℂ × ℂ) →* Jetˣ := MonoidHom.toHomUnits
  { toFun := fun p => linearJet (fun w => cexp (I * w)) p.toAdd.1 p.toAdd.2.1 p.toAdd.2.2
    map_one' := by
      refine HasJet.unique (.comp_linear (by fun_prop) _ _) ((HasJet.const 1).congr ?_)
      simp
    map_mul' := fun p q => by
      refine HasJet.unique (.comp_linear (by fun_prop) _ _)
        (((HasJet.comp_linear (by fun_prop) _ _).mul (.comp_linear (by fun_prop) _ _)).congr ?_)
      refine .of_forall fun x => .of_eq (funext fun y => ?_)
      rw [← exp_add]
      congr 1
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
      ring }

variable {n : ℕ} {c α β : ℂ}

/-- The jet of an exponential of a linear function. -/
theorem hasJet_phase (c α β : ℂ) : HasJet (fun x y => cexp (I * (c + α * x + β * y)))
    (phase (.ofAdd (c, α, β)) : Jetˣ) :=
  .comp_linear (φ := fun w => cexp (I * w)) (by fun_prop) α β

/-- The inverse of the jet of an exponential. -/
theorem phase_inv (c α β : ℂ) :
    (phase (.ofAdd (c, α, β)))⁻¹ = phase (.ofAdd (-c, -α, -β)) := by
  rw [← map_inv, ← ofAdd_neg]
  rfl

/-- The jet of the sine of a linear function. -/
theorem hasJet_bracket (c α β : ℂ) : HasJet (fun x y => 2 * I * sin (c + α * x + β * y))
    (bracket (phase (.ofAdd (c, α, β)))) := by
  have h := (hasJet_phase c α β).sub (hasJet_phase (-c) (-α) (-β))
  rw [← phase_inv] at h
  refine h.congr (.of_forall fun x => .of_eq (funext fun y => ?_))
  rw [sin, show I * (-c + -α * x + -β * y) = -(c + α * x + β * y) * I by ring, mul_comm I]
  linear_combination (cexp (-(c + α * x + β * y) * I) - cexp ((c + α * x + β * y) * I)) * I_sq

/-- The jet of the cosine of a linear function. -/
theorem hasJet_cobracket (c α β : ℂ) : HasJet (fun x y => 2 * cos (c + α * x + β * y))
    (cobracket (phase (.ofAdd (c, α, β)))) := by
  have h := (hasJet_phase c α β).add (hasJet_phase (-c) (-α) (-β))
  rw [← phase_inv] at h
  refine h.congr (.of_forall fun x => .of_eq (funext fun y => ?_))
  rw [cos, show I * (-c + -α * x + -β * y) = -(c + α * x + β * y) * I by ring, mul_comm I]
  ring

/-- The root of unity with angle `π / N`. -/
def rootPhase (N : ℕ) : Jetˣ := phase (.ofAdd (π / N, 0, 0))

/-- A power of the root of unity times an exponential is an exponential. -/
theorem rootPhase_zpow_mul (N : ℕ) (m : ℤ) (c α β : ℂ) :
    rootPhase N ^ m * phase (.ofAdd (c, α, β)) = phase (.ofAdd (π * m / N + c, α, β)) := by
  rw [rootPhase, ← map_zpow, ← map_mul, ← ofAdd_zsmul, ← ofAdd_add]
  simp [mul_div_right_comm, mul_comm]

/-- The argument of a linear form stays in a neighbourhood. -/
theorem eventually_linear {U : Set ℂ} (hU : U ∈ 𝓝 c) (α β : ℂ) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 (0 : ℂ), c + α * x + β * y ∈ U := by
  have h : Tendsto (fun p : ℂ × ℂ => c + α * p.1 + β * p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 c) := by
    rw [← nhds_prod_eq]
    exact (by fun_prop : Continuous fun p : ℂ × ℂ => c + α * p.1 + β * p.2).tendsto' _ _ (by simp)
  exact (h.eventually hU).curry

/-- The angle of the `m`-th product of sines. -/
def latticeAngle (n m : ℕ) : ℂ := π * (2 * m + 1) / (2 * (n + 1))

/-- The angles of the lattice belong to the strip of angles. -/
theorem latticeAngle_mem {m : ℕ} (hm : m ≤ n) : latticeAngle n m ∈ angleStrip := by
  have h : latticeAngle n m = (π * ((2 * m + 1) / (2 * (n + 1))) : ℝ) := by
    rw [latticeAngle]
    push_cast
    ring
  have hm' : (m : ℝ) ≤ n := Nat.cast_le.2 hm
  rw [h]
  constructor <;> rw [ofReal_re]
  · positivity
  · refine mul_lt_of_lt_one_right Real.pi_pos ?_
    rw [div_lt_one (by positivity)]
    linarith

/-- The difference equation of the interpolation. -/
theorem exp_factorExponent_sub {r : ℕ} (hr : 2 ≤ r) {w : ℂ} (h₀ : π / r < w.re)
    (h₁ : w.re < π - π / r) : cexp (factorExponent r (w - π / r)) =
      2 * sin w * cexp (factorExponent r (w + π / r)) := by
  have h := WRT.FigureEightAsymptotics.factor_sub hr h₀ h₁
  rw [WRT.FigureEightAsymptotics.factor_eq, WRT.FigureEightAsymptotics.factor_eq] at h
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (?_ : (0 : ℝ) < 2 / r)).ne')
    (h.trans (by ring))
  positivity

/-- The interpolated inverse products of sines, with a perturbed angle. -/
def edgeJet (n : ℕ) (α β : ℂ) (m : ℤ) : Jet :=
  (∏ j ∈ Ioc m n, bracket (rootPhase (n + 1) ^ j * phase (.ofAdd (0, α, β)))) *
    linearJet (fun w => cexp (factorExponent (2 * (n + 1)) w) / I ^ n) (latticeAngle n n) α β

/-- The jets of the edge factors are inverse products of sines. -/
theorem isInverseProduct_edgeJet (n : ℕ) (α β : ℂ) :
    IsInverseProduct (rootPhase (n + 1)) (phase (.ofAdd (0, α, β))) n (edgeJet n α β) := by
  intro m hm
  have h : Ioc (m - 1) (n : ℤ) = insert m (Ioc m (n : ℤ)) := by
    ext j
    simp only [mem_Ioc, mem_insert]
    omega
  rw [edgeJet, edgeJet, h, prod_insert (by simp), mul_assoc]

/-- The exponent of a factor is analytic at the angles of the lattice. -/
theorem analyticAt_factorExponent {m : ℕ} (hm : m ≤ n) :
    AnalyticAt ℂ (factorExponent (2 * (n + 1))) (latticeAngle n m) :=
  (WRT.FigureEightAsymptotics.differentiableOn_factorExponent (by omega)).analyticAt
    (isOpen_angleStrip.mem_nhds (latticeAngle_mem hm))

/-- The jet of the analytic continuation of an edge factor. -/
theorem hasJet_edgeJet {m : ℕ} (hm : m ≤ n) (α β : ℂ) : HasJet (fun x y =>
    cexp (factorExponent (2 * (n + 1)) (latticeAngle n m + α * x + β * y)) / I ^ m)
      (edgeJet n α β m) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [edgeJet, Ioc_self, prod_empty, one_mul]
    exact .comp_linear (φ := fun w => cexp (factorExponent (2 * (n + 1)) w) / I ^ n)
      ((analyticAt_factorExponent le_rfl).cexp.div_const) α β
  | of_succ m hm ih =>
    have h := isInverseProduct_edgeJet n α β (m + 1) (by exact_mod_cast hm)
    rw [add_sub_cancel_right, rootPhase_zpow_mul] at h
    rw [h]
    refine ((hasJet_bracket _ _ _).mul ih).congr ?_
    have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hc : (π * ((m + 1 : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ) + 0) =
        (π * (m + 1) / (n + 1) : ℝ) := by
      push_cast
      ring
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hU : {w : ℂ | π / (2 * (n + 1) : ℕ) < w.re ∧ w.re < π - π / (2 * (n + 1) : ℕ)} ∈
        𝓝 (π * ((m + 1 : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ) + 0) := by
      refine ((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds ?_
      rw [hc]
      have hπ := Real.pi_pos
      constructor <;> simp only [Set.mem_ofPred_eq, ofReal_re] <;> push_cast
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hπ.le (Nat.cast_nonneg (α := ℝ) m), mul_nonneg (mul_nonneg hπ.le
          (Nat.cast_nonneg (α := ℝ) m)) (Nat.cast_nonneg (α := ℝ) n),
          mul_nonneg hπ.le (Nat.cast_nonneg (α := ℝ) n)]
      · rw [show π - π / (2 * ((n : ℝ) + 1)) = π * (n + 1 / 2) / (n + 1) by field_simp; ring,
          div_lt_div_iff_of_pos_right (by positivity)]
        nlinarith
    refine (eventually_linear hU α β).mono fun x hx => hx.mono fun y hy => ?_
    have h1 := exp_factorExponent_sub (by omega) hy.1 hy.2
    rw [show π * ((m + 1 : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ) + 0 + α * x + β * y -
        π / (2 * (n + 1) : ℕ) = latticeAngle n m + α * x + β * y by
          rw [latticeAngle]; push_cast; field_simp; ring,
      show π * ((m + 1 : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ) + 0 + α * x + β * y +
        π / (2 * (n + 1) : ℕ) = latticeAngle n (m + 1) + α * x + β * y by
          rw [latticeAngle]; push_cast; field_simp; ring] at h1
    beta_reduce
    rw [h1, pow_succ]
    field_simp [I_ne_zero]

/-- The products of sines of the lattice points. -/
def sineJet (n s : ℕ) : Jet := Jet.of (I ^ s * sineProduct (n + 1) s) 0 0 0

/-- The bracket of a power of the root of unity is a constant, twice a sine times `I`. -/
theorem bracket_rootPhase_pow (n s : ℕ) : (bracket (rootPhase (n + 1) ^ (s + 1)) : Jet) =
    .of (2 * I * sin (π * (s + 1) / (n + 1))) 0 0 0 := by
  have h := rootPhase_zpow_mul (n + 1) (s + 1) 0 0 0
  rw [show phase (.ofAdd ((0 : ℂ), (0 : ℂ), (0 : ℂ))) = 1 from map_one phase, mul_one] at h
  have h2 := hasJet_bracket (π * (s + 1 : ℤ) / (n + 1 : ℕ) + 0) 0 0
  rw [← h] at h2
  exact (h2.congr (by simp)).unique (.const _)

/-- The recursion of the product of sines. -/
theorem sineProduct_succ (N i : ℕ) :
    sineProduct N (i + 1) = sineProduct N i * (2 * Real.sin (π * (i + 1) / N)) :=
  prod_range_succ _ _

/-- The recursion of the jet of the product of sines. -/
theorem sineJet_succ (n s : ℕ) :
    sineJet n (s + 1) = bracket (rootPhase (n + 1) ^ (s + 1)) * sineJet n s := by
  rw [bracket_rootPhase_pow, sineJet, sineJet, Jet.const_mul_const, sineProduct_succ]
  push_cast
  ring_nf

/-- The inverses of the products of sines of the lattice points. -/
def invSineJet (n s : ℕ) : Jet := Jet.of (I ^ s * sineProduct (n + 1) s)⁻¹ 0 0 0

/-- The recursion of the inverse jet of the product of sines. -/
theorem invSineJet_succ {n s : ℕ} (hs : s < n) :
    invSineJet n (s + 1) * bracket (rootPhase (n + 1) ^ (s + 1)) = invSineJet n s := by
  have h := sineProduct_pos (show s + 1 < n + 1 by omega)
  rw [bracket_rootPhase_pow, invSineJet, invSineJet, Jet.const_mul_const]
  rw [sineProduct_succ] at h ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h.ne'
  replace h2 := (mul_ne_zero_iff.1 h2).2
  rw [← ofReal_ne_zero] at h1 h2
  push_cast at h2 ⊢
  rw [pow_succ]
  field_simp [I_ne_zero]

/-- The root of unity has the power `-1`. -/
theorem rootPhase_pow (n : ℕ) : rootPhase (n + 1) ^ (n + 1) = -1 := by
  have h := hasJet_phase π 0 0
  have h1 : rootPhase (n + 1) ^ (n + 1) = phase (.ofAdd (π, 0, 0)) := by
    have := rootPhase_zpow_mul (n + 1) (n + 1) 0 0 0
    rw [show phase (.ofAdd ((0 : ℂ), (0 : ℂ), (0 : ℂ))) = 1 from map_one phase, mul_one] at this
    rw [← zpow_natCast]
    push_cast at this ⊢
    rw [this, mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero n), add_zero]
  rw [h1]
  refine Units.ext ((h.unique ((HasJet.const (-1)).congr ?_)).trans ?_)
  · simp [mul_comm I]
  · rw [Units.val_neg, Units.val_one, ← zero_sub (1 : Jet), Jet.zero_eq, Jet.one_eq]
    ext <;> simp

/-- The jet of the sine of a linear function without constant term. -/
theorem bracket_phase_eq (α β : ℂ) : (bracket (phase (.ofAdd (0, α, β))) : Jet) =
    .of 0 (2 * I * α) (2 * I * β) 0 := by
  have h := (HasJet.const (2 * I)).mul (.comp_linear (φ := sin) (c := 0) (by fun_prop) α β)
  rw [(hasJet_bracket 0 α β).unique h, linearJet]
  ext <;> simp

/-- The square of the jet of such a sine has only a mixed derivative. -/
theorem bracket_phase_sq (α β : ℂ) :
    (bracket (phase (.ofAdd (0, α, β))) : Jet) ^ 2 = .of 0 0 0 (-8 * α * β) := by
  rw [bracket_phase_eq, sq]
  ext <;> simp
  linear_combination 8 * α * β * I_sq

/-- The elements with only a mixed derivative. -/
def mixedIdeal : Ideal Jet := Ideal.span {.of 0 0 0 1}

/-- The ideal of the jets with nothing but a mixed derivative. -/
theorem mem_mixedIdeal {r : Jet} : r ∈ mixedIdeal ↔ ∃ c : ℂ, r = .of 0 0 0 c := by
  rw [mixedIdeal, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.value, by ext <;> simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨Jet.of c 0 0 0, by ext <;> simp⟩

/-- The colour of the first band, perturbed by the first variable. -/
def leftPhase : Jetˣ := phase (.ofAdd (0, π, 0))

/-- The colour of the second band, perturbed by the second variable. -/
def rightPhase : Jetˣ := phase (.ofAdd (0, 0, π))

/-- The sine is positive at the inner points of the lattice. -/
theorem sin_pos_of_mem {N : ℕ} {m : ℤ} (h0 : 1 ≤ m) (h1 : m < N) : 0 < Real.sin (π * m / N) := by
  have h2 : (0 : ℝ) < m := by exact_mod_cast h0
  have h3 : (m : ℝ) < N := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos h2) (h2.trans h3)) ?_
  rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (h2.trans h3)).2 h3)

/-- The jet of the sine at an inner point of the lattice is invertible. -/
theorem isUnit_bracket {m : ℤ} (h0 : 1 ≤ m) (h1 : m ≤ n) (α β : ℂ) :
    IsUnit (bracket (rootPhase (n + 1) ^ m * phase (.ofAdd (0, α, β))) : Jet) := by
  refine Jet.isUnit_of_value_ne_zero ?_
  have h2 := sin_pos_of_mem h0 (show m < (n + 1 : ℕ) by omega)
  rw [rootPhase_zpow_mul, ← (hasJet_bracket _ _ _).value, mul_zero, mul_zero, add_zero, add_zero,
    add_zero]
  refine mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) ?_
  exact_mod_cast h2.ne'

/-- The sum over the index of the products of two bands, in perturbed colours. -/
def colourJet (n : ℕ) (a b : ℤ) : Jet := productSum (rootPhase (n + 1)) n (invSineJet n)
  (rootPhase (n + 1) ^ a * leftPhase) (rootPhase (n + 1) ^ b * rightPhase)

/-- The sum of the weights, in perturbed colours. -/
def weightJet (n : ℕ) (a b : ℤ) : Jet :=
  weightSum n (sineJet n) (edgeJet n (-π) 0) (edgeJet n 0 (-π)) (edgeJet n π π) a b

/-- **The two sums of a double twist knot are proportional.** -/
theorem colourJet_mul_weightJet (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    colourJet n (n - i) (n - j) * weightJet n n n =
      weightJet n (n - i) (n - j) * colourJet n n n := by
  have hL : leftPhase⁻¹ = phase (.ofAdd (0, -π, 0)) := by
    rw [leftPhase, ← map_inv, ← ofAdd_neg]
    simp
  have hR : rightPhase⁻¹ = phase (.ofAdd (0, 0, -π)) := by
    rw [rightPhase, ← map_inv, ← ofAdd_neg]
    simp
  have hLR : leftPhase * rightPhase = phase (.ofAdd (0, π, π)) := by
    rw [leftPhase, rightPhase, ← map_mul, ← ofAdd_add]
    simp
  have h3 : ∀ a b : ℤ, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → IsUnit (cellCoeff
      (rootPhase (n + 1) ^ a * leftPhase) (rootPhase (n + 1) ^ b * rightPhase) : Jet) := by
    intro a b ha ha' hb hb'
    refine Jet.isUnit_of_value_ne_zero ?_
    have h := sin_pos_of_mem ha (show a < (n + 1 : ℕ) by omega)
    have h1 : phase (.ofAdd (π * a / (n + 1 : ℕ) + 0, π, 0)) *
        (phase (.ofAdd (π * b / (n + 1 : ℕ) + 0, 0, π)))⁻¹ =
          phase (.ofAdd (π * a / (n + 1 : ℕ) - π * b / (n + 1 : ℕ), π, -π)) := by
      rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
      simp [sub_eq_add_neg]
    rw [leftPhase, rightPhase, rootPhase_zpow_mul, rootPhase_zpow_mul, cellCoeff, h1]
    simp only [Jet.value_sub, Jet.value_mul, ← (hasJet_cobracket _ _ _).value, mul_zero, add_zero]
    have h2 : (8 : Jet).value = 8 := rfl
    rw [h2]
    norm_cast
    have h3 := Real.abs_cos_le_one (π * a / (n + 1 : ℕ) - π * b / (n + 1 : ℕ))
    have h4 := Real.abs_cos_le_one (π * b / (n + 1 : ℕ))
    have h5 : |Real.cos (π * a / (n + 1 : ℕ))| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, Real.cos_sq']
      linarith [pow_pos h 2]
    intro h6
    have h7 : |Real.cos (π * a / (n + 1 : ℕ) - π * b / (n + 1 : ℕ)) *
        Real.cos (π * b / (n + 1 : ℕ))| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ h3 (abs_nonneg _) h4
    have h8 := (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) h7) |>.trans_lt h5
    refine h8.ne ?_
    rw [show Real.cos (π * a / (n + 1 : ℕ) - π * b / (n + 1 : ℕ)) * Real.cos (π * b / (n + 1 : ℕ)) *
      Real.cos (π * a / (n + 1 : ℕ)) = 1 by linarith, abs_one]
  have h9 : bracket leftPhase ^ 2 = 0 := by
    rw [leftPhase, bracket_phase_sq, mul_zero, Jet.zero_eq]
  have h10 : bracket rightPhase ^ 2 = 0 := by
    rw [rightPhase, bracket_phase_sq, mul_zero, zero_mul, Jet.zero_eq]
  have h4 : IsUnit (2 : Jet) := Jet.isUnit_of_value_ne_zero (two_ne_zero (α := ℂ))
  have h5 : invSineJet n 0 = 1 := by simp [invSineJet, sineProduct, Jet.one_eq]
  have h6 := isInverseProduct_edgeJet n (-π) 0
  have h7 := isInverseProduct_edgeJet n 0 (-π)
  have h8 := isInverseProduct_edgeJet n π π
  rw [← hL] at h6
  rw [← hR] at h7
  rw [← hLR] at h8
  exact productSum_mul_weightSum h4 (rootPhase_pow n) h9 h10
    (fun a h h' => isUnit_bracket h h' _ _) (fun a h h' => isUnit_bracket h h' _ _) h3 h5
    (fun i hi => invSineJet_succ hi) (sineJet_succ n) h6 h7 h8 i j hi hj

/-- The product of brackets that reaches the end of the lattice is divisible by the bracket of its
variable. -/
theorem dvd_bracketProduct (x : Jetˣ) (i : ℕ) : bracket x ∣
    bracketProduct (rootPhase (n + 1)) (rootPhase (n + 1) ^ (n : ℤ) * x) (i + 1) := by
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_range.2 i.succ_pos))
  refine dvd_mul_of_dvd_left ?_ _
  rw [mul_right_comm, zpow_natCast, zero_add, pow_one, ← pow_succ, rootPhase_pow, neg_one_mul,
    bracket_neg, dvd_neg]

/-- The colour jet at the last pair of colours is `1` up to a mixed derivative. -/
theorem colourJet_last (n : ℕ) : ∃ c : ℂ, colourJet n n n = 1 + .of 0 0 0 c := by
  have h : (bracket leftPhase * bracket rightPhase : Jet) ∈ mixedIdeal := by
    rw [mem_mixedIdeal, leftPhase, rightPhase, bracket_phase_eq, bracket_phase_eq]
    exact ⟨2 * I * π * (2 * I * π), by ext <;> simp⟩
  have h1 : ∑ i ∈ range n, bracketProduct (rootPhase (n + 1))
      (rootPhase (n + 1) ^ (n : ℤ) * leftPhase) (i + 1) * bracketProduct (rootPhase (n + 1))
        (rootPhase (n + 1) ^ (n : ℤ) * rightPhase) (i + 1) * invSineJet n (i + 1) ^ 4 ∈
          mixedIdeal :=
    sum_mem fun i _ => mixedIdeal.mem_of_dvd (dvd_mul_of_dvd_left
      (mul_dvd_mul (dvd_bracketProduct _ _) (dvd_bracketProduct _ _)) _) h
  obtain ⟨c, hc⟩ := mem_mixedIdeal.1 h1
  refine ⟨c, ?_⟩
  rw [colourJet, productSum, sum_range_succ', hc, add_comm]
  simp [bracketProduct, invSineJet, sineProduct, ← Jet.one_eq]

/-- The product of sines at the level `2 N`. -/
theorem sineProduct_two_mul (N m : ℕ) :
    WRT.FigureEightAsymptotics.sineProduct (2 * N) m = sineProduct N m := by
  refine prod_congr rfl fun j _ => ?_
  rw [mul_assoc 2 π, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

/-- The value of the interpolation at a lattice point. -/
theorem exp_latticeAngle_sq {m : ℕ} (hm : m ≤ n) :
    cexp (factorExponent (2 * (n + 1)) (latticeAngle n m)) ^ 2 =
      (n + 1) / sineProduct (n + 1) m ^ 2 := by
  have h := WRT.FigureEightAsymptotics.factor_lattice (r := 2 * (n + 1)) (a := m) (by omega)
  have h2 : (π * (2 * m + 1) / (2 * (n + 1) : ℕ) : ℂ) = latticeAngle n m := by
    rw [latticeAngle]
    push_cast
    rfl
  have h3 : (2 / ((2 * (n + 1) : ℕ) : ℝ)) = (n + 1 : ℝ)⁻¹ := by
    push_cast
    field_simp
  have h4 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [WRT.FigureEightAsymptotics.factor_eq, sineProduct_two_mul, h2, h3] at h
  have h5 := congrArg (· ^ 2) h
  simp only [mul_pow, ← ofReal_pow, Real.sq_sqrt (show 0 ≤ (n + 1 : ℝ)⁻¹ by positivity)] at h5
  push_cast at h5
  rw [inv_mul_eq_iff_eq_mul₀ h4] at h5
  rw [h5, inv_pow, div_eq_mul_inv]

/-- The interpolation at reflected angles. -/
theorem exp_factorExponent_mul {w w' : ℂ} (hw : w ∈ angleStrip) (h : w + w' = π) :
    cexp (factorExponent (2 * (n + 1)) w) * cexp (factorExponent (2 * (n + 1)) w') = 1 := by
  obtain rfl : w' = π - w := by linear_combination h
  rw [← exp_add, WRT.FigureEightAsymptotics.factorExponent_add_pi_sub (by omega) hw.1 hw.2,
    exp_zero]

/-- The weight of the lattice point with the edges `p`, `q`, `t`. -/
theorem hasJet_weight {p q t : ℕ} (h : p + q + t ≤ n) : HasJet (fun x y =>
    (sineProduct (n + 1) (p + q + t) *
      (cexp (factorExponent (2 * (n + 1)) (latticeAngle n p - π * x)) *
        cexp (factorExponent (2 * (n + 1)) (latticeAngle n q - π * y)) *
          cexp (factorExponent (2 * (n + 1)) (latticeAngle n t + π * (x + y))))) ^ 2)
    ((sineJet n (p + q + t) * edgeJet n (-π) 0 p * edgeJet n 0 (-π) q * edgeJet n π π t) ^ 2) := by
  have h1 := ((((HasJet.const (I ^ (p + q + t) * sineProduct (n + 1) (p + q + t))).mul
    (hasJet_edgeJet (show p ≤ n by omega) (-π) 0)).mul
      (hasJet_edgeJet (show q ≤ n by omega) 0 (-π))).mul
        (hasJet_edgeJet (show t ≤ n by omega) π π)).pow 2
  refine h1.congr (.of_forall fun x => .of_eq (funext fun y => ?_))
  congr 1
  rw [show latticeAngle n p + -π * x + 0 * y = latticeAngle n p - π * x by ring,
    show latticeAngle n q + 0 * x + -π * y = latticeAngle n q - π * y by ring,
    show latticeAngle n t + π * x + π * y = latticeAngle n t + π * (x + y) by ring, pow_add,
    pow_add]
  field_simp [I_ne_zero]

/-- The weight jet at the last pair of colours is a constant up to a mixed derivative. -/
theorem weightJet_last (n : ℕ) : ∃ c : ℂ, weightJet n n n = .of ((n + 1) ^ 3) 0 0 c := by
  have h := hasJet_weight (n := n) (p := 0) (q := 0) (t := n) (by omega)
  rw [zero_add, zero_add, Nat.cast_zero] at h
  have hsum : latticeAngle n 0 + latticeAngle n n = π := by
    have : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [latticeAngle, latticeAngle]
    field_simp
    push_cast
    ring
  have h0 := latticeAngle_mem (Nat.zero_le n)
  have h2 : (sineProduct (n + 1) n : ℂ) ^ 2 * cexp (factorExponent (2 * (n + 1))
      (latticeAngle n 0)) ^ 2 = (n + 1) ^ 3 := by
    have h3 := exp_latticeAngle_sq (Nat.zero_le n)
    have h4 := exp_latticeAngle_sq (le_refl n)
    have h5 := congrArg (· ^ 2) (exp_factorExponent_mul (n := n) h0 hsum)
    have h6 : (sineProduct (n + 1) n : ℂ) ≠ 0 := ofReal_ne_zero.2 (sineProduct_pos (by omega)).ne'
    simp only [mul_pow, h4, one_pow] at h5
    rw [h3, show sineProduct (n + 1) 0 = 1 by simp [sineProduct], ofReal_one, one_pow, div_one]
      at h5 ⊢
    rw [mul_div_assoc', div_eq_one_iff_eq (pow_ne_zero 2 h6)] at h5
    rw [← h5]
    ring
  have h3 : ∀ᶠ x in 𝓝 (0 : ℂ), (sineProduct (n + 1) n *
      (cexp (factorExponent (2 * (n + 1)) (latticeAngle n 0 - π * x)) *
        cexp (factorExponent (2 * (n + 1)) (latticeAngle n 0)) *
          cexp (factorExponent (2 * (n + 1)) (latticeAngle n n + π * x))) : ℂ) ^ 2 =
            (n + 1) ^ 3 := by
    have h4 : Tendsto (fun x : ℂ => latticeAngle n 0 - π * x) (𝓝 0) (𝓝 (latticeAngle n 0)) :=
      (by fun_prop : Continuous fun x : ℂ => latticeAngle n 0 - π * x).tendsto' _ _ (by simp)
    filter_upwards [h4.eventually (isOpen_angleStrip.mem_nhds h0)] with x hx
    rw [mul_right_comm (cexp _), exp_factorExponent_mul hx (by linear_combination hsum), one_mul,
      mul_pow, h2]
  have h4 := h.eq_of_eventuallyEq (c := (n + 1) ^ 3) (h3.mono fun x hx => by simpa using hx)
    (h3.mono fun x hx => by
      rw [mul_comm (cexp (factorExponent _ (_ - _)))] at hx
      simpa using hx)
  refine ⟨_, Eq.trans ?_ h4⟩
  rw [weightJet, weightSum, sum_range_succ, sum_eq_zero, zero_add, sub_self, add_sub_cancel_right]
  intro s hs
  have h5 := (isInverseProduct_edgeJet n (-π) 0).sq_eq_zero (m := s - n) ?_ ?_
  · rw [mul_pow, mul_pow, mul_pow, h5]
    ring
  · rw [bracket_phase_sq, mul_zero, Jet.zero_eq]
  · have := mem_range.1 hs
    omega

/-- **The sum of the products is a sum of weights**, up to a factor that does not depend on the
colours. -/
theorem exists_weightJet_eq (n : ℕ) : ∃ c : ℂ, ∀ a ≤ n, ∀ b ≤ n,
    weightJet n a b = .of ((n + 1) ^ 3) 0 0 c * colourJet n a b := by
  obtain ⟨m, hm⟩ := colourJet_last n
  obtain ⟨w, hw⟩ := weightJet_last n
  refine ⟨w - (n + 1) ^ 3 * m, fun a ha b hb => ?_⟩
  have h := colourJet_mul_weightJet (n - a) (n - b) (Nat.sub_le n a) (Nat.sub_le n b)
  rw [hm, hw, Nat.cast_sub ha, Nat.cast_sub hb, sub_sub_cancel, sub_sub_cancel] at h
  have h1 : (1 + .of 0 0 0 m : Jet) * .of 1 0 0 (-m) = 1 := by
    rw [Jet.one_eq]
    ext <;> simp
  have h2 : (.of ((n + 1) ^ 3) 0 0 w * .of 1 0 0 (-m) : Jet) =
      .of ((n + 1) ^ 3) 0 0 (w - (n + 1) ^ 3 * m) := by
    ext <;> simp
    ring
  linear_combination (-.of 1 0 0 (-m) : Jet) * h - weightJet n a b * h1 + colourJet n a b * h2

/-- Outside the simplex only the mixed derivative remains. -/
theorem edgeJet_neg_sq {r : ℕ} (hr : r ≤ n) : edgeJet n π π (-(r + 1 : ℕ)) ^ 2 =
    .of 0 0 0 ((-1) ^ (r + 1) * (8 * π ^ 2 * (n + 1) * sineProduct (n + 1) r ^ 2)) := by
  have h := isInverseProduct_edgeJet n π π
  induction r with
  | zero =>
    have h1 := h 0 (by omega)
    have h2 := (hasJet_edgeJet (Nat.zero_le n) π π).value
    have h3 := exp_latticeAngle_sq (Nat.zero_le n)
    rw [zpow_zero, one_mul, zero_sub] at h1
    rw [Nat.cast_one, h1, mul_pow, bracket_phase_sq]
    simp only [mul_zero, add_zero, pow_zero, div_one, Nat.cast_zero] at h2
    simp only [sineProduct, range_zero, prod_empty, ofReal_one, one_pow, div_one] at h3 ⊢
    rw [h2] at h3
    rw [Jet.of_mixed_mul, sq, Jet.value_mul, ← sq, h3]
    congr 1
    ring
  | succ r ih =>
    have h1 := h (-(r + 1 : ℕ)) (by omega)
    rw [rootPhase_zpow_mul] at h1
    rw [show (-(r + 1 + 1 : ℕ) : ℤ) = -(r + 1 : ℕ) - 1 by push_cast; ring, h1, mul_pow,
      ih (by omega), mul_comm, Jet.of_mixed_mul, sq (bracket _), Jet.value_mul,
      ← (hasJet_bracket _ _ _).value, sineProduct_succ]
    congr 1
    have h2 : π * ((-(r + 1 : ℕ) : ℤ) : ℂ) / (n + 1 : ℕ) + 0 + π * 0 + π * 0 =
        -(π * (r + 1) / (n + 1 : ℕ)) := by
      push_cast
      ring
    rw [h2, sin_neg]
    push_cast
    linear_combination ((-1) ^ (r + 1) * (8 * π ^ 2 * (n + 1) * sineProduct (n + 1) r ^ 2) * 4 *
      sin (π * (r + 1) / (n + 1)) ^ 2) * I_sq

/-- The value of the square of an edge jet. -/
theorem value_edgeJet_sq {m : ℕ} (hm : m ≤ n) (α β : ℂ) :
    (edgeJet n α β m).value ^ 2 = (-1) ^ m * ((n + 1) / sineProduct (n + 1) m ^ 2) := by
  have h := (hasJet_edgeJet hm α β).value
  simp only [mul_zero, add_zero] at h
  rw [← h, div_pow, exp_latticeAngle_sq hm, ← pow_mul, mul_comm m, pow_mul, I_sq,
    div_eq_iff (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), mul_right_comm, ← mul_pow]
  simp

end KashaevVolumeConjecture.DoubleTwist

end
