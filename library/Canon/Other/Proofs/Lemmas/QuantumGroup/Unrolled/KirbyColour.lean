import Canon.Other.Proofs.Lemmas.Category.AmbidextrousTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.InverseEncircle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyEncircle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TwistScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyGaussSum
import Canon.Other.Proofs.QuantumGroup.Unrolled.KirbyColour

/-!
# The stabilisation constants of the Kirby colours

A generic strand encircled by a circle of framing `±1` with a Kirby colour of its degree is
evaluated. The scalar is `(-1)^(r-1) r q^(∓(r-1)²) ∑ q^(±2 (n² - n))` over `n` modulo `r`, for
every parameter; the two have product `r³` for odd `r` and `2 r³` for `r ≡ 2` modulo `4`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A sum over the Kirby colour is the sum over its `r` parameters. -/
lemma kirbyColour_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (α : ℂ)
    (f : UnrolledWeightModule r → M) :
    ((kirbyColour r α).sum fun U c => c • f U) = ∑ i ∈ range r,
      modifiedDim r (α + r - 1 - 2 * i) • f (highestWeightModule r (α + r - 1 - 2 * i)) := by
  show Finsupp.linearCombination ℂ f (kirbyColour r α) = _
  rw [kirbyColour, map_sum]
  exact sum_congr rfl fun i _ => Finsupp.linearCombination_single ℂ _ _

/-- The exponential sum `∑ q^(2 t (n² - n))` over a period, for a sign `t`. -/
def stabilisationSum (r : ℕ) (t : ℤ) : ℂ :=
  ∑ n ∈ range r, qPow r (2 * t * ((n : ℂ) ^ 2 - n))

/-- The summand of a stabilisation sum, as a function of an integer. -/
def stabilisationTerm (r : ℕ) (t : ℤ) (n : ℤ) : ℂ := qPow r (2 * t * ((n : ℂ) ^ 2 - n))

/-- The summand has period `r`. -/
lemma periodic_stabilisationTerm (t : ℤ) : Function.Periodic (stabilisationTerm r t) (r : ℤ) := by
  intro n
  rw [stabilisationTerm, stabilisationTerm, ← mul_one (qPow r (2 * t * ((n : ℂ) ^ 2 - n))),
    ← (qPow_eq_one_iff (NeZero.ne r)).2 ⟨t * (2 * n + r - 1), rfl⟩, ← qPow_add]
  congr 1
  push_cast; ring

/-- The sum of the shifted brackets against the quadratic exponentials is `{a}` times the
stabilisation sum. -/
lemma sum_bracket_mul_qPow (a : ℂ) (t : ℤ) (ht : t = 1 ∨ t = -1) (c : ℤ) :
    ∑ i ∈ range r, qBracket r (a + 2 * ((c - i : ℤ) : ℂ)) *
        qPow r (2 * t * (((c - i : ℤ) : ℂ)) ^ 2) =
      qBracket r a * stabilisationSum r t := by
  have hsplit : ∀ n : ℤ, qBracket r (a + 2 * (n : ℂ)) * qPow r (2 * t * (n : ℂ) ^ 2) =
      qPow r a * stabilisationTerm r t (-(t * n)) -
        qPow r (-a) * stabilisationTerm r t (t * n) := fun n => by
    rw [qBracket, sub_mul, stabilisationTerm, stabilisationTerm, ← qPow_add, ← qPow_add,
      ← qPow_add, ← qPow_add]
    rcases ht with rfl | rfl <;> congr 2 <;> push_cast <;> ring
  have hsum : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∑ i ∈ range r, stabilisationTerm r t (s * (c - i)) = stabilisationSum r t := by
    intro s hs
    have hper := periodic_stabilisationTerm (r := r) t
    have h0 : stabilisationSum r t = ∑ i ∈ range r, stabilisationTerm r t i :=
      sum_congr rfl fun i _ => by rw [stabilisationTerm]; push_cast; rfl
    rw [h0]
    rcases hs with rfl | rfl
    · rw [← sum_range_reflect, ← sum_range_periodic_shift hper (c - (r : ℤ) + 1)]
      refine sum_congr rfl fun i hi => congrArg _ ?_
      have := mem_range.1 hi
      push_cast [Nat.cast_sub (show i ≤ r - 1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]
      ring
    · rw [← sum_range_periodic_shift hper (-c)]
      exact sum_congr rfl fun i _ => congrArg _ (by ring)
  rw [sum_congr rfl fun (i : ℕ) _ => hsplit (c - (i : ℤ)), sum_sub_distrib, ← mul_sum, ← mul_sum,
    qBracket, sub_mul]
  congr 1 <;> congr 1
  · rcases ht with rfl | rfl
    · rw [← hsum (-1) (Or.inr rfl)]
      exact sum_congr rfl fun i _ => congrArg _ (by ring)
    · rw [← hsum 1 (Or.inl rfl)]
      exact sum_congr rfl fun i _ => congrArg _ (by ring)
  · exact hsum t ht

omit [r.AtLeastTwo] in
/-- Parameters without integral values are shifted by even integers into such parameters. -/
lemma add_two_mul_ne_intCast {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (k n : ℤ) : a + 2 * k ≠ n := fun h =>
  ha (n - 2 * k) (by push_cast; linear_combination h)

/-- The modified dimension against a bracket only depends on the parameter modulo `2`. -/
lemma modifiedDim_add_two_mul {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (k : ℤ) :
    modifiedDim r (a + 2 * k) * qBracket r a = modifiedDim r a * qBracket r (a + 2 * k) := by
  have hper : qBracket r (r * (a + 2 * k)) = qBracket r (r * a) := by
    have h : ∀ j : ℤ, qPow r (2 * r * (j : ℂ)) = 1 :=
      fun j => (qPow_eq_one_iff (NeZero.ne r)).2 ⟨j, rfl⟩
    simp only [qBracket]
    rw [show (r : ℂ) * (a + 2 * k) = r * a + 2 * r * (k : ℂ) by ring,
      show -((r : ℂ) * a + 2 * r * k) = -(r * a) + 2 * r * ((-k : ℤ) : ℂ) by push_cast; ring,
      qPow_add, qPow_add r (-(r * a)), h, h, mul_one, mul_one]
  have h1 := modifiedDim_mul_qBracket (r := r) ha
  have h2 := modifiedDim_mul_qBracket (r := r) (add_two_mul_ne_intCast ha k)
  rw [hper] at h2
  refine mul_left_cancel₀ (qBracket_mul_self_ne_zero (r := r) ha) ?_
  linear_combination qBracket r a * h2 - qBracket r (a + 2 * k) * h1

/-- The scalar of a curled strand encircled by a circle of framing and curl of sign `t`. -/
lemma modifiedDim_mul_scalar {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (t k : ℤ) (ht : t = 1 ∨ t = -1) :
    modifiedDim r (a + 2 * k) *
        (qPow r (t * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
          (qPow r (t * (((a + 2 * k) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
            ∑ j : Fin r, qPow r (-(t * (a * hwWeight r (a + 2 * k) j))))) * qBracket r a =
      (-1) ^ (r - 1) * r * qPow r (-(t * (r - 1 : ℂ) ^ 2)) *
        (qBracket r (a + 2 * k) * qPow r (2 * t * (k : ℂ) ^ 2)) := by
  have hS : ∀ β : ℂ, modifiedDim r a * ∑ j : Fin r, qPow r (a * hwWeight r β j) =
      (-1) ^ (r - 1) * r * qPow r (a * β) := modifiedDim_mul_sum (Or.inl ha)
  have hneg : modifiedDim r a * ∑ j : Fin r, qPow r (-(t * (a * hwWeight r (a + 2 * k) j))) =
      (-1) ^ (r - 1) * r * qPow r (-(t * (a * (a + 2 * k)))) := by
    rcases ht with rfl | rfl
    · rw [show -(((1 : ℤ) : ℂ) * (a * (a + 2 * k))) = a * -(a + 2 * k) by push_cast; ring,
        ← hS]
      congr 1
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => congrArg _ ?_
      rw [Fin.revPerm_apply, Fin.val_rev]
      simp only [hwWeight, Nat.cast_sub (show (j : ℕ) + 1 ≤ r from j.isLt)]
      push_cast; ring
    · simpa using hS (a + 2 * k)
  have hq : qPow r (t * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
      qPow r (t * (((a + 2 * k) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
        qPow r (-(t * (a * (a + 2 * k)))) =
      qPow r (-(t * (r - 1 : ℂ) ^ 2)) * qPow r (2 * t * (k : ℂ) ^ 2) := by
    rw [← qPow_add, ← qPow_add, ← qPow_add]
    congr 1; ring
  have hd := modifiedDim_add_two_mul (r := r) ha k
  linear_combination
    (qPow r (t * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
      qPow r (t * (((a + 2 * k) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
        ∑ j : Fin r, qPow r (-(t * (a * hwWeight r (a + 2 * k) j)))) * hd +
    (qPow r (t * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
      qPow r (t * (((a + 2 * k) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) * qBracket r (a + 2 * k)) * hneg +
    ((-1) ^ (r - 1) * r * qBracket r (a + 2 * k)) * hq

/-- A strand `V_a` with a positive curl encircled by `V_b` of framing `+1`. -/
lemma encircledPlusBy_highestWeightModule (a b : ℂ) :
    encircledPlusBy (highestWeightModule r b) (highestWeightModule r a) =
      (qPow r ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2) *
        (qPow r ((b ^ 2 - (r - 1 : ℂ) ^ 2) / 2) *
          ∑ j : Fin r, qPow r (-(a * hwWeight r b j)))) • 𝟙 (highestWeightModule r a) := by
  rw [encircledPlusBy, twist_hom_highestWeightModule b, whiskerLeft_smul_id, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, rightPartialTrace_smul,
    rightPartialTrace_inverseDoubleBraiding, twist_hom_highestWeightModule, smul_smul,
    Linear.smul_comp, Category.id_comp, smul_smul]

/-- A strand `V_a` with a negative curl encircled by `V_b` of framing `-1`. -/
lemma encircledMinusBy_highestWeightModule (a b : ℂ) :
    encircledMinusBy (highestWeightModule r b) (highestWeightModule r a) =
      (qPow r (-((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
        (qPow r (-((b ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
          ∑ j : Fin r, qPow r (a * hwWeight r b j))) • 𝟙 (highestWeightModule r a) := by
  rw [encircledMinusBy, twist_inv_highestWeightModule b, whiskerLeft_smul_id, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, rightPartialTrace_smul, rightPartialTrace_doubleBraiding,
    twist_inv_highestWeightModule, smul_smul, Linear.smul_comp, Category.id_comp, smul_smul]

/-- The value of `Δ₊` and `Δ₋` as exponential sums, for the sign `t`. -/
def stabilisationValue (r : ℕ) (t : ℤ) : ℂ :=
  (-1) ^ (r - 1) * r * qPow r (-(t * (r - 1 : ℂ) ^ 2)) * stabilisationSum r t

/-- The scalars of the Kirby colour of a degree around a generic strand of that degree. -/
lemma sum_modifiedDim_scalar {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (t : ℤ) (ht : t = 1 ∨ t = -1)
    (m : ℤ) :
    ∑ i ∈ range r, modifiedDim r (a + r - 1 + 2 * m + r - 1 - 2 * i) *
        (qPow r (t * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
          (qPow r (t * (((a + r - 1 + 2 * m + r - 1 - 2 * i) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) *
            ∑ j : Fin r, qPow r (-(t * (a * hwWeight r (a + r - 1 + 2 * m + r - 1 - 2 * i) j))))) =
      stabilisationValue r t := by
  have ha0 : qBracket r a ≠ 0 := by
    rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
    rintro ⟨n, hn⟩
    exact ha (r * n) (by push_cast; exact hn)
  refine mul_right_cancel₀ ha0 ?_
  have hi : ∀ i : ℕ, a + r - 1 + 2 * m + r - 1 - 2 * i =
      a + 2 * (((r : ℤ) - 1 + m - i : ℤ) : ℂ) := fun i => by push_cast; ring
  rw [Finset.sum_mul]
  simp only [hi, modifiedDim_mul_scalar ha t _ ht]
  rw [← mul_sum, sum_bracket_mul_qPow a t ht, stabilisationValue]
  ring

/-- A generic strand with a positive curl, encircled by a `+1`-framed Kirby colour of its degree,
is the same scalar for every parameter. -/
theorem sum_encircledPlus {a α : ℂ} (ha : ∀ n : ℤ, a ≠ n) {m : ℤ}
    (hα : α = a + r - 1 + 2 * m) :
    encircledPlus (kirbyColour r α) (highestWeightModule r a) =
      stabilisationValue r 1 • 𝟙 (highestWeightModule r a) := by
  subst hα
  rw [encircledPlus, kirbyColour_sum, ← sum_modifiedDim_scalar ha 1 (Or.inl rfl) m, Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [encircledPlusBy_highestWeightModule, smul_smul]
  simp

/-- A generic strand with a negative curl, encircled by a `-1`-framed Kirby colour of its degree,
is the same scalar for every parameter. -/
theorem sum_encircledMinus {a α : ℂ} (ha : ∀ n : ℤ, a ≠ n) {m : ℤ}
    (hα : α = a + r - 1 + 2 * m) :
    encircledMinus (kirbyColour r α) (highestWeightModule r a) =
      stabilisationValue r (-1) • 𝟙 (highestWeightModule r a) := by
  subst hα
  rw [encircledMinus, kirbyColour_sum, ← sum_modifiedDim_scalar ha (-1) (Or.inr rfl) m,
    Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [encircledMinusBy_highestWeightModule, smul_smul]
  simp

omit [r.AtLeastTwo] in
lemma I_ne_intCast (n : ℤ) : Complex.I ≠ n := fun h => by simpa using congrArg Complex.im h

/-- `Δ₊` as an exponential sum. -/
theorem deltaPlus_eq : deltaPlus r = stabilisationValue r 1 := by
  let _ := hasScalarEnd_highestWeightModule (r := r) Complex.I
  exact endScalar_eq_iff.2 (sum_encircledPlus I_ne_intCast (m := 0) (by simp))

/-- `Δ₋` as an exponential sum. -/
theorem deltaMinus_eq : deltaMinus r = stabilisationValue r (-1) := by
  let _ := hasScalarEnd_highestWeightModule (r := r) Complex.I
  exact endScalar_eq_iff.2 (sum_encircledMinus I_ne_intCast (m := 0) (by simp))

/-- The product of the two stabilisation sums. -/
lemma stabilisationSum_mul (r : ℕ) [r.AtLeastTwo] :
    stabilisationSum r 1 * stabilisationSum r (-1) =
      r * ∑ d ∈ (range r).filter fun d => r ∣ 2 * d, stabilisationTerm r 1 d := by
  have h1 : stabilisationSum r 1 = ∑ n ∈ range r, stabilisationTerm r 1 n :=
    sum_congr rfl fun i _ => by rw [stabilisationTerm]; push_cast; rfl
  rw [mul_comm, h1, stabilisationSum, Finset.sum_mul]
  calc
    _ = ∑ m ∈ range r, ∑ d ∈ range r,
        stabilisationTerm r 1 d * qPow r (4 * (d : ℂ)) ^ m := by
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_range_periodic_shift (periodic_stabilisationTerm 1) (m : ℤ), mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [stabilisationTerm, ← qPow_nat_mul, ← qPow_add]
      congr 1; push_cast; ring
    _ = ∑ d ∈ range r, if r ∣ 2 * d then (r : ℂ) * stabilisationTerm r 1 d else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum]
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        have hk' : (2 : ℂ) * d = r * k := by exact_mod_cast hk
        rw [(qPow_eq_one_iff (NeZero.ne r)).2 ⟨k, by push_cast; linear_combination 2 * hk'⟩]
        simp [mul_comm]
      · have hne : qPow r (4 * (d : ℂ)) ≠ 1 := fun e => by
          obtain ⟨k, hk⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 e
          have hk' : ((2 * d : ℕ) : ℤ) = r * k := by
            have : (2 * d : ℂ) = r * k := by linear_combination hk / 2
            exact_mod_cast this
          exact h (Int.natCast_dvd_natCast.1 ⟨k, hk'⟩)
        rw [geom_sum_eq hne, ← qPow_nat_mul,
          (qPow_eq_one_iff (NeZero.ne r)).2 ⟨2 * d, by push_cast; ring⟩, sub_self, zero_div,
          mul_zero]
    _ = _ := by rw [mul_sum, sum_filter]

/-- For odd `r` the product of the sums is `r`. -/
lemma stabilisationSum_mul_of_odd (hr : Odd r) :
    stabilisationSum r 1 * stabilisationSum r (-1) = r := by
  have : ((range r).filter fun d => r ∣ 2 * d) = {0} := by
    ext d
    simp only [mem_filter, mem_range, mem_singleton]
    refine ⟨fun ⟨hd, h⟩ => ?_, fun h => h ▸ ⟨NeZero.pos r, dvd_zero _⟩⟩
    exact Nat.eq_zero_of_dvd_of_lt ((Nat.coprime_two_right.2 hr).dvd_of_dvd_mul_left h) hd
  rw [stabilisationSum_mul, this, sum_singleton, stabilisationTerm]
  simp

/-- For `r ≡ 2` modulo `4` the product of the sums is `2 r`. -/
lemma stabilisationSum_mul_of_two_mod_four (hr : r % 4 = 2) :
    stabilisationSum r 1 * stabilisationSum r (-1) = 2 * r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = 4 * s + 2 := ⟨r / 4, by omega⟩
  have : ((range (4 * s + 2)).filter fun d => 4 * s + 2 ∣ 2 * d) = {0, 2 * s + 1} := by
    ext d
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    refine ⟨fun ⟨hd, k, hk⟩ => ?_, fun h => ?_⟩
    · rcases k with _ | _ | k
      · omega
      · omega
      · exfalso; nlinarith
    · rcases h with rfl | rfl
      · exact ⟨by omega, dvd_zero _⟩
      · exact ⟨by omega, ⟨1, by omega⟩⟩
  rw [stabilisationSum_mul, this, sum_pair (by omega), stabilisationTerm, stabilisationTerm,
    (qPow_eq_one_iff (NeZero.ne _)).2 ⟨0, by simp⟩,
    (qPow_eq_one_iff (NeZero.ne _)).2 ⟨(s : ℤ), by push_cast; ring⟩]
  ring

/-- For `r` not divisible by `4` the product `Δ₊ Δ₋` times `r'` is `r⁴`. -/
theorem halfOrder_mul_delta (hr : ¬ 4 ∣ r) :
    (halfOrder r : ℂ) * (deltaPlus r * deltaMinus r) = (r : ℂ) ^ 4 := by
  have hval : deltaPlus r * deltaMinus r =
      (r : ℂ) ^ 2 * (stabilisationSum r 1 * stabilisationSum r (-1)) := by
    rw [deltaPlus_eq, deltaMinus_eq, stabilisationValue, stabilisationValue]
    have h1 : ((-1 : ℂ) ^ (r - 1)) * (-1) ^ (r - 1) = 1 := by rw [← mul_pow]; simp
    have h2 : qPow r (-(((1 : ℤ) : ℂ) * (r - 1 : ℂ) ^ 2)) *
        qPow r (-(((-1 : ℤ) : ℂ) * (r - 1 : ℂ) ^ 2)) = 1 := by
      rw [← qPow_add, ← qPow_zero r]; congr 1; push_cast; ring
    linear_combination ((r : ℂ) ^ 2 * (stabilisationSum r 1 * stabilisationSum r (-1)) *
      (qPow r (-(((1 : ℤ) : ℂ) * (r - 1 : ℂ) ^ 2)) *
        qPow r (-(((-1 : ℤ) : ℂ) * (r - 1 : ℂ) ^ 2)))) * h1 +
      ((r : ℂ) ^ 2 * (stabilisationSum r 1 * stabilisationSum r (-1))) * h2
  rw [hval, halfOrder]
  rcases Nat.even_or_odd r with he | ho
  · rw [if_pos he, stabilisationSum_mul_of_two_mod_four (by obtain ⟨k, hk⟩ := he; omega)]
    obtain ⟨k, hk⟩ := he
    rw [show r / 2 = k by omega, hk]
    push_cast; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 ho), stabilisationSum_mul_of_odd ho]
    ring

/-- For `r` not divisible by `4` the constant `Δ₊` is not zero. -/
theorem deltaPlus_ne_zero (hr : ¬ 4 ∣ r) : deltaPlus r ≠ 0 := fun h => by
  have := halfOrder_mul_delta hr
  rw [h, zero_mul, mul_zero] at this
  exact pow_ne_zero 4 (Nat.cast_ne_zero.2 (NeZero.ne r)) this.symm

/-- For `r` not divisible by `4` the constant `Δ₋` is not zero. -/
theorem deltaMinus_ne_zero (hr : ¬ 4 ∣ r) : deltaMinus r ≠ 0 := fun h => by
  have := halfOrder_mul_delta hr
  rw [h, mul_zero, mul_zero] at this
  exact pow_ne_zero 4 (Nat.cast_ne_zero.2 (NeZero.ne r)) this.symm

end Canon.UnrolledWeightModule
