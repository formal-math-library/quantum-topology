import Canon.Probability.Finite.StatisticalDistance
import Mathlib.Tactic.NormNum.Abs

open scoped ENNReal
open Finset PMF ProbabilityTheory

namespace ProbabilityFiniteStatisticalDistanceSanity

variable {Ω S : Type*}

lemma uniform_toOuterMeasure_setOf [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] :
    (uniformOfFintype Ω).toOuterMeasure {ω | p ω} =
      ((univ.filter p).card : ℝ≥0∞) / Fintype.card Ω := by
  rw [toOuterMeasure_uniformOfFintype_apply, ← Set.toFinset_card, Set.toFinset_ofPred]

lemma map_uniform_apply [Fintype Ω] [Nonempty Ω] [DecidableEq S] (f : Ω → S) (u : S) :
    (uniformOfFintype Ω).map f u =
      ((univ.filter fun ω => f ω = u).card : ℝ≥0∞) / Fintype.card Ω := by
  rw [← toOuterMeasure_apply_singleton, toOuterMeasure_map_apply]
  exact uniform_toOuterMeasure_setOf fun ω => f ω = u

lemma condDistrib_apply (P : PMF Ω) (B : Set Ω) (h : ∃ ω ∈ B, ω ∈ P.support) (X : Ω → S)
    (u : S) :
    P.condDistrib B h X u = P.toOuterMeasure {ω | X ω = u ∧ ω ∈ B} / P.toOuterMeasure B := by
  rw [condDistrib, ← toOuterMeasure_apply_singleton, toOuterMeasure_map_apply,
    toOuterMeasure_apply, toOuterMeasure_apply, toOuterMeasure_apply, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω => ?_
  by_cases hX : X ω = u <;> by_cases hB : ω ∈ B <;> simp [Set.indicator, hX, hB, filter_apply]

lemma natCast_div_eq (a b c d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / b = (c : ℝ≥0∞) / d := by
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast hd) (ENNReal.natCast_ne_top _)
    (by exact_mod_cast hb) (ENNReal.natCast_ne_top _)]
  have h' : d * a = b * c := by rw [mul_comm d a, h, mul_comm c b]
  exact_mod_cast h'

lemma natCast_div_eq_inv (a b c : ℕ) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * c = b) :
    (a : ℝ≥0∞) / b = (c : ℝ≥0∞)⁻¹ := by
  rw [inv_eq_one_div, ← Nat.cast_one]
  exact natCast_div_eq a b 1 c hb hc (by rw [one_mul]; exact h)

lemma natCast_div_eq_one (a b : ℕ) (hb : b ≠ 0) (h : a = b) : (a : ℝ≥0∞) / b = 1 := by
  rw [h]; exact ENNReal.div_self (by exact_mod_cast hb) (ENNReal.natCast_ne_top _)

lemma natCast_div_eq_zero (a b : ℕ) (h : a = 0) : (a : ℝ≥0∞) / b = 0 := by
  rw [h, Nat.cast_zero, ENNReal.zero_div]

lemma natCast_div_congr {a c : ℕ} (b : ℝ≥0∞) (h : a = c) : (a : ℝ≥0∞) / b = (c : ℝ≥0∞) / b := by
  rw [h]

lemma condDistrib_uniform_apply [Fintype Ω] [Nonempty Ω] [DecidableEq S] (p : Ω → Prop)
    [DecidablePred p] (h : ∃ ω ∈ {ω | p ω}, ω ∈ (uniformOfFintype Ω).support) (X : Ω → S)
    (u : S) :
    (uniformOfFintype Ω).condDistrib {ω | p ω} h X u =
      ((univ.filter fun ω => X ω = u ∧ p ω).card : ℝ≥0∞) / (univ.filter p).card := by
  rw [condDistrib_apply]
  change (uniformOfFintype Ω).toOuterMeasure {ω | X ω = u ∧ p ω} /
    (uniformOfFintype Ω).toOuterMeasure {ω | p ω} = _
  have hc : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniform_toOuterMeasure_setOf, uniform_toOuterMeasure_setOf, div_eq_mul_inv,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hc))
      (Or.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_assoc]
  have key : (Fintype.card Ω : ℝ≥0∞)⁻¹ * (((univ.filter p).card : ℝ≥0∞)⁻¹ * Fintype.card Ω) =
      ((univ.filter p).card : ℝ≥0∞)⁻¹ := by
    rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), mul_one]
  rw [key, div_eq_mul_inv]

/-- The map `Fin 4 → Fin 3` sending `0, 1 ↦ 0`, `2 ↦ 1` and `3 ↦ 2`. -/
def skewMap : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- The distribution `(1/2, 1/4, 1/4)` on `Fin 3`: the image of the uniform distribution on
`Fin 4` under `skewMap`. -/
noncomputable def skew : PMF (Fin 3) := (uniformOfFintype (Fin 4)).map skewMap

lemma skew_zero : skew 0 = ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [skew, map_uniform_apply]
  exact natCast_div_eq_inv _ _ _ (by simp) (by decide) (by decide +kernel)

lemma skew_one : skew 1 = ((4 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [skew, map_uniform_apply]
  exact natCast_div_eq_inv _ _ _ (by simp) (by decide) (by decide +kernel)

lemma skew_two : skew 2 = ((4 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [skew, map_uniform_apply]
  exact natCast_div_eq_inv _ _ _ (by simp) (by decide) (by decide +kernel)

/-- The affine family `x ↦ a x + b` over `𝔽₂ = Bool` (with `∧` as product and `xor` as sum),
with key `(a, b)`. It is pairwise independent. -/
def affineFam (r : Bool × Bool) (x : Bool) : Bool := Bool.xor (r.1 && x) r.2

/-- The family on `Bool` that hashes every input to the key itself. -/
def keyFam (r : Bool) (_ : Bool) : Bool := r

/-- The constant family on `Bool`: every key hashes every input to `false`. -/
def constFam (_ : Bool) (_ : Bool) : Bool := false

/-- Test of `nt-def-statistical-distance` (Theorem 8.30(ii)): `Δ[X; X] = 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.8, unnumbered.
Catalogue: nt-def-statistical-distance. -/
theorem statDist_self [Fintype S] (p : PMF S) : statDist p p = 0 := by
  simp [statDist]

/-- Characterisation of `nt-def-statistical-distance`: two distinct point masses on `Bool` are
at statistical distance `1`, the largest possible value.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.8, unnumbered.
Catalogue: nt-def-statistical-distance. -/
theorem statDist_pure_true_pure_false :
    statDist (PMF.pure true : PMF Bool) (PMF.pure false) = 1 := by
  norm_num [statDist, Fintype.sum_bool, pure_apply]

/-- Characterisation of `nt-def-statistical-distance`: `Δ[p; q] = 0` only if `p = q`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.8, unnumbered.
Catalogue: nt-def-statistical-distance. -/
theorem statDist_eq_zero_iff [Fintype S] (p q : PMF S) : statDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [statDist, mul_eq_zero] at h
    have hsum := h.resolve_left (by norm_num)
    ext s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg _).1 hsum s (mem_univ s)
    rw [abs_eq_zero, sub_eq_zero] at hs
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top s) (q.apply_ne_top s)).1 hs
  · rintro rfl
    simp [statDist]

/-- Conditioning on the sure event gives
the unconditional statistical distance, `Δ[X; Y | Ω] = Δ[X; Y]`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.62,
unnumbered definition inline.
Catalogue: nt-def-conditional-statistical-distance. -/
theorem condStatDist_univ [Fintype S] (P : PMF Ω)
    (h : ∃ ω ∈ (Set.univ : Set Ω), ω ∈ P.support) (X Y : Ω → S) :
    P.condStatDist Set.univ h X Y = statDist (P.map X) (P.map Y) := by
  have hf : P.filter Set.univ h = P := by
    ext ω
    simp [filter_apply, P.tsum_coe]
  simp only [condStatDist, condDistrib, hf]

/-- Characterisation of `nt-def-conditional-statistical-distance`: for a fair coin `X` and
`Y = ¬X`, which have the same distribution, `Δ[X; Y | X = true] = 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.62,
unnumbered definition inline.
Catalogue: nt-def-conditional-statistical-distance. -/
theorem condStatDist_coin_not :
    (uniformOfFintype Bool).condStatDist {ω | ω = true} ⟨true, by simp, by simp⟩ id not = 1 := by
  have hX : ∀ h, (uniformOfFintype Bool).condDistrib {ω | ω = true} h id = PMF.pure true := by
    intro h
    ext u
    rw [condDistrib_uniform_apply]
    cases u
    · rw [pure_apply_of_ne _ _ (show false ≠ true by decide)]
      exact natCast_div_eq_zero _ _ (by decide +kernel)
    · rw [pure_apply_self]
      exact natCast_div_eq_one _ _ (by decide +kernel) (by decide +kernel)
  have hY : ∀ h,
      (uniformOfFintype Bool).condDistrib {ω | ω = true} h not = PMF.pure false := by
    intro h
    ext u
    rw [condDistrib_uniform_apply]
    cases u
    · rw [pure_apply_self]
      exact natCast_div_eq_one _ _ (by decide +kernel) (by decide +kernel)
    · rw [pure_apply_of_ne _ _ (show true ≠ false by decide)]
      exact natCast_div_eq_zero _ _ (by decide +kernel)
  rw [condStatDist, hX, hY]
  norm_num [statDist, Fintype.sum_bool, pure_apply]

/-- Characterisation of `nt-con-hybrid-argument`: the hybrid `Z_0` is the all-`X` tuple.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 264, prose
(remark following the proof of Theorem 8.34).
Catalogue: nt-con-hybrid-argument. -/
theorem hybrid_zero {n : ℕ} {S : Fin n → Type*} (X Y : ∀ i, Ω → S i) :
    hybrid X Y 0 = fun ω i => X i ω := by
  funext ω i
  simp [hybrid]

/-- Characterisation of `nt-con-hybrid-argument`: the hybrid `Z_k` is the all-`Y` tuple for
every `k ≥ n`, in particular for `k = n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 264, prose
(remark following the proof of Theorem 8.34).
Catalogue: nt-con-hybrid-argument. -/
theorem hybrid_of_le {n : ℕ} {S : Fin n → Type*} (X Y : ∀ i, Ω → S i) (k : ℕ) (hk : n ≤ k) :
    hybrid X Y k = fun ω i => Y i ω := by
  funext ω i
  simp [hybrid, lt_of_lt_of_le i.isLt hk]

/-- Characterisation of `nt-con-hybrid-argument`: with `n = 2`, `X` all `false` and `Y` all
`true`, the middle hybrid `Z_1` is `(Y_1, X_2) = (true, false)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 264, prose
(remark following the proof of Theorem 8.34).
Catalogue: nt-con-hybrid-argument. -/
theorem hybrid_one_of_two :
    hybrid (S := fun _ : Fin 2 => Bool) (fun _ (_ : Unit) => false) (fun _ _ => true) 1 () =
      ![true, false] := by
  funext i
  fin_cases i <;> rfl

/-- A uniformly distributed
random variable is at distance `0` from uniform.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-distance-of-a-random-variable-from-uniform. -/
theorem distFromUniform_uniformOfFintype [Fintype S] [Nonempty S] :
    distFromUniform (uniformOfFintype S) = 0 := by
  simp [distFromUniform, uniformOfFintype_apply]

/-- Agreement for `nt-def-distance-of-a-random-variable-from-uniform`: the distance from
uniform is the statistical distance from the uniform distribution on `S`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-distance-of-a-random-variable-from-uniform. -/
theorem distFromUniform_eq_statDist [Fintype S] [Nonempty S] (p : PMF S) :
    distFromUniform p = statDist p (uniformOfFintype S) := by
  simp [distFromUniform, statDist, uniformOfFintype_apply]

/-- Characterisation of `nt-def-distance-of-a-random-variable-from-uniform`: a point mass on
`Bool` is at distance `1/2` from uniform.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-distance-of-a-random-variable-from-uniform. -/
theorem distFromUniform_pure_bool : distFromUniform (PMF.pure true : PMF Bool) = 2⁻¹ := by
  norm_num [distFromUniform, Fintype.sum_bool, pure_apply]

/-- A random variable uniform over `S` with `|S| = m`
has collision probability `1/m`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-collision-probability. -/
theorem collisionProb_uniformOfFintype [Fintype S] [Nonempty S] :
    collisionProb (uniformOfFintype S) = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have h0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [collisionProb, uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sq]
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- For an independent copy `X'` of `X` (the second
coordinate of the product distribution `P × P`), `P[X = X']` is the collision probability of
`X`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-collision-probability. -/
theorem prod_toOuterMeasure_eq_collisionProb [Fintype Ω] [Fintype S] (P : PMF Ω) (X : Ω → S) :
    (P.prod P).toOuterMeasure {ω | X ω.1 = X ω.2} = collisionProb (P.map X) := by
  classical
  have hmap : ∀ s, P.map X s = ∑ a, if s = X a then P a else 0 := fun s => by
    rw [map_apply, tsum_fintype (L := .unconditional _)]
  rw [toOuterMeasure_apply_fintype, collisionProb, Fintype.sum_prod_type]
  simp only [Set.indicator, Set.mem_ofPred_eq, PMF.prod, ofFintype_apply]
  simp_rw [sq, hmap, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (X a)]
  · by_cases hab : X a = X b
    · simp [hab]
    · simp [hab]
  · intro s _ hs
    simp [hs]
  · simp

/-- Characterisation of `nt-def-collision-probability`: the distribution `(1/2, 1/4, 1/4)` has
collision probability `1/4 + 1/16 + 1/16 = 3/8`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-collision-probability. -/
theorem collisionProb_skew : collisionProb skew = 3 / 8 := by
  have hne : ∀ u ∈ (univ : Finset (Fin 3)), skew u ^ 2 ≠ ⊤ :=
    fun u _ => ENNReal.pow_ne_top (skew.apply_ne_top u)
  rw [collisionProb, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.2 hne)
    (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_sum hne]
  simp only [ENNReal.toReal_pow, Fin.sum_univ_three,
    skew_zero, skew_one, skew_two, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- A random variable uniform over `S` with `|S| = m`
has guessing probability `1/m`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-guessing-probability. -/
theorem guessProb_uniformOfFintype [Fintype S] [Nonempty S] :
    guessProb (uniformOfFintype S) = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  simp only [guessProb, uniformOfFintype_apply]
  exact Finset.sup_const univ_nonempty _

/-- Degenerate case of `nt-def-guessing-probability`: a constant random variable is guessed
with probability `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-guessing-probability. -/
theorem guessProb_pure [Fintype S] (a : S) : guessProb (PMF.pure a) = 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun s _ => (PMF.pure a).coe_le_one s
  · calc (1 : ℝ≥0∞) = (PMF.pure a : PMF S) a := (pure_apply_self a).symm
      _ ≤ _ := Finset.le_sup (f := fun s => (PMF.pure a : PMF S) s) (mem_univ a)

/-- Characterisation of `nt-def-guessing-probability`: the distribution `(1/2, 1/4, 1/4)` has
guessing probability `1/2`, its largest value.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-guessing-probability. -/
theorem guessProb_skew : guessProb skew = 2⁻¹ := by
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h42 : ((4 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (by norm_num)
  simp only [guessProb, hu, Finset.sup_insert, Finset.sup_singleton, skew_zero, skew_one,
    skew_two, sup_idem]
  rw [sup_of_le_left h42]
  norm_num

/-- Characterisation of `nt-def-min-entropy`: the uniform distribution on `S` has min-entropy
`log₂ |S|`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-min-entropy. -/
theorem minEntropy_uniformOfFintype [Fintype S] [Nonempty S] :
    minEntropy (uniformOfFintype S) = Real.logb 2 (Fintype.card S) := by
  rw [minEntropy, guessProb_uniformOfFintype, ENNReal.toReal_inv, inv_inv,
    ENNReal.toReal_natCast]

/-- Degenerate case of `nt-def-min-entropy`: a constant random variable has min-entropy `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-min-entropy. -/
theorem minEntropy_pure [Fintype S] (a : S) : minEntropy (PMF.pure a) = 0 := by
  rw [minEntropy, guessProb_pure]
  simp

/-- Characterisation of `nt-def-min-entropy`: the distribution `(1/2, 1/4, 1/4)` has
min-entropy `log₂ 2 = 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-min-entropy. -/
theorem minEntropy_skew : minEntropy skew = 1 := by
  rw [minEntropy, guessProb_skew]
  norm_num [Real.logb_self_eq_one]

/-- Characterisation of `nt-def-r-nyi-entropy`: the uniform distribution on `S` has Rényi
entropy `log₂ |S|`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-r-nyi-entropy. -/
theorem collisionEntropy_uniformOfFintype [Fintype S] [Nonempty S] :
    collisionEntropy (uniformOfFintype S) = Real.logb 2 (Fintype.card S) := by
  rw [collisionEntropy, collisionProb_uniformOfFintype, ENNReal.toReal_inv, inv_inv,
    ENNReal.toReal_natCast]

/-- Characterisation of `nt-def-r-nyi-entropy`: the distribution `(1/2, 1/4, 1/4)` has Rényi
entropy `log₂ (8/3)`, strictly more than its min-entropy `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-r-nyi-entropy. -/
theorem collisionEntropy_skew : collisionEntropy skew = Real.logb 2 (8 / 3) := by
  rw [collisionEntropy, collisionProb_skew]
  norm_num

/-- Test of `nt-def-variationally-universal-family-of-hash-functions` (Exercise 8.63(a), on
the affine family over `𝔽₂`, which is pairwise independent): the family `x ↦ a x + b` is
`0`-variationally universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.63,
unnumbered definition inline.
Catalogue: nt-def-variationally-universal-family-of-hash-functions. -/
theorem affineFam_isVariationallyUniversal : IsVariationallyUniversalHashFamily 0 affineFam := by
  refine ⟨fun s => ⟨univ_nonempty, ?_⟩, fun s s' hss' t h => ?_⟩
  · ext t
    rw [map_uniform_apply, uniformOfFinset_apply_of_mem _ (mem_univ t), card_univ]
    exact natCast_div_eq_inv _ _ _ (by decide) (by decide)
      (by cases s <;> cases t <;> decide +kernel)
  · have heq : (uniformOfFintype ((Bool × Bool) × Bool)).condDistrib
        {ω | affineFam ω.1 s = t} h (fun ω => affineFam ω.1 s') =
          (uniformOfFintype ((Bool × Bool) × Bool)).condDistrib
            {ω | affineFam ω.1 s = t} h Prod.snd := by
      ext u
      rw [condDistrib_uniform_apply, condDistrib_uniform_apply]
      clear h
      exact natCast_div_congr _ (by revert s s' t u; decide +kernel)
    rw [condStatDist, heq, statDist_self]

/-- Non-instance of `nt-def-variationally-universal-family-of-hash-functions`: the family
`Φ_r(s) = r` on `Bool` has uniform values, but given `Φ_H(false) = false` the value
`Φ_H(true)` is certainly `false`, at distance `1/2` from uniform. So it is not
`1/4`-variationally universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.63,
unnumbered definition inline.
Catalogue: nt-def-variationally-universal-family-of-hash-functions. -/
theorem not_keyFam_isVariationallyUniversal :
    ¬ IsVariationallyUniversalHashFamily (1 / 4) keyFam := by
  rintro ⟨-, h2⟩
  have hX : ∀ h, (uniformOfFintype (Bool × Bool)).condDistrib {ω | keyFam ω.1 false = false} h
      (fun ω => keyFam ω.1 true) = PMF.pure false := by
    intro h
    ext u
    rw [condDistrib_uniform_apply]
    cases u
    · rw [pure_apply_self]
      exact natCast_div_eq_one _ _ (by decide +kernel) (by decide +kernel)
    · rw [pure_apply_of_ne _ _ (show true ≠ false by decide)]
      exact natCast_div_eq_zero _ _ (by decide +kernel)
  have hY : ∀ h, (uniformOfFintype (Bool × Bool)).condDistrib {ω | keyFam ω.1 false = false} h
      Prod.snd = uniformOfFintype Bool := by
    intro h
    ext u
    rw [condDistrib_uniform_apply, uniformOfFintype_apply]
    exact natCast_div_eq_inv _ _ _ (by decide +kernel) (by decide)
      (by cases u <;> decide +kernel)
  have h := h2 false true (by decide) false ⟨(false, false), by simp [keyFam], by simp⟩
  rw [condStatDist, hX, hY] at h
  norm_num [statDist, Fintype.sum_bool, pure_apply, uniformOfFintype_apply] at h

/-- Non-instance of `nt-def-variationally-universal-family-of-hash-functions`: the constant
family on `Bool` is not `1`-variationally universal. Every statistical distance is at most `1`,
so condition (2) holds, but `Φ_H(s)` is not uniformly distributed over `T`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.63,
unnumbered definition inline.
Catalogue: nt-def-variationally-universal-family-of-hash-functions. -/
theorem not_constFam_isVariationallyUniversal :
    ¬ IsVariationallyUniversalHashFamily 1 constFam := by
  rintro ⟨h1, -⟩
  obtain ⟨hs, h⟩ := h1 false
  have ht : true ∈ (Function.swap constFam false) '' (uniformOfFintype Bool).support := by
    rw [← support_map, h, support_uniformOfFinset]
    simp
  obtain ⟨r, -, hr⟩ := ht
  simp [Function.swap, constFam] at hr

/-- Degenerate case of `nt-def-variationally-universal-family-of-hash-functions`: when `S` is
empty both conditions are vacuous, so every family is `ε`-variationally universal for every
real `ε`, negative ones included.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.63,
unnumbered definition inline.
Catalogue: nt-def-variationally-universal-family-of-hash-functions. -/
theorem isVariationallyUniversalHashFamily_of_isEmpty {R T : Type*} [Fintype R] [Nonempty R]
    [Fintype T] [Nonempty T] [IsEmpty S] (ε : ℝ) (Φ : R → S → T) :
    IsVariationallyUniversalHashFamily ε Φ :=
  ⟨fun s => isEmptyElim s, fun s => isEmptyElim s⟩

end ProbabilityFiniteStatisticalDistanceSanity
