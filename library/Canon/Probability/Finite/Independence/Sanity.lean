import Canon.Probability.Finite.Independence
import Mathlib.Probability.Independence.Basic

open scoped ENNReal
open Finset

namespace ProbabilityFiniteIndependenceSanity

open PMF

variable {Ω ι : Type*}

lemma uniform_toOuterMeasure_setOf [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] :
    (uniformOfFintype Ω).toOuterMeasure {ω | p ω} =
      ((univ.filter p).card : ℝ≥0∞) / Fintype.card Ω := by
  rw [toOuterMeasure_uniformOfFintype_apply, ← Set.toFinset_card, Set.toFinset_ofPred]

lemma natCast_div_eq_prod_iff (n : ℕ) (hn : n ≠ 0) (a : ℕ) (J : Finset ι) (c : ι → ℕ) :
    (a : ℝ≥0∞) / n = ∏ j ∈ J, ((c j : ℝ≥0∞) / n) ↔ n ^ J.card * a = n * ∏ j ∈ J, c j := by
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hprod : ∏ j ∈ J, ((c j : ℝ≥0∞) / n) =
      ((∏ j ∈ J, c j : ℕ) : ℝ≥0∞) / ((n ^ J.card : ℕ) : ℝ≥0∞) := by
    simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, Nat.cast_prod, Nat.cast_pow,
      ENNReal.inv_pow]
  rw [hprod, ENNReal.div_eq_div_iff (by exact_mod_cast pow_ne_zero _ hn)
    (ENNReal.natCast_ne_top _) h0 (ENNReal.natCast_ne_top _)]
  norm_cast

lemma uniform_biInter_iff [Fintype Ω] [Nonempty Ω] (p : ι → Ω → Prop)
    [∀ j, DecidablePred (p j)] (J : Finset ι) :
    (uniformOfFintype Ω).toOuterMeasure (⋂ j ∈ J, {ω | p j ω}) =
        ∏ j ∈ J, (uniformOfFintype Ω).toOuterMeasure {ω | p j ω} ↔
      Fintype.card Ω ^ J.card * (univ.filter fun ω => ∀ j ∈ J, p j ω).card =
        Fintype.card Ω * ∏ j ∈ J, (univ.filter (p j)).card := by
  have hset : (⋂ j ∈ J, {ω | p j ω}) = {ω | ∀ j ∈ J, p j ω} := by
    ext ω; simp
  rw [hset, uniform_toOuterMeasure_setOf]
  simp only [uniform_toOuterMeasure_setOf]
  exact natCast_div_eq_prod_iff _ Fintype.card_ne_zero _ J _

lemma uniform_indepSet_iff [Fintype Ω] [Nonempty Ω] (p q : Ω → Prop) [DecidablePred p]
    [DecidablePred q] :
    (uniformOfFintype Ω).IndepSet {ω | p ω} {ω | q ω} ↔
      Fintype.card Ω ^ 2 * (univ.filter fun ω => p ω ∧ q ω).card =
        Fintype.card Ω * ((univ.filter p).card * (univ.filter q).card) := by
  have h := natCast_div_eq_prod_iff (Fintype.card Ω) Fintype.card_ne_zero
    (univ.filter fun ω => p ω ∧ q ω).card (univ : Finset Bool)
    fun b => cond b (univ.filter p).card (univ.filter q).card
  simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ,
    Fintype.card_bool] at h
  unfold PMF.IndepSet
  rw [← Set.ofPred_and, uniform_toOuterMeasure_setOf, uniform_toOuterMeasure_setOf,
    uniform_toOuterMeasure_setOf]
  exact h

lemma indepSet_empty_left (P : PMF Ω) (B : Set Ω) : P.IndepSet ∅ B := by
  simp [PMF.IndepSet]

lemma indepSet_pure (ω₀ : Ω) (A B : Set Ω) : (PMF.pure ω₀).IndepSet A B := by
  unfold PMF.IndepSet
  simp only [toOuterMeasure_pure_apply, Set.mem_inter_iff]
  by_cases hA : ω₀ ∈ A <;> by_cases hB : ω₀ ∈ B <;> simp [hA, hB]

lemma toOuterMeasure_preimage_singleton {γ : Type*} (P : PMF Ω) (f : Ω → γ) (c : γ) :
    P.toOuterMeasure (f ⁻¹' {c}) = P.map f c := by
  rw [← toOuterMeasure_apply_singleton (P.map f) c, toOuterMeasure_map_apply]

/-- The fair die, with face `k + 1` at index `k : Fin 6`. -/
noncomputable abbrev die : PMF (Fin 6) := uniformOfFintype (Fin 6)

/-- One fair coin. -/
noncomputable abbrev coin : PMF Bool := uniformOfFintype Bool

/-- Two independent fair coins (two fair bits). -/
noncomputable abbrev coins2 : PMF (Bool × Bool) := uniformOfFintype (Bool × Bool)

/-- Three independent fair coins (Example 8.15). -/
noncomputable abbrev coins3 : PMF (Bool × Bool × Bool) := uniformOfFintype (Bool × Bool × Bool)

/-- Toss `j` of three coins comes up heads (`A_1, A_2, A_3` of Example 8.15). -/
def toss (j : Fin 3) (ω : Bool × Bool × Bool) : Bool := ![ω.1, ω.2.1, ω.2.2] j

/-- The indicator of `B₁₂, B₁₃, B₂₃` of Example 8.15: two of the three tosses agree. -/
def agree (j : Fin 3) (ω : Bool × Bool × Bool) : Bool :=
  ![ω.1 == ω.2.1, ω.1 == ω.2.2, ω.2.1 == ω.2.2] j

/-- The events `B₁₂, B₁₃, B₂₃` of Example 8.15. -/
def agreeEvent (j : Fin 3) : Set (Bool × Bool × Bool) := {ω | agree j ω = true}

/-- On the fair die: the event that the value is odd, the event that the value is greater
than 3, and the impossible event. -/
def dieTriple (j : Fin 3) (ω : Fin 6) : Bool :=
  ![decide ((ω.val + 1) % 2 = 1), decide (3 < ω.val + 1), false] j

/-- The bits `X`, `Y` and `X ⊕ Y` for two fair bits (Example 8.21). -/
def xorFam (j : Fin 3) (ω : Bool × Bool) : Bool := ![ω.1, ω.2, xor ω.1 ω.2] j

/-- The two coordinates of a pair of coins. -/
def proj (j : Fin 2) (ω : Bool × Bool) : Bool := ![ω.1, ω.2] j

/-- Two copies of one coin. -/
def twoCopies (_ : Fin 2) (ω : Bool) : Bool := ω

/-- Example for `nt-def-independent-events` (Example 8.10): for a fair die, the events "the value
is odd" and "the value is greater than 2" are independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-independent-events. -/
theorem die_odd_indepSet_gt_two :
    die.IndepSet {ω | (ω.val + 1) % 2 = 1} {ω | 2 < ω.val + 1} :=
  (uniform_indepSet_iff _ _).2 (by decide +kernel)

/-- Example for `nt-def-independent-events` (Example 8.10): for a fair die, the events "the value
is odd" and "the value is greater than 3" are not independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-independent-events. -/
theorem die_odd_not_indepSet_gt_three :
    ¬ die.IndepSet {ω | (ω.val + 1) % 2 = 1} {ω | 3 < ω.val + 1} :=
  fun h => absurd ((uniform_indepSet_iff _ _).1 h) (by decide +kernel)

/-- Degenerate case of `nt-def-independent-events`: every event is independent of the
impossible event `∅`, with no hypothesis `P[B] ≠ 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-independent-events. -/
theorem indepSet_empty_right (P : PMF Ω) (A : Set Ω) : P.IndepSet A ∅ := by
  simp [PMF.IndepSet]

/-- Agreement for `nt-def-independent-events`: under a discrete measurable structure,
independence of events under `P` is Mathlib's `ProbabilityTheory.IndepSet` for `P.toMeasure`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-independent-events. -/
theorem indepSet_iff_mathlib [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : PMF Ω)
    (A B : Set Ω) : P.IndepSet A B ↔ ProbabilityTheory.IndepSet A B P.toMeasure := by
  unfold PMF.IndepSet
  rw [ProbabilityTheory.indepSet_iff_measure_inter_eq_mul MeasurableSet.of_discrete
    MeasurableSet.of_discrete P.toMeasure]
  simp only [toMeasure_apply_eq_toOuterMeasure_apply, MeasurableSet.of_discrete]

/-- Characterisation of `nt-def-pairwise-independence`: a family of events is pairwise
(`2`-wise) independent iff `A_i` and `A_j` are independent for all `i ≠ j`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-pairwise-independence. -/
theorem pairwiseIndepSet_iff (P : PMF Ω) (A : ι → Set Ω) :
    P.PairwiseIndepSet A ↔ ∀ i j, i ≠ j → P.IndepSet (A i) (A j) := by
  classical
  constructor
  · intro h i j hij
    have h2 := h {i, j} (Finset.card_pair hij).le
    rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair hij] at h2
    exact h2
  · intro h J hJ
    rcases Nat.lt_or_ge J.card 2 with hlt | hge
    · rcases Nat.lt_or_ge J.card 1 with h0 | h1
      · obtain rfl : J = ∅ := Finset.card_eq_zero.1 (show J.card = 0 by omega)
        rw [Finset.prod_empty, toOuterMeasure_apply_eq_one_iff]
        intro ω _
        simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (show J.card = 1 by omega)
        rw [Finset.set_biInter_singleton, Finset.prod_singleton]
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (show J.card = 2 by omega)
      rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair hab]
      exact h a b hab

/-- Example for `nt-def-pairwise-independence` (Example 8.15): for three fair coins, the events
`B₁₂, B₁₃, B₂₃` (`Bᵢⱼ` is the event that coins `i` and `j` agree, see `agreeEvent`) are
pairwise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-pairwise-independence. -/
theorem agree_pairwiseIndepSet : coins3.PairwiseIndepSet agreeEvent := by
  refine (pairwiseIndepSet_iff _ _).2 fun i j hij => ?_
  refine (uniform_indepSet_iff (fun ω => agree i ω = true) (fun ω => agree j ω = true)).2 ?_
  revert i j
  decide +kernel

/-- Non-instance of `nt-def-pairwise-independence`: the family `(A, A)` with `A` the heads of a
fair coin is not pairwise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-pairwise-independence. -/
theorem not_pairwiseIndepSet_repeat :
    ¬ coin.PairwiseIndepSet fun _ : Fin 2 => {ω : Bool | ω = true} := by
  intro h
  have h01 := (uniform_indepSet_iff (fun ω : Bool => ω = true) (fun ω => ω = true)).1
    ((pairwiseIndepSet_iff _ _).1 h 0 1 (by decide))
  revert h01
  decide +kernel

/-- Test of `nt-def-k-wise-independence` (Example 8.15): the events `B₁₂, B₁₃, B₂₃` are
`2`-wise independent but not `3`-wise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-k-wise-independence. -/
theorem agree_kWiseIndepSet_two_not_three :
    coins3.KWiseIndepSet 2 agreeEvent ∧ ¬ coins3.KWiseIndepSet 3 agreeEvent := by
  refine ⟨agree_pairwiseIndepSet, fun h => ?_⟩
  have h3 := (uniform_biInter_iff (fun j ω => agree j ω = true) Finset.univ).1
    (h Finset.univ (by decide +kernel))
  revert h3
  decide +kernel

/-- Non-instance of `nt-def-k-wise-independence`: on the fair die, the family (⸢odd⸣,
⸢exceeds 3⸣, `∅`) is not `3`-wise independent, because its first two members are dependent,
although the condition for the whole family holds (both sides are `0`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-k-wise-independence. -/
theorem dieTriple_not_kWiseIndepSet_three :
    ¬ die.KWiseIndepSet 3 fun j => {ω | dieTriple j ω = true} := by
  intro h
  have h2 := (uniform_biInter_iff (fun j ω => dieTriple j ω = true) {0, 1}).1
    (h {0, 1} (by decide +kernel))
  revert h2
  decide +kernel

/-- Example for `nt-def-mutual-independence` (Example 8.15): for three fair coins, the events
`A_1, A_2, A_3` (`A_j` is the event that toss `j` comes up heads, `toss j ω = true`) are
mutually independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-mutual-independence. -/
theorem toss_iIndepSet : coins3.iIndepSet fun j => {ω | toss j ω = true} := by
  intro k J hJ
  clear hJ
  refine (uniform_biInter_iff (fun j ω => toss j ω = true) J).2 ?_
  revert J
  decide +kernel

/-- Test of `nt-def-mutual-independence` (Example 8.15): the pairwise independent events
`B₁₂, B₁₃, B₂₃` are not mutually independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-mutual-independence. -/
theorem agree_not_iIndepSet : ¬ coins3.iIndepSet agreeEvent :=
  fun h => agree_kWiseIndepSet_two_not_three.2 (h 3)

/-- Agreement for `nt-def-mutual-independence`: under a discrete measurable structure, mutual
independence of events under `P` is Mathlib's `ProbabilityTheory.iIndepSet` for `P.toMeasure`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-mutual-independence. -/
theorem iIndepSet_iff_mathlib [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : PMF Ω)
    (A : ι → Set Ω) : P.iIndepSet A ↔ ProbabilityTheory.iIndepSet A P.toMeasure := by
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter fun _ => MeasurableSet.of_discrete]
  simp only [toMeasure_apply_eq_toOuterMeasure_apply, MeasurableSet.of_discrete]
  exact ⟨fun h J => h J.card J le_rfl, fun h _ J _ => h J⟩

/-- Characterisation of `nt-def-independent-random-variables`: quantifying over the whole
codomains instead of the images gives the same notion.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-independent-random-variables. -/
theorem indepFun_iff_forall {S T : Type*} (P : PMF Ω) (X : Ω → S) (Y : Ω → T) :
    P.IndepFun X Y ↔ ∀ s t, P.IndepSet (X ⁻¹' {s}) (Y ⁻¹' {t}) := by
  refine ⟨fun h s t => ?_, fun h s _ t _ => h s t⟩
  by_cases hs : s ∈ Set.range X
  · by_cases ht : t ∈ Set.range Y
    · exact h s hs t ht
    · rw [Set.preimage_singleton_eq_empty.2 ht]
      exact indepSet_empty_right P _
  · rw [Set.preimage_singleton_eq_empty.2 hs]
    exact indepSet_empty_left P _

/-- If `X` is uniform over `S` and `Y` is
uniform over `T`, then `X` and `Y` are independent iff `(X, Y)` is uniform over `S × T`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-independent-random-variables. -/
theorem indepFun_iff_isUniform_prod {S T : Type*} (P : PMF Ω) (X : Ω → S) (Y : Ω → T)
    (s : Finset S) (t : Finset T) (hX : P.IsUniform X s) (hY : P.IsUniform Y t) :
    P.IndepFun X Y ↔ P.IsUniform (fun ω => (X ω, Y ω)) (s ×ˢ t) := by
  obtain ⟨hs, hXs⟩ := hX
  obtain ⟨ht, hYt⟩ := hY
  have hpre : ∀ a b, (fun ω => (X ω, Y ω)) ⁻¹' {(a, b)} = X ⁻¹' {a} ∩ Y ⁻¹' {b} := by
    intro a b; ext ω; simp
  have hprod : ∀ (h : (s ×ˢ t).Nonempty) a b,
      uniformOfFinset (s ×ˢ t) h (a, b) = uniformOfFinset s hs a * uniformOfFinset t ht b := by
    intro h a b
    simp only [uniformOfFinset_apply, Finset.mem_product, Finset.card_product, Nat.cast_mul]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, ENNReal.mul_inv]
  rw [indepFun_iff_forall]
  constructor
  · intro h
    refine ⟨hs.product ht, ?_⟩
    ext ⟨a, b⟩
    rw [← toOuterMeasure_preimage_singleton, hpre,
      show P.toOuterMeasure (X ⁻¹' {a} ∩ Y ⁻¹' {b}) =
        P.toOuterMeasure (X ⁻¹' {a}) * P.toOuterMeasure (Y ⁻¹' {b}) from h a b,
      toOuterMeasure_preimage_singleton, toOuterMeasure_preimage_singleton, hXs, hYt, hprod]
  · rintro ⟨h, hJ⟩ a b
    show P.toOuterMeasure (X ⁻¹' {a} ∩ Y ⁻¹' {b}) =
      P.toOuterMeasure (X ⁻¹' {a}) * P.toOuterMeasure (Y ⁻¹' {b})
    rw [← hpre, toOuterMeasure_preimage_singleton, toOuterMeasure_preimage_singleton,
      toOuterMeasure_preimage_singleton, hJ, hXs, hYt, hprod]

/-- Degenerate case of `nt-def-independent-random-variables`: under a point mass (a sure
outcome), any two random variables are independent, including values of probability `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-independent-random-variables. -/
theorem indepFun_pure {S T : Type*} (ω₀ : Ω) (X : Ω → S) (Y : Ω → T) :
    (PMF.pure ω₀).IndepFun X Y :=
  fun _ _ _ _ => indepSet_pure ω₀ _ _

/-- Non-instance of `nt-def-independent-random-variables`: a fair coin is not independent of
itself.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-independent-random-variables. -/
theorem not_indepFun_self : ¬ coin.IndepFun id id := by
  intro h
  have h1 := (uniform_indepSet_iff (fun ω : Bool => ω = true) (fun ω => ω = true)).1
    (h true (Set.mem_range_self _) true (Set.mem_range_self _))
  revert h1
  decide +kernel

/-- Degenerate case of `nt-def-assignment-to-a-family-of-random-variables`: the empty family
of random variables has exactly one assignment (every family of values is one), on any sample
space, empty or not.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-assignment-to-a-family-of-random-variables. -/
theorem assignments_of_isEmpty {S : ι → Type*} [IsEmpty ι] (X : ∀ i, Ω → S i) :
    ProbabilityTheory.assignments X = Set.univ := by
  ext s
  simp [ProbabilityTheory.assignments]

/-- Characterisation of `nt-def-assignment-to-a-family-of-random-variables`: for two copies of
one coin, `(heads, tails)` is an assignment, but no outcome realises it jointly.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-assignment-to-a-family-of-random-variables. -/
theorem twoCopies_assignment_not_joint :
    (![true, false] : Fin 2 → Bool) ∈ ProbabilityTheory.assignments twoCopies ∧
      (![true, false] : Fin 2 → Bool) ∉ Set.range fun (ω : Bool) (i : Fin 2) => twoCopies i ω := by
  refine ⟨Set.mem_univ_pi.2 fun i => Set.mem_range.2 ⟨![true, false] i, rfl⟩, ?_⟩
  rintro ⟨ω, h⟩
  revert ω
  decide +kernel

/-- Non-instance of `nt-def-assignment-to-a-family-of-random-variables`: a value outside the
image of the random variable is not an assignment.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-assignment-to-a-family-of-random-variables. -/
theorem not_mem_assignments_const :
    (fun _ : Fin 1 => true) ∉
      ProbabilityTheory.assignments fun (_ : Fin 1) (_ : Bool) => false := by
  intro h
  obtain ⟨ω, hω⟩ := Set.mem_univ_pi.1 h 0
  simp at hω

/-- Test of `nt-def-pairwise-independence-2` and `nt-def-mutual-independence-2`
(Example 8.21): for two fair bits `X`, `Y`, the family `X, Y, X ⊕ Y` is pairwise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-pairwise-independence-2. -/
theorem xor_pairwiseIndepFun : coins2.PairwiseIndepFun xorFam := by
  intro s _
  refine (pairwiseIndepSet_iff _ _).2 fun i j hij => ?_
  refine (uniform_indepSet_iff (fun ω => xorFam i ω = s i) (fun ω => xorFam j ω = s j)).2 ?_
  generalize s i = a
  generalize s j = b
  revert i j a b
  decide +kernel

/-- Test of `nt-def-k-wise-independence-2` (Example 8.21): the family `X, Y, X ⊕ Y` of two
fair bits is `2`-wise but not `3`-wise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-k-wise-independence-2. -/
theorem xor_kWiseIndepFun_two_not_three :
    coins2.KWiseIndepFun 2 xorFam ∧ ¬ coins2.KWiseIndepFun 3 xorFam := by
  refine ⟨xor_pairwiseIndepFun, fun h => ?_⟩
  have hs : (fun _ : Fin 3 => true) ∈ ProbabilityTheory.assignments xorFam := by
    refine Set.mem_univ_pi.2 fun i => Set.mem_range.2 ?_
    revert i
    decide +kernel
  have h3 := (uniform_biInter_iff (fun j ω => xorFam j ω = true) Finset.univ).1
    (h _ hs Finset.univ (by decide +kernel))
  revert h3
  decide +kernel

/-- Non-instance of `nt-def-k-wise-independence-2`: two copies of one fair coin are not
`3`-wise independent. There is no subfamily of size exactly `3`; the pair fails.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-k-wise-independence-2. -/
theorem twoCopies_not_kWiseIndepFun_three : ¬ coin.KWiseIndepFun 3 twoCopies := by
  intro h
  have hs : (fun _ : Fin 2 => true) ∈ ProbabilityTheory.assignments twoCopies :=
    Set.mem_univ_pi.2 fun _ => Set.mem_range.2 ⟨true, rfl⟩
  have h2 := (uniform_biInter_iff (fun j ω => twoCopies j ω = true) Finset.univ).1
    (h _ hs Finset.univ (by decide +kernel))
  revert h2
  decide +kernel

/-- Non-instance of `nt-def-pairwise-independence-2`: two copies of one fair coin are not
pairwise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-pairwise-independence-2. -/
theorem twoCopies_not_pairwiseIndepFun : ¬ coin.PairwiseIndepFun twoCopies := by
  intro h
  have hs : (fun _ : Fin 2 => true) ∈ ProbabilityTheory.assignments twoCopies :=
    Set.mem_univ_pi.2 fun _ => Set.mem_range.2 ⟨true, rfl⟩
  have h2 := (uniform_biInter_iff (fun j ω => twoCopies j ω = true) Finset.univ).1
    (h _ hs Finset.univ (by decide +kernel))
  revert h2
  decide +kernel

/-- A mutually independent family of random
variables is pairwise independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-mutual-independence-2. -/
theorem pairwiseIndepFun_of_iIndepFun {S : ι → Type*} (P : PMF Ω) (X : ∀ i, Ω → S i)
    (h : P.iIndepFun X) : P.PairwiseIndepFun X :=
  h 2

/-- Test of `nt-def-mutual-independence-2` (Example 8.21): the pairwise independent family
`X, Y, X ⊕ Y` of two fair bits is not mutually independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-mutual-independence-2. -/
theorem xor_not_iIndepFun : coins2.PairwiseIndepFun xorFam ∧ ¬ coins2.iIndepFun xorFam :=
  ⟨xor_pairwiseIndepFun, fun h => xor_kWiseIndepFun_two_not_three.2 (h 3)⟩

/-- Instance of `nt-def-mutual-independence-2`: the two coordinates of a pair of fair coins
are mutually independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-mutual-independence-2. -/
theorem proj_iIndepFun : coins2.iIndepFun proj := by
  intro k s hs J hJ
  clear hs hJ
  refine (uniform_biInter_iff (fun j ω => proj j ω = s j) J).2 ?_
  revert s J
  decide +kernel

end ProbabilityFiniteIndependenceSanity
