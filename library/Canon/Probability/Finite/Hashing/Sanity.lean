import Canon.Probability.Finite.Hashing

open scoped ENNReal
open Finset PMF ProbabilityTheory

namespace ProbabilityFiniteHashingSanity

variable {Ω ι : Type*}

lemma uniform_toOuterMeasure_setOf [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] :
    (uniformOfFintype Ω).toOuterMeasure {ω | p ω} =
      ((univ.filter p).card : ℝ≥0∞) / Fintype.card Ω := by
  rw [toOuterMeasure_uniformOfFintype_apply, ← Set.toFinset_card, Set.toFinset_ofPred]

lemma natCast_div_le_div_iff (a n b c : ℕ) (hn : n ≠ 0) (hc : c ≠ 0) :
    (a : ℝ≥0∞) / n ≤ (b : ℝ≥0∞) / c ↔ a * c ≤ b * n := by
  have hn' : (n : NNReal) ≠ 0 := by exact_mod_cast hn
  have hc' : (c : NNReal) ≠ 0 := by exact_mod_cast hc
  rw [← ENNReal.coe_natCast a, ← ENNReal.coe_natCast n, ← ENNReal.coe_natCast b,
    ← ENNReal.coe_natCast c, ← ENNReal.coe_div hn', ← ENNReal.coe_div hc', ENNReal.coe_le_coe,
    div_le_div_iff₀ (pos_iff_ne_zero.2 hn') (pos_iff_ne_zero.2 hc')]
  norm_cast

lemma uniform_setOf_le_inv_iff [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) [DecidablePred p]
    (c : ℕ) (hc : c ≠ 0) :
    (uniformOfFintype Ω).toOuterMeasure {ω | p ω} ≤ (c : ℝ≥0∞)⁻¹ ↔
      (univ.filter p).card * c ≤ Fintype.card Ω := by
  have h := natCast_div_le_div_iff (univ.filter p).card (Fintype.card Ω) 1 c
    Fintype.card_ne_zero hc
  rwa [Nat.cast_one, one_div, one_mul, ← uniform_toOuterMeasure_setOf] at h

lemma inv_div_natCast (a c : ℕ) : (a : ℝ≥0∞)⁻¹ / c = ((a * c : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [div_eq_mul_inv, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top c)) (Or.inl (ENNReal.natCast_ne_top a))]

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

lemma pairwiseIndepSet_iff (P : PMF Ω) (A : ι → Set Ω) :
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
        simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.mem_univ]
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (show J.card = 1 by omega)
        rw [Finset.set_biInter_singleton, Finset.prod_singleton]
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (show J.card = 2 by omega)
      rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair hab]
      exact h a b hab

lemma toOuterMeasure_preimage_singleton {γ : Type*} (P : PMF Ω) (f : Ω → γ) (c : γ) :
    P.toOuterMeasure (f ⁻¹' {c}) = P.map f c := by
  rw [← toOuterMeasure_apply_singleton (P.map f) c, toOuterMeasure_map_apply]

lemma prob_eq_of_isUniform {R T : Type*} [Fintype R] [Nonempty R] [Fintype T] (f : R → T)
    (h : (uniformOfFintype R).IsUniform f univ) (t : T) :
    (uniformOfFintype R).toOuterMeasure (f ⁻¹' {t}) = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  obtain ⟨hs, hf⟩ := h
  rw [toOuterMeasure_preimage_singleton, hf, uniformOfFinset_apply_of_mem _ (mem_univ t),
    card_univ]

lemma isUniform_univ_iff {R T : Type*} [Fintype R] [Nonempty R] [Fintype T] [Nonempty T]
    [DecidableEq T] (f : R → T) :
    (uniformOfFintype R).IsUniform f univ ↔
      ∀ t, (univ.filter fun r => f r = t).card * Fintype.card T = Fintype.card R := by
  have key : ∀ t, (uniformOfFintype R).map f t =
      ((univ.filter fun r => f r = t).card : ℝ≥0∞) / Fintype.card R := fun t => by
    rw [← toOuterMeasure_preimage_singleton]
    exact uniform_toOuterMeasure_setOf (fun r => f r = t)
  have hT : (Fintype.card T : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hR : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have conv : ∀ t, ((univ.filter fun r => f r = t).card : ℝ≥0∞) / Fintype.card R =
      (Fintype.card T : ℝ≥0∞)⁻¹ ↔
        (univ.filter fun r => f r = t).card * Fintype.card T = Fintype.card R := fun t => by
    rw [inv_eq_one_div, ENNReal.div_eq_div_iff hT (ENNReal.natCast_ne_top _) hR
      (ENNReal.natCast_ne_top _), mul_one]
    norm_cast
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hs, h⟩ t
    have ht : (uniformOfFintype R).map f t = uniformOfFinset univ hs t := by rw [h]
    rw [key, uniformOfFinset_apply_of_mem _ (mem_univ t), card_univ] at ht
    exact (conv t).1 ht
  · intro h
    refine ⟨univ_nonempty, ?_⟩
    ext t
    rw [key, uniformOfFinset_apply_of_mem _ (mem_univ t), card_univ]
    exact (conv t).2 (h t)

/-- The affine family `x ↦ a x + b` on `ℤ/2ℤ`, with key `(a, b)`. -/
def affine (r : ZMod 2 × ZMod 2) (x : ZMod 2) : ZMod 2 := r.1 * x + r.2

/-- The constant family on `ℤ/2ℤ`: every key hashes every input to `0`. -/
def constFam (_ : ZMod 2) (_ : ZMod 2) : ZMod 2 := 0

/-- The family on `ℤ/2ℤ` that hashes every input to the key itself. -/
def keyFam (r : ZMod 2) (_ : ZMod 2) : ZMod 2 := r

/-- Two balls thrown as one: both land in the bin given by one fair coin. -/
def copies (_ : Fin 2) (ω : Bool) : Bool := ω

/-- Three balls on a one-point sample space: balls `0, 1` land in bin `true`, ball `2` in
bin `false`. -/
def threeBalls (i : Fin 3) (_ : Unit) : Bool := ![true, true, false] i

/-- Test of `nt-def-pairwise-independent-hash-family` (the affine family `a x + b` of
Example 8.38, for `p = 2`): the family `x ↦ a x + b` on `ℤ/2ℤ` with key `(a, b)` is pairwise
independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
theorem affine_isPairwiseIndepHashFamily : IsPairwiseIndepHashFamily affine := by
  refine ⟨fun s => (isUniform_univ_iff _).2 ?_, ?_⟩
  · revert s
    decide +kernel
  · intro s _
    refine (pairwiseIndepSet_iff _ _).2 fun i j hij => ?_
    refine (uniform_indepSet_iff (fun r => affine r i = s i) (fun r => affine r j = s j)).2 ?_
    generalize s i = a
    generalize s j = b
    revert i j a b
    decide +kernel

/-- Non-instance of `nt-def-pairwise-independent-hash-family`: the constant family on `ℤ/2ℤ` is
not pairwise independent. Its values are (trivially) independent random variables, but not
uniformly distributed over `T`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
theorem not_isPairwiseIndepHashFamily_const : ¬ IsPairwiseIndepHashFamily constFam := by
  rintro ⟨h, -⟩
  have h1 := (isUniform_univ_iff _).1 (h 0) 1
  revert h1
  decide +kernel

/-- Non-instance of `nt-def-pairwise-independent-hash-family`: the family `Φ_r(s) = r` on
`ℤ/2ℤ` is not pairwise independent. Each `Φ_H(s)` is uniform over `T`, but `Φ_H(0) = Φ_H(1)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
theorem not_isPairwiseIndepHashFamily_key : ¬ IsPairwiseIndepHashFamily keyFam := by
  rintro ⟨-, h⟩
  have hs : (id : ZMod 2 → ZMod 2) ∈ ProbabilityTheory.assignments (Function.swap keyFam) :=
    Set.mem_univ_pi.2 fun i => Set.mem_range.2 ⟨i, rfl⟩
  have h2 := (uniform_indepSet_iff (fun r => keyFam r 0 = id 0) (fun r => keyFam r 1 = id 1)).1
    ((pairwiseIndepSet_iff _ _).1 (h _ hs) 0 1 (by decide))
  revert h2
  decide +kernel

/-- Degenerate case of `nt-def-pairwise-independent-hash-family`: with no inputs (`S` empty)
every family is pairwise independent; there is no hash value to be uniform and no pair of
inputs to be independent.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
theorem isPairwiseIndepHashFamily_of_isEmpty {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype T] [IsEmpty S] (Φ : R → S → T) : IsPairwiseIndepHashFamily Φ :=
  ⟨isEmptyElim, fun _ _ => (pairwiseIndepSet_iff _ _).2 fun i => isEmptyElim i⟩

/-- Test of `nt-def-pairwise-independent-hash-family` (Theorem 8.25, on the affine family of
Example 8.38 for `p = 2`): for the pairwise independent family `x ↦ a x + b` on `ℤ/2ℤ`, the
collision probability `P[Φ_H(s) = Φ_H(s')]` of two distinct inputs is exactly `1/|T| = 1/2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
theorem affine_collision_eq (s s' : ZMod 2) (h : s ≠ s') :
    (uniformOfFintype (ZMod 2 × ZMod 2)).toOuterMeasure {r | affine r s = affine r s'} = 2⁻¹ := by
  have hc : (univ.filter fun r => affine r s = affine r s').card * Fintype.card (ZMod 2) =
      Fintype.card (ZMod 2 × ZMod 2) := by
    revert s s'
    decide +kernel
  rw [uniform_toOuterMeasure_setOf, show (2 : ℝ≥0∞)⁻¹ = ((1 : ℕ) : ℝ≥0∞) /
    ((Fintype.card (ZMod 2) : ℕ) : ℝ≥0∞) by rw [ZMod.card, Nat.cast_one, Nat.cast_ofNat, one_div]]
  apply le_antisymm
  · exact (natCast_div_le_div_iff _ _ _ _ Fintype.card_ne_zero Fintype.card_ne_zero).2
      (by rw [one_mul, hc])
  · exact (natCast_div_le_div_iff _ _ _ _ Fintype.card_ne_zero Fintype.card_ne_zero).2
      (by rw [one_mul, hc])

/-- The affine family `x ↦ a x + b` on `ℤ/2ℤ` is
universal. Its collision probability for `0 ≠ 1` is exactly `1/|T| = 1/2`, the bound with
equality, and exceeds `1/|R| = 1/4`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-universal-hash-family. -/
theorem affine_isUniversalHashFamily : IsUniversalHashFamily affine := by
  intro s s' _
  refine (uniform_setOf_le_inv_iff (fun r => affine r s = affine r s') _
    Fintype.card_ne_zero).2 ?_
  revert s s'
  decide +kernel

/-- Non-instance of `nt-def-universal-hash-family`: the constant family on `ℤ/2ℤ` is not
universal; its collision probability is `1 > 1/2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-universal-hash-family. -/
theorem not_isUniversalHashFamily_const : ¬ IsUniversalHashFamily constFam := by
  intro h
  have h1 := (uniform_setOf_le_inv_iff (fun r => constFam r 0 = constFam r 1) _
    Fintype.card_ne_zero).1 (h 0 1 (by decide))
  revert h1
  decide +kernel

/-- Degenerate case of `nt-def-universal-hash-family`: with at most one input there is no pair
`s ≠ s'`, and every family is universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-universal-hash-family. -/
theorem isUniversalHashFamily_of_subsingleton {R S T : Type*} [Fintype R] [Nonempty R]
    [Fintype T] [Subsingleton S] (Φ : R → S → T) : IsUniversalHashFamily Φ :=
  fun s s' h => absurd (Subsingleton.elim s s') h

/-- A family is universal iff it is
`1/|T|`-almost universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-universal-hash-family. -/
theorem isUniversalHashFamily_iff_isAlmostUniversalHashFamily {R S T : Type*} [Fintype R]
    [Nonempty R] [Fintype T] (Φ : R → S → T) :
    IsUniversalHashFamily Φ ↔ IsAlmostUniversalHashFamily (Fintype.card T : ℝ≥0∞)⁻¹ Φ :=
  Iff.rfl

/-- Degenerate case of `nt-def-almost-universal-hash-family`: every family is `1`-almost
universal, since a probability is at most `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-universal-hash-family. -/
theorem isAlmostUniversalHashFamily_one {R S T : Type*} [Fintype R] [Nonempty R] [Fintype T]
    (Φ : R → S → T) : IsAlmostUniversalHashFamily 1 Φ := fun _ _ _ =>
  (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
    ((toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))

/-- Non-instance of `nt-def-almost-universal-hash-family`: the affine family on `ℤ/2ℤ`, whose
collision probability is `1/2`, is not `1/4`-almost universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-universal-hash-family. -/
theorem not_isAlmostUniversalHashFamily_affine_quarter :
    ¬ IsAlmostUniversalHashFamily ((4 : ℕ) : ℝ≥0∞)⁻¹ affine := by
  intro h
  have h1 := (uniform_setOf_le_inv_iff (fun r => affine r 0 = affine r 1) 4
    (by decide)).1 (h 0 1 (by decide))
  revert h1
  decide +kernel

/-- Test of `nt-def-almost-strongly-universal-hash-family` (Exercise 8.54(b), one
direction): a pairwise independent family is `1/|T|`-almost strongly universal, since
`P[Φ_H(s) = t ∧ Φ_H(s') = t'] = (1/|T|)(1/|T|)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-strongly-universal-hash-family. -/
theorem isAlmostStronglyUniversalHashFamily_of_isPairwiseIndepHashFamily {R S T : Type*}
    [Fintype R] [Nonempty R] [Fintype T] (Φ : R → S → T) (h : IsPairwiseIndepHashFamily Φ) :
    IsAlmostStronglyUniversalHashFamily (Fintype.card T : ℝ≥0∞)⁻¹ Φ := by
  classical
  obtain ⟨hu, hi⟩ := h
  refine ⟨hu, fun s s' hss' t t' => ?_⟩
  have hrange : ∀ j u, u ∈ Set.range (Function.swap Φ j) := by
    intro j u
    by_contra hn
    have h0 := prob_eq_of_isUniform _ (hu j) u
    rw [Set.preimage_singleton_eq_empty.2 hn, MeasureTheory.measure_empty] at h0
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _) h0.symm
  obtain ⟨a, has, has'⟩ : ∃ a : S → T, a s = t ∧ a s' = t' :=
    ⟨fun j => if j = s' then t' else t, if_neg hss', if_pos rfl⟩
  have ha : a ∈ ProbabilityTheory.assignments (Function.swap Φ) :=
    Set.mem_univ_pi.2 fun j => hrange j (a j)
  have h2 := hi a ha {s, s'} (Finset.card_pair hss').le
  rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair hss', has,
    has', prob_eq_of_isUniform _ (hu s), prob_eq_of_isUniform _ (hu s')] at h2
  have hset : {r | Φ r s = t ∧ Φ r s' = t'} =
      Function.swap Φ s ⁻¹' {t} ∩ Function.swap Φ s' ⁻¹' {t'} := rfl
  simp only [hset, h2, div_eq_mul_inv, le_refl]

/-- Non-instance of `nt-def-almost-strongly-universal-hash-family`: the constant family on
`ℤ/2ℤ` is not `ε`-almost strongly universal for any `ε`, because `Φ_H(s)` is not uniform.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-strongly-universal-hash-family. -/
theorem not_isAlmostStronglyUniversalHashFamily_const (ε : ℝ≥0∞) :
    ¬ IsAlmostStronglyUniversalHashFamily ε constFam := by
  rintro ⟨h, -⟩
  have h1 := (isUniform_univ_iff _).1 (h 0) 1
  revert h1
  decide +kernel

/-- Non-instance of `nt-def-almost-strongly-universal-hash-family`: the family `Φ_r(s) = r` on
`ℤ/2ℤ` is not `1/|T|`-almost strongly universal: `P[Φ_H(0) = 0 ∧ Φ_H(1) = 0] = 1/2`, which
exceeds `(1/2)/|T| = 1/4`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-strongly-universal-hash-family. -/
theorem not_isAlmostStronglyUniversalHashFamily_key :
    ¬ IsAlmostStronglyUniversalHashFamily (Fintype.card (ZMod 2) : ℝ≥0∞)⁻¹ keyFam := by
  rintro ⟨-, h⟩
  have h1 := h 0 1 (by decide) 0 0
  rw [inv_div_natCast] at h1
  have h2 := (uniform_setOf_le_inv_iff (fun r => keyFam r 0 = 0 ∧ keyFam r 1 = 0) _
    (by decide)).1 h1
  revert h2
  decide +kernel

/-- Instance of `nt-con-balls-into-bins`: two balls thrown as one (both land in the bin given
by one fair coin) form a balls-and-bins model; no independence of the balls is required.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered
(model setup).
Catalogue: nt-con-balls-into-bins. -/
theorem isBallsIntoBins_copies : (uniformOfFintype Bool).IsBallsIntoBins copies := by
  intro i
  refine (isUniform_univ_iff _).2 ?_
  revert i
  decide +kernel

/-- Non-instance of `nt-con-balls-into-bins`: a ball that always lands in the bin `true` of two
bins is not uniform over the bins, although it is uniform over its own image.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered
(model setup).
Catalogue: nt-con-balls-into-bins. -/
theorem not_isBallsIntoBins_const :
    ¬ (uniformOfFintype Bool).IsBallsIntoBins fun (_ : Fin 1) (_ : Bool) => true := by
  intro h
  have h1 := (isUniform_univ_iff _).1 (h 0) false
  revert h1
  decide +kernel

/-- Degenerate case of `nt-con-balls-into-bins`: with no balls (`I` empty) every family is a
balls-and-bins model, whatever the set `S` of bins, the empty set of bins included.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered
(model setup).
Catalogue: nt-con-balls-into-bins. -/
theorem isBallsIntoBins_of_isEmpty {I S : Type*} [Fintype S] [IsEmpty I] (P : PMF Ω)
    (X : I → Ω → S) : P.IsBallsIntoBins X :=
  isEmptyElim

/-- Test of `nt-def-collision-event-balls-into-bins` (pigeonhole): with more balls than bins
the collision event is the whole sample space, so it occurs with probability `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-collision-event-balls-into-bins. -/
theorem toOuterMeasure_collisionEvent_of_card_lt {I S : Type*} [Fintype I] [Fintype S]
    (P : PMF Ω) (X : I → Ω → S) (h : Fintype.card S < Fintype.card I) :
    collisionEvent X = Set.univ ∧ P.toOuterMeasure (collisionEvent X) = 1 := by
  have hu : collisionEvent X = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => X i ω) h
    exact ⟨i, j, hij, he⟩
  refine ⟨hu, ?_⟩
  rw [hu, toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- Degenerate case of `nt-def-collision-event-balls-into-bins`: a single ball (or none) never
collides; the collision event needs two distinct balls.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-collision-event-balls-into-bins. -/
theorem collisionEvent_of_subsingleton {I S : Type*} [Subsingleton I] (X : I → Ω → S) :
    collisionEvent X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω => ?_
  rintro ⟨i, j, hij, -⟩
  exact hij (Subsingleton.elim i j)

/-- Characterisation of `nt-def-collision-event-balls-into-bins`: two identical balls collide
at every outcome.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-collision-event-balls-into-bins. -/
theorem collisionEvent_copies : collisionEvent copies = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨0, 1, by decide, rfl⟩

/-- With balls `0, 1` in bin `true` and ball
`2` in bin `false`, the bin loads are `N_true = 2` and `N_false = 1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
theorem binLoad_threeBalls : binLoad threeBalls true () = 2 ∧ binLoad threeBalls false () = 1 := by
  decide +kernel

/-- Characterisation of `nt-def-maximum-load-balls-into-bins`: every ball lands in exactly one
bin, so the bin loads sum to the number of balls, `Σ_s N_s = |I|`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
theorem sum_binLoad {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (X : I → Ω → S)
    (ω : Ω) : ∑ s, binLoad X s ω = Fintype.card I :=
  (Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.2 (mem_univ (X i ω))).symm

/-- With bin loads `2` and `1` the maximum
bin load is `2`, not the total `3` nor the minimum `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
theorem maxLoad_threeBalls : maxLoad threeBalls () = 2 := by
  decide +kernel

/-- Characterisation of `nt-def-maximum-load-balls-into-bins`: when every ball lands in the same
bin, the maximum load is the number of balls, whatever the number of bins.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
theorem maxLoad_const {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (s₀ : S) (ω : Ω) :
    maxLoad (fun (_ : I) (_ : Ω) => s₀) ω = Fintype.card I := by
  apply le_antisymm
  · exact Finset.sup_le fun s _ => (Finset.card_filter_le _ _).trans Finset.card_univ.le
  · refine le_trans ?_ (Finset.le_sup (f := fun s => binLoad (fun (_ : I) (_ : Ω) => s₀) s ω)
      (Finset.mem_univ s₀))
    simp only [binLoad, filter_true, card_univ, le_refl]

/-- Degenerate case of `nt-def-maximum-load-balls-into-bins`: with no balls the maximum load is
`0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
theorem maxLoad_of_isEmpty {I S : Type*} [Fintype I] [IsEmpty I] [Fintype S] [DecidableEq S]
    (X : I → Ω → S) (ω : Ω) : maxLoad X ω = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by
    simp only [binLoad, univ_eq_empty, filter_empty, card_empty, le_refl])

end ProbabilityFiniteHashingSanity
