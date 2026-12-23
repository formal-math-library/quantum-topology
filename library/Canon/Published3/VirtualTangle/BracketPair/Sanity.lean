import Canon.Published3.VirtualTangle.BracketCoeff.Sanity
import Canon.Published3.VirtualTangle.BracketPair
import Canon.Published3.VirtualTangle.Resolution.Sanity

/-!
# Tests for the bracket of a tangle with four ends

* The pair is unique: it consists of the coefficients of two matchings.  It exists for every diagram
  without virtual crossings.
* The pairs of the infinity tangle, of the zero tangle, of a crossing and of two crossings.
* Two strands that pass each other at a virtual crossing have no such pair.
-/

namespace Published3.VirtualTangleDiagram.BracketPairSanity

variable {R : Type*} [CommSemiring R]

/-- The coefficients of a diagram without crossings and without closed curves. -/
theorem bracketCoeff_of_numCrossings_eq_zero {k : ℕ}
    (arcs : BarNatan.ArcDiagram (Fin 0) (fun _ => 4) k) (o : Fin 0 → Bool) (u v δ : R)
    (σ : Fin k → Fin k) : bracketCoeff ⟨0, arcs, o⟩ u v δ σ =
      if stateMatching ⟨0, arcs, o⟩ Fin.elim0 = σ then
        δ ^ (resolution ⟨0, arcs, o⟩ Fin.elim0).loops else 0 := by
  unfold bracketCoeff
  rw [Finset.sum_filter, Fintype.sum_unique]
  simp [stateWeight, Subsingleton.elim _ (Fin.elim0 : Fin 0 → Bool)]

/-- The coefficients of the infinity tangle and of the zero tangle. -/
theorem bracketCoeff_basic (u v δ : R) (σ : Fin 4 → Fin 4) :
    inftyTangle.bracketCoeff u v δ σ = (if ![3, 2, 1, 0] = σ then 1 else 0) ∧
      zeroTangle.bracketCoeff u v δ σ = if ![1, 0, 3, 2] = σ then 1 else 0 := by
  have h1 : stateMatching inftyTangle Fin.elim0 = ![3, 2, 1, 0] ∧
      (resolution inftyTangle Fin.elim0).loops = 0 := by decide +kernel
  have h2 : stateMatching zeroTangle Fin.elim0 = ![1, 0, 3, 2] ∧
      (resolution zeroTangle Fin.elim0).loops = 0 := by decide +kernel
  constructor
  · refine (bracketCoeff_of_numCrossings_eq_zero inftyTangle.arcs inftyTangle.oddOver u v δ σ).trans ?_
    change (if stateMatching inftyTangle Fin.elim0 = σ then
      δ ^ (resolution inftyTangle Fin.elim0).loops else 0) = _
    rw [h1.1, h1.2, pow_zero]
  · refine (bracketCoeff_of_numCrossings_eq_zero zeroTangle.arcs zeroTangle.oddOver u v δ σ).trans ?_
    change (if stateMatching zeroTangle Fin.elim0 = σ then
      δ ^ (resolution zeroTangle Fin.elim0).loops else 0) = _
    rw [h2.1, h2.2, pow_zero]

/-- The bracket of a diagram is a pair when only two matchings have coefficients, and these are the
pair. -/
theorem isBracketPair_iff (D : VirtualTangleDiagram 4) (u v δ a b : R) :
    D.IsBracketPair u v δ a b ↔
      D.bracketCoeff u v δ ![3, 2, 1, 0] = a ∧ D.bracketCoeff u v δ ![1, 0, 3, 2] = b ∧
        ∀ σ, σ ≠ ![3, 2, 1, 0] → σ ≠ ![1, 0, 3, 2] → D.bracketCoeff u v δ σ = 0 := by
  have hn : (![3, 2, 1, 0] : Fin 4 → Fin 4) ≠ ![1, 0, 3, 2] := by decide
  unfold IsBracketPair
  simp only [(bracketCoeff_basic u v δ _).1, (bracketCoeff_basic u v δ _).2]
  constructor
  · intro h
    refine ⟨by rw [h]; simp [hn.symm], by rw [h]; simp [hn], fun σ h1 h2 => ?_⟩
    rw [h]
    simp [h1.symm, h2.symm]
  · rintro ⟨rfl, rfl, h⟩ σ
    by_cases h1 : ![3, 2, 1, 0] = σ
    · subst h1
      simp [hn.symm]
    · by_cases h2 : ![1, 0, 3, 2] = σ
      · subst h2
        simp [hn]
      · simp [h1, h2, h σ (Ne.symm h1) (Ne.symm h2)]

/-- The bracket of every diagram without virtual crossings is a pair. -/
theorem exists_isBracketPair (D : VirtualTangleDiagram 4) (h : D.arcs.IsDrawable) (u v δ : R) :
    ∃ a b, D.IsBracketPair u v δ a b := by
  refine ⟨_, _, (isBracketPair_iff D u v δ _ _).2 ⟨rfl, rfl, fun σ h1 h2 => ?_⟩⟩
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain rfl := (Finset.mem_filter.1 hs).2
  have key : ∀ σ : Fin 4 → Fin 4, (∀ p q, p < q → q < σ p → σ q < σ p) →
      (∀ q, σ (σ q) = q ∧ σ q ≠ q) → σ = ![3, 2, 1, 0] ∨ σ = ![1, 0, 3, 2] := by decide +kernel
  exact ((key _ (Sanity.stateMatching_crossingless D h s)
    (Sanity.stateMatching_stateMatching D s)).elim h1 h2).elim

/-- The pairs of the infinity tangle and of the zero tangle. -/
theorem isBracketPair_basic (u v δ : R) :
    inftyTangle.IsBracketPair u v δ 1 0 ∧ zeroTangle.IsBracketPair u v δ 0 1 :=
  ⟨fun σ => by ring, fun σ => by ring⟩

/-- The pair of a crossing whose over strand has positive slope: the `A`-smoothing gives the
infinity tangle. -/
theorem isBracketPair_one (u v δ : R) : (integerTangle 1).IsBracketPair u v δ u v := by
  have hm : ∀ b : Bool, stateMatching (integerTangle 1) (fun _ => b) =
      if b then ![1, 0, 3, 2] else ![3, 2, 1, 0] := by decide +kernel
  have hl : ∀ b : Bool, (resolution (integerTangle 1) fun _ => b).loops = 0 := by decide +kernel
  intro σ
  rw [(bracketCoeff_basic u v δ σ).1, (bracketCoeff_basic u v δ σ).2]
  refine (BracketCoeffSanity.bracketCoeff_one (integerTangle 1).arcs (integerTangle 1).oddOver
    u v δ σ).trans ?_
  change (if stateMatching (integerTangle 1) (fun _ => false) = σ then
      u * δ ^ (resolution (integerTangle 1) fun _ => false).loops else 0) +
    (if stateMatching (integerTangle 1) (fun _ => true) = σ then
      v * δ ^ (resolution (integerTangle 1) fun _ => true).loops else 0) = _
  rw [hm, hm, hl, hl]
  simp

/-- The coefficients of a diagram with two crossings. -/
theorem bracketCoeff_two {k : ℕ} (arcs : BarNatan.ArcDiagram (Fin 2) (fun _ => 4) k)
    (o : Fin 2 → Bool) (u v δ : R) (σ : Fin k → Fin k) : bracketCoeff ⟨2, arcs, o⟩ u v δ σ =
      ((if stateMatching ⟨2, arcs, o⟩ ![false, false] = σ then
        u * u * δ ^ (resolution ⟨2, arcs, o⟩ ![false, false]).loops else 0) +
      if stateMatching ⟨2, arcs, o⟩ ![false, true] = σ then
        u * v * δ ^ (resolution ⟨2, arcs, o⟩ ![false, true]).loops else 0) +
      ((if stateMatching ⟨2, arcs, o⟩ ![true, false] = σ then
        v * u * δ ^ (resolution ⟨2, arcs, o⟩ ![true, false]).loops else 0) +
      if stateMatching ⟨2, arcs, o⟩ ![true, true] = σ then
        v * v * δ ^ (resolution ⟨2, arcs, o⟩ ![true, true]).loops else 0) := by
  have hc : ∀ b b' x : Bool, (Finset.univ.filter fun c : Fin 2 => ![b, b'] c = x).card =
      (if b = x then 1 else 0) + if b' = x then 1 else 0 := by decide
  have hs : ∀ f : (Fin 2 → Bool) → R, ∑ s, f s =
      f ![false, false] + f ![false, true] + (f ![true, false] + f ![true, true]) := fun f => by
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp only [finTwoArrowEquiv_symm_apply]
    abel
  unfold bracketCoeff
  rw [Finset.sum_filter, hs]
  simp [stateWeight, hc, pow_two, mul_comm]

/-- The pair of two crossings in a row, as the formula for the sum of two tangles gives it: from the
pairs `(a, b)` and `(a', b')` it makes `(a b' + b a' + δ a a', b b')`. -/
theorem isBracketPair_two (u v δ : R) :
    (integerTangle 2).IsBracketPair u v δ (u * v + v * u + δ * (u * u)) (v * v) := by
  have hm : ∀ b b' : Bool, stateMatching (integerTangle 2) ![b, b'] =
      if b ∧ b' then ![1, 0, 3, 2] else ![3, 2, 1, 0] := by decide +kernel
  have hl : ∀ b b' : Bool, (resolution (integerTangle 2) ![b, b']).loops =
      if b ∨ b' then 0 else 1 := by decide +kernel
  intro σ
  rw [(bracketCoeff_basic u v δ σ).1, (bracketCoeff_basic u v δ σ).2]
  refine (bracketCoeff_two (integerTangle 2).arcs (integerTangle 2).oddOver u v δ σ).trans ?_
  change ((if stateMatching (integerTangle 2) ![false, false] = σ then
        u * u * δ ^ (resolution (integerTangle 2) ![false, false]).loops else 0) +
      if stateMatching (integerTangle 2) ![false, true] = σ then
        u * v * δ ^ (resolution (integerTangle 2) ![false, true]).loops else 0) +
      ((if stateMatching (integerTangle 2) ![true, false] = σ then
        v * u * δ ^ (resolution (integerTangle 2) ![true, false]).loops else 0) +
      if stateMatching (integerTangle 2) ![true, true] = σ then
        v * v * δ ^ (resolution (integerTangle 2) ![true, true]).loops else 0) = _
  rw [hm, hm, hm, hm, hl, hl, hl, hl]
  by_cases h1 : ![3, 2, 1, 0] = σ <;> by_cases h2 : ![1, 0, 3, 2] = σ <;> simp [h1, h2] <;> ring

/-- Two strands that pass each other at a virtual crossing have no such pair. -/
theorem not_isBracketPair_virtual [Nontrivial R] (u v δ a b : R) :
    ¬ IsBracketPair ⟨0, BarNatan.TangleDiagram.tableArcs 4 0 ![2, 3, 0, 1] (by decide) (by decide),
      Fin.elim0⟩ u v δ a b := by
  intro h
  have := ((isBracketPair_iff _ u v δ a b).1 h).2.2 ![2, 3, 0, 1] (by decide) (by decide)
  rw [bracketCoeff_of_numCrossings_eq_zero, if_pos (by decide +kernel), show (resolution _ _).loops = 0
    by decide +kernel, pow_zero] at this
  exact one_ne_zero this

end Published3.VirtualTangleDiagram.BracketPairSanity
