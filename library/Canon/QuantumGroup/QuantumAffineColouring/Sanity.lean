/-
Tests for coloured polynomials and the states of the algorithm.
-/
import Canon.QuantumGroup.QuantumAffineAlgorithm.Sanity
import Canon.QuantumGroup.QuantumAffineColouring
import Mathlib.Tactic.FinCases

/-!
# Tests for coloured polynomials

Two nodes and powers of one variable: a monomial that is short at a node is admissible only if it
is dominant there, colours stay below the coefficient, and only monomials that occur count as
expanded.  The two states after the start of the run of quantum affine `sl(2)` from `Y_a` are
built and shown to be its expansions, and in the states that runs reach the coefficient of a
monomial below the first is its largest colour, which expanded monomials have at every node.
-/

namespace QuantumGroup

namespace QuantumAffineColouringSanity

open _root_.QuantumAffine.Algorithm

/-- The monomial `Y_{0,1}^k` on two nodes. -/
noncomputable def power (k : ℤ) : Fin 2 × ℂˣ →₀ ℤ := Finsupp.single (0, 1) k

/-- Different powers are different monomials. -/
theorem power_ne {k l : ℤ} (h : k ≠ l) : power k ≠ power l :=
  fun e => h (Finsupp.single_injective _ e)

/-- The negative power is dominant exactly at the node without that variable. -/
theorem isDominantAt_power_neg :
    QuantumAffine.IsDominantAt 1 (power (-1)) ∧
      ¬ QuantumAffine.IsDominantAt 0 (power (-1)) := by
  refine ⟨fun a => ?_, fun h => ?_⟩
  · simp [power]
  · have := h 1
    simp [power] at this

/-- The start is the first monomial once, uncoloured, with nothing expanded. -/
theorem start_values :
    (start (power 3)).s (power 3) = 1 ∧ (start (power 3)).s (power 2) = 0 ∧
      (start (power 3)).c 1 (power 3) = 0 ∧ (start (power 3)).done = ∅ := by
  refine ⟨Finsupp.single_eq_same, Finsupp.single_eq_of_ne (power_ne (by decide)), rfl, rfl⟩

/-- The start is the coloured polynomial `1 · m` with colours zero: it is admissible at `m` exactly
when `m` is dominant at both nodes. -/
theorem start_admissible_iff (m : Fin 2 × ℂˣ →₀ ℤ) :
    (start m).toColouredPolynomial.IsAdmissibleAt m ↔
      ∀ i, QuantumAffine.IsDominantAt i m :=
  ⟨fun h i => h i (by simp [start]), fun h i _ => h i⟩

/-- A monomial that does not occur has no colour. -/
theorem colour_eq_zero_of_absent (P : ColouredPolynomial (Fin 2)) (i : Fin 2)
    (n : Fin 2 × ℂˣ →₀ ℤ) (h : P.s n = 0) : P.c i n = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ P.c_le i n)

/-- A monomial of coefficient one is coloured once or not at all at each node. -/
theorem colour_of_coefficient_one (P : ColouredPolynomial (Fin 2)) (i : Fin 2)
    (n : Fin 2 × ℂˣ →₀ ℤ) (h : P.s n = 1) : P.c i n = 0 ∨ P.c i n = 1 :=
  Nat.le_one_iff_eq_zero_or_eq_one.1 (h ▸ P.c_le i n)

/-- One monomial of coefficient `s`, with colour `s` at the node `full` and zero at the other. -/
noncomputable def oneMonomial (m : Fin 2 × ℂˣ →₀ ℤ) (s : ℕ) (full : Fin 2) :
    ColouredPolynomial (Fin 2) where
  s := Finsupp.single m s
  c i n := if i = full then (Finsupp.single m s) n else 0
  c_le i n := by split <;> simp

/-- `Y_{0,1}⁻¹` is admissible when it came from the node `0`, where it is not dominant, and not
admissible when it came from the node `1` only. -/
theorem isAdmissibleAt_examples :
    (oneMonomial (power (-1)) 1 0).IsAdmissibleAt (power (-1)) ∧
      ¬ (oneMonomial (power (-1)) 1 1).IsAdmissibleAt (power (-1)) := by
  refine ⟨fun i hi => ?_, fun h => isDominantAt_power_neg.2 (h 0 (by simp [oneMonomial]))⟩
  fin_cases i
  · simp [oneMonomial] at hi
  · exact isDominantAt_power_neg.1

/-- A dominant monomial is admissible whatever its colours are. -/
theorem isAdmissibleAt_dominant :
    (oneMonomial (power 2) 5 0).IsAdmissibleAt (power 2) ∧
      (oneMonomial (power 2) 5 1).IsAdmissibleAt (power 2) := by
  have h : ∀ i, QuantumAffine.IsDominantAt i (power 2) := fun i a => by
    rw [power, Finsupp.single_apply]
    split <;> norm_num
  exact ⟨fun i _ => h i, fun i _ => h i⟩

/-- A state counts only monomials that occur as expanded: no state has zero coefficient at an
expanded monomial. -/
theorem done_occurs_of_state (S : State (Fin 2)) (n : Fin 2 × ℂˣ →₀ ℤ) (h : S.s n = 0) :
    n ∉ S.done :=
  fun hn => S.done_occurs n hn h

/-- No state has expanded more monomials than its polynomial has. -/
theorem card_done_le (S : State (Fin 2)) : S.done.card ≤ S.s.support.card :=
  Finset.card_le_card fun n hn => Finsupp.mem_support_iff.2 (S.done_occurs n hn)

/-- `Y_{0,1}⁻¹` coloured at the first node and expanded: a state other than a start. -/
noncomputable def expandedState : State (Fin 2) where
  toColouredPolynomial := oneMonomial (power (-1)) 1 0
  done := {power (-1)}
  done_occurs n hn := by simp [oneMonomial, Finset.mem_singleton.1 hn]

/-- A state keeps the colours apart from the set of expanded monomials. -/
theorem expandedState_values :
    expandedState.done = {power (-1)} ∧ expandedState.c 1 (power (-1)) = 0 := by
  simp [expandedState, oneMonomial]

/-- States are equal when their coefficients, colours and expanded monomials are. -/
theorem state_ext {I : Type} {S T : State I} (hs : S.s = T.s) (hc : S.c = T.c)
    (hd : S.done = T.done) : S = T := by
  obtain ⟨⟨s, c, h⟩, d, h'⟩ := S
  obtain ⟨⟨t, e, g⟩, f, g'⟩ := T
  subst hs hc hd
  rfl

/-- The monomial `Y_a` of quantum affine `sl(2)`. -/
noncomputable def variableY (a : ℂˣ) : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1

/-- The monomial `Y_{a q²}⁻¹`, which is `Y_a A_{a q}⁻¹`. -/
noncomputable def lowerY (a q : ℂˣ) : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1)

/-- The two monomials differ. -/
theorem lowerY_ne (a q : ℂˣ) : lowerY a q ≠ variableY a := fun h => by
  have := congrFun (congrArg _root_.QuantumAffine.monomialWeight h) 0
  simp [lowerY, variableY, _root_.QuantumAffine.monomialWeight_single] at this

/-- After `Y_a` is expanded in all directions: `Y_a + Y_{a q²}⁻¹`, both coloured once, the first
expanded. -/
noncomputable def afterVariable (a q : ℂˣ) : State (Fin 1) where
  s := Finsupp.single (variableY a) 1 + Finsupp.single (lowerY a q) 1
  c _ n := (Finsupp.single (variableY a) (1 : ℕ) + Finsupp.single (lowerY a q) 1 :
    (Fin 1 × ℂˣ →₀ ℤ) →₀ ℕ) n
  c_le _ _ := le_rfl
  done := {variableY a}
  done_occurs n hn := by simp [Finset.mem_singleton.1 hn]

/-- After both monomials are expanded. -/
noncomputable def afterBoth (a q : ℂˣ) : State (Fin 1) where
  toColouredPolynomial := (afterVariable a q).toColouredPolynomial
  done := {lowerY a q, variableY a}
  done_occurs n hn := by
    rcases Finset.mem_insert.1 hn with rfl | h
    · simp [afterVariable]
    · exact (afterVariable a q).done_occurs n (by exact h)

/-- The state after the start is the expansion of the start at `Y_a`; the next is the expansion of
that one at `Y_{a q²}⁻¹`, which is admissible without being dominant, and it is the first
finished one. -/
theorem states_slTwo (a q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    QuantumAffine.IsExpansion (CartanDatum.typeA 1) q (start (variableY a)) (variableY a)
        (afterVariable a q) ∧
      QuantumAffine.IsExpansion (CartanDatum.typeA 1) q (afterVariable a q) (lowerY a q)
        (afterBoth a q) ∧
      ¬ (afterVariable a q).IsFinished ∧ (afterBoth a q).IsFinished := by
  classical
  have hr : QuantumAffine.qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [QuantumAffine.qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  have hne := lowerY_ne a q
  have hlt : variableY a - QuantumAffine.aExponent (CartanDatum.typeA 1) q 0 (a * q) =
      lowerY a q := by
    rw [QuantumAffineQCharacterSanity.aExponent_slTwo, variableY, lowerY, mul_inv_cancel_right,
      mul_assoc, ← pow_two, Finsupp.single_neg]
    abel
  have hexp : QuantumAffine.IsSl2Expansion (CartanDatum.typeA 1) q 0 (variableY a)
      (Finsupp.single (variableY a) 1 + Finsupp.single (lowerY a q) 1) := by
    have := QuantumAffineAlgorithmSanity.isSl2Expansion_single (CartanDatum.typeA 1) q 0 a
      (by rwa [hr])
    simp only [hr] at this
    rwa [show Finsupp.single ((0 : Fin 1), a) (1 : ℤ) = variableY a from rfl, hlt] at this
  have hfull : ∀ i, ¬ (afterVariable a q).c i (lowerY a q) < (afterVariable a q).s (lowerY a q) :=
    fun i => by simp [afterVariable]
  refine ⟨⟨fun j _ => ?_, ?_, fun _ => _, fun j _ => Fin.eq_zero j ▸ hexp, ?_⟩,
    ⟨fun i hi => absurd hi (hfull i), ?_, fun _ => 0, fun i hi => absurd hi (hfull i), ?_⟩,
    fun h => ?_, fun n hn => ?_⟩
  · exact Fin.eq_zero j ▸ hexp.1
  · simp [start]
  · refine state_ext (Finsupp.ext fun n => ?_) (funext fun i => funext fun n => ?_) ?_
    · by_cases hn : n = variableY a
      · simp [hn, afterVariable, start, State.process, hne.symm]
      · simp [hn, afterVariable, start, State.process, State.newColour,
          Finsupp.single_eq_of_ne hn]
    · by_cases hn : n = variableY a
      · simp [hn, afterVariable, start, State.process, State.newColour, hne.symm]
      · simp [hn, afterVariable, start, State.process, State.newColour,
          Finsupp.single_eq_of_ne hn]
    · simp [afterVariable, start, State.process]
  · simp [afterVariable]
  · refine state_ext (Finsupp.ext fun n => ?_) (funext fun i => funext fun n => ?_) ?_
    · by_cases hn : n = lowerY a q
      · simp [hn, afterBoth, afterVariable, State.process]
      · simp [hn, afterBoth, afterVariable, State.process, State.newColour]
    · by_cases hn : n = lowerY a q
      · simp [hn, afterBoth, afterVariable, State.process, State.newColour]
      · simp [hn, afterBoth, afterVariable, State.process, State.newColour]
    · simp [afterBoth, afterVariable, State.process]
  · exact hne (Finset.mem_singleton.1 (h (lowerY a q) (by simp [afterVariable])))
  · change _ ∈ ({lowerY a q, variableY a} : Finset _)
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [afterBoth, afterVariable, Finsupp.single_eq_of_ne h.1,
      Finsupp.single_eq_of_ne h.2] at hn

/-- An expanded monomial need not be dominant: the one that finishes the run from `Y_a`. -/
theorem exists_state_expanded_not_dominant :
    ∃ (S : State (Fin 1)) (n : Fin 1 × ℂˣ →₀ ℤ),
      n ∈ S.done ∧ ¬ QuantumAffine.IsDominant n ∧ S.s n = 1 := by
  refine ⟨afterBoth 1 1, lowerY 1 1, by simp [afterBoth], fun h => ?_, ?_⟩
  · have := h (0, 1 * 1 ^ 2)
    simp [lowerY] at this
  · simp [afterBoth, afterVariable, (lowerY_ne 1 1).symm]

/-- An expanded monomial may occur several times, as monomials of q-characters do. -/
theorem exists_state_expanded_multiple :
    ∃ (S : State (Fin 2)) (n : Fin 2 × ℂˣ →₀ ℤ), n ∈ S.done ∧ S.s n = 2 :=
  ⟨{ toColouredPolynomial := oneMonomial (power 2) 2 0
     done := {power 2}
     done_occurs := fun n hn => by simp [oneMonomial, Finset.mem_singleton.1 hn] },
    power 2, Finset.mem_singleton_self _, by simp [oneMonomial]⟩

/-- In a reached state a monomial below the first has its largest colour as coefficient, an
expanded one has the coefficient as its colour at every node, and as many are expanded as steps
were made. -/
theorem reached_state_colours {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {r : (I → ℤ) → (I → ℤ) → Prop}
    (hr : QuantumAffine.IsWeightOrder C r)
    {top : I × ℂˣ →₀ ℤ} {S : State I} {k : ℕ}
    (h : QuantumAffine.AlgorithmReaches C q r top S k) :
    (∀ n ≠ top, S.s n = Finset.univ.sup fun i => S.c i n) ∧
      (∀ n ∈ S.done, ∀ i, S.c i n = S.s n) ∧ S.done.card = k :=
  ⟨fun _ hn => h.eq_sup_colour hn, fun n hn i => (h.colour_eq_and_downwards hC hq hr hn).1 i,
    (QuantumAffineAlgorithmSanity.algorithm_done C q top h).1⟩

end QuantumAffineColouringSanity

end QuantumGroup
