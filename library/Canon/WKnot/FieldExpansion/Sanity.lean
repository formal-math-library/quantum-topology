import Canon.WKnot.FieldExpansion
import Canon.Lemmas.WKnot.Expansion
import Canon.Lemmas.WKnot.DegreeTwo
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Tests for the expansion of a Gauss diagram over a field

The parts of low degree of the expansion of the kinks and of a diagram with two crossings,
with their coefficients in an arbitrary field of characteristic zero; the expansion is the
rational expansion `WKnot.LongGaussDiagram.expansion` with its scalars extended; it does not
change under the moves of long w-knot diagrams; the sum of the coefficients of its part of
degree `m` is `sl ^ m / m!` for the self-linking number `sl`.
-/

namespace ArrowExpansion.Sanity

open WKnot TensorProduct

/-! ### The diagrams of the tests -/

/-- The Gauss diagram without arrows, of the trivial long knot. -/
def unknot : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink: one positive crossing, visited over and then under. -/
def posKink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A negative kink: one negative crossing, visited over and then under. -/
def negKink : LongGaussDiagram := ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩

/-- A positive kink whose crossing is visited under and then over. -/
def posKinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- Two crossings of opposite signs, each visited once between the two visits of the other:
the first over then under, the second under then over. -/
def crossedPair : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (1, -1), Sum.inr (0, 1), Sum.inl (1, -1)], by decide⟩

/-- The arrow diagram without arrows. -/
def empty : ArrowDiagram := ⟨[], by decide⟩

/-- One arrow, its tail before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- One arrow, its head before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-- Two parallel arrows, both tails before both heads. -/
def parallelPair : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩

/-- Three parallel arrows, the three tails before the three heads. -/
def parallelTriple : ArrowDiagram :=
  ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩

/-- The sum of the coefficients of a combination of arrow diagrams with coefficients in `K`:
the augmentation of the rational space, with scalars extended. -/
noncomputable def coeffSum (K : Type*) [Field K] [CharZero K] : K ⊗[ℚ] ArrowSpace →ₗ[ℚ] K :=
  (TensorProduct.rid ℚ K).toLinearMap ∘ₗ LinearMap.lTensor K ArrowSpace.augmentation

/-- The sum of the coefficients of the diagrams of degree `n` of a combination of arrow
diagrams with coefficients in `K`. -/
noncomputable def degreeSum (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    K ⊗[ℚ] ArrowSpace →ₗ[ℚ] K :=
  (TensorProduct.rid ℚ K).toLinearMap ∘ₗ LinearMap.lTensor K (ArrowSpace.degreeCount n)

theorem coeffSum_tmul (K : Type*) [Field K] [CharZero K] (c : K) (D : ArrowDiagram) :
    coeffSum K (c ⊗ₜ[ℚ] ArrowSpace.of D) = c := by
  simp [coeffSum]

theorem degreeSum_tmul (K : Type*) [Field K] [CharZero K] (n : ℕ) (c : K) (D : ArrowDiagram) :
    degreeSum K n (c ⊗ₜ[ℚ] ArrowSpace.of D) = if D.degree = n then c else 0 := by
  simp only [degreeSum, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ArrowSpace.degreeCount_of]
  split_ifs <;> simp

/-! ### The rational expansion with its scalars extended -/

/-- The term of degree `m` of the rational expansion, as a combination of the cablings. -/
theorem coe_expansion_eq_sum (D : LongGaussDiagram) (m : ℕ) :
    (D.expansion m : ArrowSpace) = ∑ k ∈ Finset.piAntidiag (tails D.word).toFinset m,
      (∏ a ∈ (tails D.word).toFinset, ((a.snd : ℤ) : ℚ) ^ k a / ((k a).factorial : ℚ)) •
        ArrowSpace.of (ArrowDiagram.ofWord (cable k D.word)) := by
  unfold LongGaussDiagram.expansion
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Submodule.coe_smul]
  have hmem : ArrowSpace.of (ArrowDiagram.ofWord (cable k D.word)) ∈ ArrowSpace.degreePart m := by
    have h := ArrowSpace.ofWord_mem_degreePart (valid_flatMap_cableBlock D.valid_word k)
    rw [length_tails_flatMap_cableBlock, ← List.sum_toFinset _ D.valid_word.nodup_tails,
      (Finset.mem_piAntidiag.1 hk).1] at h
    exact h
  rw [ArrowSpace.coe_component_of_mem hmem]

/-- The expansion over `K` is the rational expansion of Bar-Natan and Dancso with its scalars
extended to `K`: each part is the tensor of `1` with the term of the same degree of
`WKnot.LongGaussDiagram.expansion`. -/
theorem ofGaussDiagram_eq_one_tmul_expansion (K : Type*) [Field K] [CharZero K]
    (D : LongGaussDiagram) (m : ℕ) :
    ofGaussDiagram K D m = (1 : K) ⊗ₜ[ℚ] (D.expansion m : ArrowSpace) := by
  rw [coe_expansion_eq_sum, ofGaussDiagram, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    eq_ratCast]
  congr 1
  push_cast
  rfl

/-- Over the rational numbers the expansion is `WKnot.LongGaussDiagram.expansion`, under the
identification of `ℚ ⊗[ℚ] V` with `V`. -/
theorem lid_ofGaussDiagram_rat (D : LongGaussDiagram) (m : ℕ) :
    TensorProduct.lid ℚ ArrowSpace (ofGaussDiagram ℚ D m) = (D.expansion m : ArrowSpace) := by
  rw [ofGaussDiagram_eq_one_tmul_expansion, TensorProduct.lid_tmul, one_smul]

/-- The part of degree `m` is homogeneous of degree `m`: it is the extension of scalars of an
element of the part of degree `m` of the rational space. -/
theorem exists_mem_degreePart (K : Type*) [Field K] [CharZero K] (D : LongGaussDiagram)
    (m : ℕ) : ∃ x ∈ ArrowSpace.degreePart m, ofGaussDiagram K D m = (1 : K) ⊗ₜ[ℚ] x :=
  ⟨_, (D.expansion m).2, ofGaussDiagram_eq_one_tmul_expansion K D m⟩

/-- The expansion over `K` does not change under the moves R1ˢ, R2, R3 and OC of long w-knot
diagrams: it is an invariant of long w-knots. -/
theorem ofGaussDiagram_eq_of_wMove (K : Type*) [Field K] [CharZero K] {G G' : LongGaussDiagram}
    (h : WMove G G') (m : ℕ) : ofGaussDiagram K G m = ofGaussDiagram K G' m := by
  have key : ∀ D : LongGaussDiagram, (D.expansion m : ArrowSpace) = expansionTerm m D.word := by
    intro D
    rw [coe_expansion_eq_sum]
    rfl
  rw [ofGaussDiagram_eq_one_tmul_expansion, ofGaussDiagram_eq_one_tmul_expansion, key, key,
    expansionTerm_eq_of_wMove m h]

/-! ### Values -/

/-- The part of degree `0` of every expansion is the empty diagram, with coefficient `1`. -/
theorem ofGaussDiagram_zero (K : Type*) [Field K] [CharZero K] (D : LongGaussDiagram) :
    ofGaussDiagram K D 0 = (1 : K) ⊗ₜ[ℚ] ArrowSpace.of empty := by
  rw [ofGaussDiagram, Finset.piAntidiag_zero, Finset.sum_singleton]
  have hD : ArrowDiagram.ofWord (cable (0 : ℕ × ℤˣ → ℕ) D.word) = empty := by
    have : cable (0 : ℕ × ℤˣ → ℕ) D.word = [] := by
      unfold cable
      simp
    rw [this]
    decide
  rw [hD]
  simp

/-- The expansion of the diagram without crossings has no part of positive degree. -/
theorem ofGaussDiagram_unknot (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    ofGaussDiagram K unknot m = 0 := by
  have : (tails unknot.word).toFinset = ∅ := by decide
  rw [ofGaussDiagram, this, Finset.piAntidiag_empty_of_ne_zero hm, Finset.sum_empty]

/-- The part of degree one of the expansion of a positive kink is the arrow. -/
theorem ofGaussDiagram_posKink_one (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K posKink 1 = (1 : K) ⊗ₜ[ℚ] ArrowSpace.of arrowRight := by
  have hS : (tails posKink.word).toFinset = {(0, 1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then 1 else 0)
      posKink.word) = arrowRight := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  simp

/-- The part of degree one of the expansion of a negative kink is minus the arrow: a negative
crossing carries the exponential of minus its arrow. -/
theorem ofGaussDiagram_negKink_one (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K negKink 1 = (-1 : K) ⊗ₜ[ℚ] ArrowSpace.of arrowRight := by
  have hS : (tails negKink.word).toFinset = {(0, -1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, -1) then 1 else 0)
      negKink.word) = arrowRight := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  simp

/-- The part of degree two of the expansion of a positive kink is half the diagram with two
parallel arrows. -/
theorem ofGaussDiagram_posKink_two (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K posKink 2 = (1 / 2 : K) ⊗ₜ[ℚ] ArrowSpace.of parallelPair := by
  have hS : (tails posKink.word).toFinset = {(0, 1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then 2 else 0)
      posKink.word) = parallelPair := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  simp

/-- The part of degree two of the expansion of a negative kink is half the diagram with two
parallel arrows as well: the sign is squared. -/
theorem ofGaussDiagram_negKink_two (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K negKink 2 = (1 / 2 : K) ⊗ₜ[ℚ] ArrowSpace.of parallelPair := by
  have hS : (tails negKink.word).toFinset = {(0, -1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, -1) then 2 else 0)
      negKink.word) = parallelPair := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  simp

/-- The part of degree three of the expansion of a negative kink is minus a sixth of the
diagram with three parallel arrows. -/
theorem ofGaussDiagram_negKink_three (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K negKink 3 = (-1 / 6 : K) ⊗ₜ[ℚ] ArrowSpace.of parallelTriple := by
  have hS : (tails negKink.word).toFinset = {(0, -1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, -1) then 3 else 0)
      negKink.word) = parallelTriple := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  have h6 : ((Nat.factorial 3 : ℕ) : K) = 6 := by norm_num [Nat.factorial]
  simp only [if_true, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, h6]
  norm_num

/-- The arrows of the expansion run from the over strand to the under strand: for the kink
visited under and then over, the part of degree one is the arrow with its head first. -/
theorem ofGaussDiagram_posKinkUnder_one (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K posKinkUnder 1 = (1 : K) ⊗ₜ[ℚ] ArrowSpace.of arrowLeft := by
  have hS : (tails posKinkUnder.word).toFinset = {(0, 1)} := by decide
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then 1 else 0)
      posKinkUnder.word) = arrowLeft := by decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_singleton, Finset.prod_singleton, hD]
  simp

/-- The part of degree one of the expansion of the diagram with two crossings of opposite
signs: the arrow of the positive crossing minus the arrow of the negative one. -/
theorem ofGaussDiagram_crossedPair_one (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K crossedPair 1 =
      (1 : K) ⊗ₜ[ℚ] ArrowSpace.of arrowRight + (-1 : K) ⊗ₜ[ℚ] ArrowSpace.of arrowLeft := by
  have hS : (tails crossedPair.word).toFinset = {(0, 1), (1, -1)} := by decide
  have ha : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hD0 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then ((0 : ℕ), (1 : ℕ)).1
      else if t = (1, -1) then ((0 : ℕ), (1 : ℕ)).2 else 0) crossedPair.word) = arrowLeft := by
    decide
  have hD1 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then ((1 : ℕ), (0 : ℕ)).1
      else if t = (1, -1) then ((1 : ℕ), (0 : ℕ)).2 else 0) crossedPair.word) = arrowRight := by
    decide
  rw [ofGaussDiagram, hS, sum_piAntidiag_pair (by decide), ha, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.prod_pair (by decide), Finset.prod_pair (by decide), hD0, hD1,
    add_comm]
  simp

/-- By the RI relation the two arrows of degree one are equal, so the part of degree one of
the expansion of the diagram with two crossings of opposite signs vanishes. -/
theorem ofGaussDiagram_crossedPair_one_eq_zero (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K crossedPair 1 = 0 := by
  have h : ArrowSpace.of arrowRight = ArrowSpace.of arrowLeft :=
    ArrowSpace.of_eq_of_riPair (by decide)
  rw [ofGaussDiagram_crossedPair_one, h, ← TensorProduct.add_tmul]
  simp

/-! ### The expansion tells diagrams apart, and its coefficients -/

/-- The expansion tells the positive kink from the diagram without crossings. -/
theorem ofGaussDiagram_posKink_ne_unknot (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K posKink 1 ≠ ofGaussDiagram K unknot 1 := by
  rw [ofGaussDiagram_posKink_one, ofGaussDiagram_unknot K one_ne_zero]
  intro h
  have := congrArg (coeffSum K) h
  rw [coeffSum_tmul, map_zero] at this
  exact one_ne_zero this

/-- The expansion tells the positive kink from the negative kink. -/
theorem ofGaussDiagram_posKink_ne_negKink (K : Type*) [Field K] [CharZero K] :
    ofGaussDiagram K posKink 1 ≠ ofGaussDiagram K negKink 1 := by
  rw [ofGaussDiagram_posKink_one, ofGaussDiagram_negKink_one]
  intro h
  have := congrArg (coeffSum K) h
  rw [coeffSum_tmul, coeffSum_tmul] at this
  norm_num at this

/-- The sum of the coefficients of the part of degree `m` of the expansion is `sl ^ m / m!`,
where `sl` is the self-linking number of the diagram, the sum of the signs of its crossings:
forgetting the diagrams turns the product of the exponentials into the exponential of the
sum. -/
theorem coeffSum_ofGaussDiagram (K : Type*) [Field K] [CharZero K] (D : LongGaussDiagram)
    (m : ℕ) :
    coeffSum K (ofGaussDiagram K D m) = (D.selfLinking : K) ^ m / (m.factorial : K) := by
  have hsl : (D.selfLinking : K) = ∑ a ∈ (tails D.word).toFinset, ((a.snd : ℤ) : K) := by
    unfold LongGaussDiagram.selfLinking
    rw [← List.sum_toFinset _ D.valid_word.nodup_tails]
    push_cast
    rfl
  rw [ofGaussDiagram, map_sum, hsl, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeffSum_tmul, Finset.prod_div_distrib]
  have hk' := (Finset.mem_piAntidiag.1 hk).1
  have hspec := Nat.multinomial_spec (tails D.word).toFinset k
  rw [hk'] at hspec
  have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hp : (∏ a ∈ (tails D.word).toFinset, ((k a).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hspec' : (∏ a ∈ (tails D.word).toFinset, ((k a).factorial : K)) *
      (Nat.multinomial (tails D.word).toFinset k : K) = (m.factorial : K) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → K) hspec
  field_simp
  rw [← hspec']
  ring

/-- The diagram with two crossings of opposite signs has self-linking number `0`, so the
coefficients of each part of positive degree of its expansion add up to `0`. -/
theorem coeffSum_ofGaussDiagram_crossedPair (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm : m ≠ 0) : coeffSum K (ofGaussDiagram K crossedPair m) = 0 := by
  rw [coeffSum_ofGaussDiagram]
  have : crossedPair.selfLinking = 0 := by decide
  rw [this]
  simp [hm]

/-! ### Values over the rational and the real numbers -/

/-- Over the rational numbers: the part of degree two of the expansion of a positive kink. -/
theorem rat_posKink_two :
    ofGaussDiagram ℚ posKink 2 = (1 / 2 : ℚ) ⊗ₜ[ℚ] ArrowSpace.of parallelPair :=
  ofGaussDiagram_posKink_two ℚ

/-- Over the rational numbers: the part of degree one of the expansion of a negative kink. -/
theorem rat_negKink_one :
    ofGaussDiagram ℚ negKink 1 = (-1 : ℚ) ⊗ₜ[ℚ] ArrowSpace.of arrowRight :=
  ofGaussDiagram_negKink_one ℚ

/-- Over the rational numbers: the part of degree two of the expansion of a negative kink. -/
theorem rat_negKink_two :
    ofGaussDiagram ℚ negKink 2 = (1 / 2 : ℚ) ⊗ₜ[ℚ] ArrowSpace.of parallelPair :=
  ofGaussDiagram_negKink_two ℚ

/-- Over the rational numbers: the part of degree one of the expansion of a positive kink. -/
theorem rat_posKink_one :
    ofGaussDiagram ℚ posKink 1 = (1 : ℚ) ⊗ₜ[ℚ] ArrowSpace.of arrowRight :=
  ofGaussDiagram_posKink_one ℚ

/-- Over the rational numbers: the part of degree zero of the expansion of a positive kink. -/
theorem rat_posKink_zero :
    ofGaussDiagram ℚ posKink 0 = (1 : ℚ) ⊗ₜ[ℚ] ArrowSpace.of empty :=
  ofGaussDiagram_zero ℚ posKink

/-- Over the rational numbers: the coefficients of the part of degree two of the expansion of
the diagram with two crossings of opposite signs add up to `0`. -/
theorem rat_coeffSum_crossedPair_two :
    coeffSum ℚ (ofGaussDiagram ℚ crossedPair 2) = 0 :=
  coeffSum_ofGaussDiagram_crossedPair ℚ two_ne_zero

/-- Over the real numbers: the part of degree three of the expansion of a negative kink. -/
theorem real_negKink_three :
    ofGaussDiagram ℝ negKink 3 = (-1 / 6 : ℝ) ⊗ₜ[ℚ] ArrowSpace.of parallelTriple :=
  ofGaussDiagram_negKink_three ℝ

end ArrowExpansion.Sanity
