import Canon.WKnot.Expansion
import Canon.Lemmas.WKnot.DegreeTwo
import Canon.Lemmas.WKnot.CableOrder
import Canon.Lemmas.WKnot.DegreeThree
import Canon.Lemmas.WKnot.FiniteType
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.ExpansionFormula
import Canon.Lemmas.WKnot.ExpansionTerm
import Canon.Lemmas.WKnot.WeightThree
import Canon.Lemmas.WKnot.WirtingerGroup
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.SpacePolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Tests for the expansion of long w-knots, the wheels and the Alexander polynomial

The ring structure of the graded completion; the arrow and the wheels in low degrees: the
wheel with one spoke vanishes and the wheel with two spokes is the square of the arrow minus
the crossed diagram; the self-linking number, the Alexander polynomial and the expansion on
small diagrams. In degree two the expansion of a diagram with two crossings agrees with
formula (22) of Bar-Natan and Dancso, and in degree three that of a diagram that is not
classical does. The weight system of `Canon.Lemmas.WKnot.WeightSystem` sends the arrow and
the wheels with two and three spokes to the variables `X 0`, `X 1`, `X 2`, so these are
independent up to degree three, in the completion and in the reduced space. The expansion is
an invariant of long w-knots, and its linear extension is an expansion in the sense of
`WKnot.IsExpansion`; the reservoir of a crossing may also be placed with its heads in the
opposite order (`Canon.Lemmas.WKnot.CableOrder`). With the reduction of
`Canon.Lemmas.WKnot.ReducedSpace` every element of the reduced space is the class of exactly
one series of wheels without linear term, and by `Canon.Lemmas.WKnot.ExpansionFormula` the
expansion of a diagram is there the inverse of its Alexander polynomial at `e ^ x`
(formula (23)). The Alexander polynomial of a diagram is the normalised Alexander polynomial of
every space that has the group of the diagram and a normalised Alexander polynomial, as the
complement of a knot has.
-/

namespace WKnot.Expansion.Sanity

open ArrowSpace ArrowSpace.Completion LongGaussDiagram

/-- The diagram with one arrow whose tail comes before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- The diagram with one arrow whose head comes before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-! ### The ring structure of the graded completion -/

theorem one_def : (1 : Completion) = of 1 :=
  rfl

theorem mul_def (a b : Completion) : a * b = Completion.mul a b :=
  rfl

/-- The term of degree `m` of a product is the sum of the products of the terms of degrees
`i` and `j` with `i + j = m`. -/
theorem coe_mul_apply (a b : Completion) (m : ℕ) :
    ((a * b) m : ArrowSpace) = ∑ p ∈ Finset.antidiagonal m, (a p.1 : ArrowSpace) * b p.2 :=
  Completion.coe_mul_apply a b m

theorem coe_one_apply (m : ℕ) : ((1 : Completion) m : ArrowSpace) = if m = 0 then 1 else 0 :=
  coe_of_apply_of_mem one_mem_degreePart m

/-- The powers of an element without term of degree zero start in higher and higher
degrees. -/
theorem pow_apply_of_lt {a : Completion} (ha : a 0 = 0) {n m : ℕ} (h : m < n) :
    (a ^ n) m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    refine Subtype.ext ?_
    rw [pow_succ, coe_mul_apply, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rcases Nat.lt_or_ge p.1 n with h1 | h1
    · rw [ih h1, Submodule.coe_zero, zero_mul]
    · rw [show p.2 = 0 by omega, ha, Submodule.coe_zero, mul_zero]

/-- The exponential series converges in the graded completion on the elements without term
of degree zero: the exponential used for the expansion is the formal one. -/
theorem hasSum_exp {a : Completion} (ha : a 0 = 0) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n) (NormedSpace.exp a) := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n)
      (fun m => ∑ n ∈ Finset.range (m + 1), (((n.factorial : ℚ)⁻¹) • a ^ n) m) := by
    refine hasSum_of_forall_finset fun m => ⟨Finset.range (m + 1), fun n hn => ?_, rfl⟩
    rw [Finset.mem_range, not_lt] at hn
    rw [Completion.smul_apply, pow_apply_of_lt ha (by omega), smul_zero]
  rw [NormedSpace.exp_eq_tsum_rat]
  exact h.summable.hasSum

/-- The term of degree `m` of the exponential of an element without term of degree zero. -/
theorem exp_apply {a : Completion} (ha : a 0 = 0) (m : ℕ) :
    NormedSpace.exp a m = ∑ n ∈ Finset.range (m + 1), (((n.factorial : ℚ)⁻¹) • a ^ n) m := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n)
      (fun m => ∑ n ∈ Finset.range (m + 1), (((n.factorial : ℚ)⁻¹) • a ^ n) m) := by
    refine hasSum_of_forall_finset fun m => ⟨Finset.range (m + 1), fun n hn => ?_, rfl⟩
    rw [Finset.mem_range, not_lt] at hn
    rw [Completion.smul_apply, pow_apply_of_lt ha (by omega), smul_zero]
  rw [(hasSum_exp ha).unique h]

/-! ### The arrow -/

theorem arrow_eq : arrow = of (ArrowSpace.of arrowRight) :=
  congrArg (fun D => of (ArrowSpace.of D)) (by decide)

theorem coe_arrow_apply (m : ℕ) :
    (arrow m : ArrowSpace) = if m = 1 then ArrowSpace.of arrowRight else 0 := by
  rw [arrow_eq]
  exact coe_of_apply_of_mem (of_mem_degreePart arrowRight) m

/-- The term of degree one of the arrow is the class of the diagram with one arrow pointing
to the right. -/
theorem coe_arrow_one :
    (arrow 1 : ArrowSpace) = ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  rw [coe_arrow_apply, if_pos rfl]
  rfl

/-- The arrow pointing to the left has the same class: `D_L = D_R`. -/
theorem coe_arrow_one_eq_left :
    (arrow 1 : ArrowSpace) = ArrowSpace.of ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ := by
  rw [coe_arrow_one]
  exact of_eq_of_riPair (by decide)

/-- The arrow is homogeneous of degree one. -/
theorem arrow_apply_of_ne {m : ℕ} (hm : m ≠ 1) : arrow m = 0 :=
  Subtype.ext (by rw [coe_arrow_apply, if_neg hm]; rfl)

/-- The arrow is not zero. -/
theorem arrow_ne_zero : arrow ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : Completion => (a 1 : ArrowSpace)) h
  simp only [coe_arrow_one] at h1
  exact of_ne_zero _ h1

/-- The part of degree one of the space of arrow diagrams is spanned by the arrow. -/
theorem degreePart_one : degreePart 1 = Submodule.span ℚ {(arrow 1 : ArrowSpace)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rcases ArrowDiagram.word_of_degree_eq_one hD with h | h
    · have : D = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [this, ← coe_arrow_one]; rfl)
    · have : D = ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [this, ← coe_arrow_one_eq_left]; rfl)
  · rintro _ rfl
    exact (arrow 1).2

/-! ### Wheels -/

/-- A word of the wheel with two spokes: at the first vertex the tail comes first, at the
second the head. -/
theorem wheelWord_two :
    wheelWord 2 {0} = [Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 0] := by
  decide

theorem tails_wheelWord (k : ℕ) (s : Finset (Fin k)) :
    tails (wheelWord k s) = (List.finRange k).map (finRotate k) := by
  unfold wheelWord
  rw [tails_flatMap, ← List.flatMap_singleton' ((List.finRange k).map (finRotate k)),
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

theorem heads_wheelWord (k : ℕ) (s : Finset (Fin k)) :
    heads (wheelWord k s) = List.finRange k := by
  unfold wheelWord
  rw [heads_flatMap]
  conv_rhs => rw [← List.flatMap_singleton' (List.finRange k)]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

/-- Every word of a wheel is the word of an arrow diagram. -/
theorem valid_wheelWord (k : ℕ) (s : Finset (Fin k)) : Valid (wheelWord k s) := by
  refine ⟨?_, ?_⟩
  · rw [tails_wheelWord]
    exact (List.nodup_finRange k).map (finRotate k).injective
  · rw [tails_wheelWord, heads_wheelWord]
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k)
      ((List.nodup_finRange k).map (finRotate k).injective)).2 fun i => ?_
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact ⟨(finRotate k).symm i, (finRotate k).apply_symm_apply i⟩

/-- Every diagram of the wheel with `k` spokes has `k` arrows. -/
theorem degree_ofWord_wheelWord (k : ℕ) (s : Finset (Fin k)) :
    (ArrowDiagram.ofWord (wheelWord k s)).degree = k := by
  rw [ArrowDiagram.degree_ofWord (valid_wheelWord k s), tails_wheelWord, List.length_map,
    List.length_finRange]

/-- The wheel with `k` spokes is homogeneous of degree `k`. -/
theorem wheel_apply_of_ne {k m : ℕ} (h : m ≠ k) : wheel k m = 0 := by
  have hmem : (∑ s : Finset (Fin k), ((-1) ^ s.card : ℚ) •
      ArrowSpace.of (ArrowDiagram.ofWord (wheelWord k s))) ∈ degreePart k := by
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have := of_mem_degreePart (ArrowDiagram.ofWord (wheelWord k s))
    rwa [degree_ofWord_wheelWord] at this
  exact Subtype.ext (by rw [wheel, coe_of_apply_of_mem hmem, if_neg h]; rfl)

/-- The wheel with one spoke is the arrow pointing left minus the arrow pointing right, which
vanishes by the RI relation. -/
theorem wheel_one : wheel 1 = 0 := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 1 ∅) = arrowLeft := by decide
  have h1 : ArrowDiagram.ofWord (wheelWord 1 {0}) = arrowRight := by decide
  have hri : ArrowSpace.of arrowRight = ArrowSpace.of arrowLeft := of_eq_of_riPair (by decide)
  rw [wheel, hu, Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, hri]
  simp [of_zero]

/-- The wheel without spokes is the unit, by convention. -/
theorem wheel_zero : wheel 0 = 1 := by
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 0 ∅) = ⟨[], by decide⟩ := by decide
  rw [wheel, hu, Finset.sum_singleton, h0]
  simp only [Finset.card_empty, pow_zero, one_smul]
  rfl

/-- The term of degree two of the wheel with two spokes: of its four diagrams, three are
equal to the square of the arrow and the fourth is the diagram of two crossed arrows with
their heads between their tails. -/
theorem wheel_two_eq :
    wheel 2 = of (ArrowSpace.of arrowRight * ArrowSpace.of arrowRight - ArrowSpace.of crossed) := by
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 2 ∅) =
      ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ := by decide
  have h1 : ArrowDiagram.ofWord (wheelWord 2 {0}) = crossed := by decide
  have h2 : ArrowDiagram.ofWord (wheelWord 2 {1}) =
      ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide
  have h3 : ArrowDiagram.ofWord (wheelWord 2 {0, 1}) =
      ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide
  have hsq : ArrowSpace.of arrowRight * ArrowSpace.of arrowRight =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by
    rw [of_mul_of]
    exact congrArg ArrowSpace.of (by decide)
  obtain ⟨e1, e2, e3⟩ := of_eq_sq_of_mem_wheelTwo
  rw [wheel, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3, e1, e2, e3, hsq]
  congr 1
  simp
  abel

/-- The wheel with two spokes is the square of the arrow minus the diagram of two crossed
arrows with their heads between their tails. -/
theorem wheel_two : wheel 2 = arrow * arrow - of (ArrowSpace.of crossed) := by
  rw [wheel_two_eq, of_sub, of_mul, arrow_eq]
  rfl

/-- The wheel with two spokes is not zero, and it is not a multiple of the square of the
arrow. -/
theorem wheel_two_ne_smul (c : ℚ) : wheel 2 ≠ c • (arrow * arrow) := by
  intro h
  have hm : of (ArrowSpace.of arrowRight) * of (ArrowSpace.of arrowRight) =
      of (ArrowSpace.of arrowRight * ArrowSpace.of arrowRight) := (of_mul _ _).symm
  rw [wheel_two_eq, arrow_eq, hm, ← of_smul] at h
  have h' := congrArg crossCoeff (of_injective h)
  rw [map_sub, map_smul, of_mul_of, crossCoeff_of, crossCoeff_of, if_neg (by decide),
    if_pos rfl] at h'
  norm_num at h'

/-- The term of degree two of the wheel with two spokes. -/
theorem coe_wheel_two :
    (wheel 2 2 : ArrowSpace) =
      ArrowSpace.of arrowRight * ArrowSpace.of arrowRight - ArrowSpace.of crossed := by
  have hR : ArrowSpace.of arrowRight ∈ degreePart 1 :=
    (of_mem_degreePart_iff _ _).2 (by decide)
  have h : ArrowSpace.of arrowRight * ArrowSpace.of arrowRight - ArrowSpace.of crossed ∈
      degreePart 2 :=
    (degreePart 2).sub_mem (mul_mem_degreePart (i := 1) (j := 1) hR hR)
      ((of_mem_degreePart_iff _ _).2 (by decide))
  rw [wheel_two_eq, coe_of_apply_of_mem h, if_pos rfl]

/-- The product of two wheels is homogeneous: its only term is the product of the two wheels
as arrow diagrams, in the degree that is the total number of spokes. -/
theorem coe_wheel_mul_wheel_apply (i j m : ℕ) :
    ((wheel i * wheel j) m : ArrowSpace) =
      if m = i + j then (wheel i i : ArrowSpace) * wheel j j else 0 := by
  rw [coe_mul_apply]
  split_ifs with h
  · subst h
    refine Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.2 rfl) fun q hq hne => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    by_cases h1 : q.1 = i
    · exact absurd (Prod.ext h1 (by simp only; omega)) hne
    · rw [wheel_apply_of_ne h1, Submodule.coe_zero, zero_mul]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    by_cases h1 : q.1 = i
    · rw [wheel_apply_of_ne (show q.2 ≠ j by omega), Submodule.coe_zero, mul_zero]
    · rw [wheel_apply_of_ne h1, Submodule.coe_zero, zero_mul]

/-! ### Series of wheels -/

/-- The series of wheels of a power series `∑ c_k x ^ k`: the element `∑ c_k w_k` of the graded
completion, whose term of degree `m` is `c_m` times the wheel with `m` spokes. Formula (22)
applies it to the logarithm of the Alexander polynomial at `e ^ x`. -/
noncomputable def wheelSeries (f : PowerSeries ℚ) : Completion :=
  fun m => PowerSeries.coeff m f • wheel m m

/-- The power `x ^ k` is sent to the wheel with `k` spokes. -/
theorem wheelSeries_X_pow (k : ℕ) : wheelSeries (PowerSeries.X ^ k) = wheel k := by
  refine Completion.ext fun m => ?_
  rw [wheelSeries, PowerSeries.coeff_X_pow]
  by_cases hm : m = k
  · subst hm
    rw [if_pos rfl, one_smul]
  · rw [if_neg hm, zero_smul, wheel_apply_of_ne hm]

/-- The constant series `1` is sent to the unit, the wheel without spokes. -/
theorem wheelSeries_one : wheelSeries 1 = 1 := by
  have h := wheelSeries_X_pow 0
  rwa [pow_zero, wheel_zero] at h

/-- The linear term of a series is discarded, because the wheel with one spoke vanishes. -/
theorem wheelSeries_X : wheelSeries PowerSeries.X = 0 := by
  have h := wheelSeries_X_pow 1
  rwa [pow_one, wheel_one] at h

theorem wheelSeries_add (f g : PowerSeries ℚ) :
    wheelSeries (f + g) = wheelSeries f + wheelSeries g := by
  refine Completion.ext fun m => ?_
  rw [Completion.add_apply]
  simp only [wheelSeries, map_add, add_smul]

theorem wheelSeries_smul (c : ℚ) (f : PowerSeries ℚ) :
    wheelSeries (c • f) = c • wheelSeries f := by
  refine Completion.ext fun m => ?_
  rw [Completion.smul_apply]
  simp only [wheelSeries, map_smul, smul_eq_mul, mul_smul]

/-- The image of a series is the sum of its coefficients times the wheels. -/
theorem hasSum_wheelSeries (f : PowerSeries ℚ) :
    HasSum (fun k : ℕ => PowerSeries.coeff k f • wheel k) (wheelSeries f) := by
  refine hasSum_of_forall_finset fun m => ⟨{m}, fun i hi => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hi
    rw [Completion.smul_apply, wheel_apply_of_ne (Ne.symm hi), smul_zero]
  · rw [Finset.sum_singleton, Completion.smul_apply, wheelSeries]

/-! ### The relations of the reduced space -/

/-- The arrow is a relation of the reduced space. -/
theorem arrow_mem_reducedIdeal : arrow ∈ reducedIdeal :=
  subset_closure (TwoSidedIdeal.subset_span (Or.inl rfl))

/-- In the reduced space the product of the wheels with two and with three spokes is the
wheel with five spokes. -/
theorem wheel_two_mul_wheel_three_sub_mem : wheel 2 * wheel 3 - wheel 5 ∈ reducedIdeal :=
  subset_closure (TwoSidedIdeal.subset_span (Or.inr ⟨2, 3, by decide, by decide, rfl⟩))

/-- The relations form a two-sided ideal. -/
theorem mul_mul_mem_reducedIdeal {x : Completion} (hx : x ∈ reducedIdeal) (u v : Completion) :
    u * x * v ∈ reducedIdeal := by
  rw [mul_assoc]
  refine reducedIdeal.mul_mem_left u ?_
  have hv : Continuous fun y : Completion => y * v := continuous_id.mul continuous_const
  exact map_mem_closure (f := fun y : Completion => y * v) hv hx
    fun y hy => TwoSidedIdeal.mul_mem_right _ _ _ hy

/-- The relations form a closed set: an infinite sum of relations is a relation. -/
theorem isClosed_reducedIdeal : IsClosed (reducedIdeal : Set Completion) :=
  isClosed_closure

/-- The ideal of relations is the smallest closed two-sided ideal that contains the arrow and
the differences `w_k w_l - w_{k + l}` for `k, l ≠ 1`. -/
theorem reducedIdeal_le (J : TwoSidedIdeal Completion) (hJ : IsClosed (J : Set Completion))
    (ha : arrow ∈ J)
    (hw : ∀ k l : ℕ, k ≠ 1 → l ≠ 1 → wheel k * wheel l - wheel (k + l) ∈ J) :
    (reducedIdeal : Set Completion) ⊆ J := by
  refine closure_minimal ?_ hJ
  have h : TwoSidedIdeal.span ({arrow} ∪
      {x | ∃ k l : ℕ, k ≠ 1 ∧ l ≠ 1 ∧ x = wheel k * wheel l - wheel (k + l)}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro x (rfl | ⟨k, l, hk, hl, rfl⟩)
    · exact ha
    · exact hw k l hk hl
  exact fun x hx => h hx

/-- The part of degree zero of the space of arrow diagrams is spanned by the unit. -/
theorem degreePart_zero : degreePart 0 = Submodule.span ℚ {(1 : ArrowSpace)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    have : D = ⟨[], by decide⟩ :=
      ArrowDiagram.ext_word (ArrowDiagram.word_eq_nil_of_degree_eq_zero hD)
    exact Submodule.subset_span (by rw [this, ← one_eq_of]; rfl)
  · rintro _ rfl
    exact one_mem_degreePart

/-- An element of degree zero of the space of arrow diagrams is a multiple of the unit. -/
theorem exists_smul_one_of_mem_zero {x : ArrowSpace} (hx : x ∈ degreePart 0) :
    ∃ c : ℚ, c • (1 : ArrowSpace) = x := by
  rw [degreePart_zero] at hx
  exact Submodule.mem_span_singleton.1 hx

/-- The coefficient of the crossed diagram vanishes on a product of two elements of degree
one. -/
theorem crossCoeff_mul_of_mem_one {x y : ArrowSpace} (hx : x ∈ degreePart 1)
    (hy : y ∈ degreePart 1) : crossCoeff (x * y) = 0 := by
  rw [degreePart_one, Submodule.mem_span_singleton] at hx hy
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [coe_arrow_apply, if_pos rfl, smul_mul_smul_comm, map_smul, of_mul_of, crossCoeff_of,
    if_neg (by decide), smul_zero]

/-- The elements of the graded completion whose term of degree zero vanishes and whose term
of degree two has no crossed diagram form a two-sided ideal. -/
noncomputable def crossIdeal : TwoSidedIdeal Completion :=
  TwoSidedIdeal.mk' {a | (a 0 : ArrowSpace) = 0 ∧ crossCoeff (a 2 : ArrowSpace) = 0}
    ⟨rfl, by simp [Completion.zero_apply]⟩
    (fun {x y} hx hy => by
      refine ⟨?_, ?_⟩
      · rw [Completion.add_apply, Submodule.coe_add, hx.1, hy.1, add_zero]
      · rw [Completion.add_apply, Submodule.coe_add, map_add, hx.2, hy.2, add_zero])
    (fun {x} hx => by
      refine ⟨?_, ?_⟩
      · rw [Completion.neg_apply, Submodule.coe_neg, hx.1, neg_zero]
      · rw [Completion.neg_apply, Submodule.coe_neg, map_neg, hx.2, neg_zero])
    (fun {x y} hy => by
      have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
      refine ⟨?_, ?_⟩
      · rw [coe_mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hy.1, mul_zero]
      · rw [coe_mul_apply, ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, hy.1, mul_zero, add_zero, map_add,
          crossCoeff_mul_of_mem_one (x 1).2 (y 1).2, add_zero]
        obtain ⟨c, hc⟩ := exists_smul_one_of_mem_zero (x 0).2
        rw [← hc, smul_one_mul, map_smul, hy.2, smul_zero])
    (fun {x y} hx => by
      have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
      refine ⟨?_, ?_⟩
      · rw [coe_mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx.1, zero_mul]
      · rw [coe_mul_apply, ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, hx.1, zero_mul, zero_add, map_add,
          crossCoeff_mul_of_mem_one (x 1).2 (y 1).2, zero_add]
        obtain ⟨c, hc⟩ := exists_smul_one_of_mem_zero (y 0).2
        rw [← hc, mul_smul_one, map_smul, hx.2, smul_zero])

theorem mem_crossIdeal {a : Completion} :
    a ∈ crossIdeal ↔ (a 0 : ArrowSpace) = 0 ∧ crossCoeff (a 2 : ArrowSpace) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- Every relation of the reduced space has no term of degree zero and no crossed diagram in
its term of degree two. -/
theorem reducedIdeal_subset_crossIdeal : (reducedIdeal : Set Completion) ⊆ crossIdeal := by
  refine reducedIdeal_le crossIdeal ?_ ?_ ?_
  · have h0 : IsClosed {a : Completion | (a 0 : ArrowSpace) = 0} :=
      ⟨isLocallyConstant_apply 0 {y | (y : ArrowSpace) = 0}ᶜ⟩
    have h2 : IsClosed {a : Completion | crossCoeff (a 2 : ArrowSpace) = 0} :=
      ⟨isLocallyConstant_apply 2 {y | crossCoeff (y : ArrowSpace) = 0}ᶜ⟩
    have e : (crossIdeal : Set Completion) =
        {a : Completion | (a 0 : ArrowSpace) = 0} ∩
          {a : Completion | crossCoeff (a 2 : ArrowSpace) = 0} := by
      ext a
      exact mem_crossIdeal
    rw [e]
    exact h0.inter h2
  · rw [mem_crossIdeal, arrow_apply_of_ne (by decide), arrow_apply_of_ne (by decide)]
    exact ⟨rfl, map_zero _⟩
  · intro k l hk hl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [wheel_zero, one_mul, zero_add, sub_self]
      exact crossIdeal.zero_mem
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [wheel_zero, mul_one, add_zero, sub_self]
      exact crossIdeal.zero_mem
    have hz : ∀ m ≤ 2, ((wheel k * wheel l - wheel (k + l)) m : ArrowSpace) = 0 := by
      intro m hm
      rw [Completion.sub_apply, Submodule.coe_sub, coe_mul_apply,
        wheel_apply_of_ne (by omega : m ≠ k + l), Submodule.coe_zero, sub_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rcases Nat.lt_or_ge p.1 k with h | h
      · rw [wheel_apply_of_ne (by omega : p.1 ≠ k), Submodule.coe_zero, zero_mul]
      · rw [wheel_apply_of_ne (by omega : p.2 ≠ l), Submodule.coe_zero, mul_zero]
    rw [mem_crossIdeal, hz 0 (by omega), hz 2 le_rfl]
    exact ⟨rfl, map_zero _⟩

/-- The unit is not a relation: the reduced space is not zero. -/
theorem one_notMem_reducedIdeal : (1 : Completion) ∉ reducedIdeal := by
  intro h
  have h1 := (mem_crossIdeal.1 (reducedIdeal_subset_crossIdeal h)).1
  rw [coe_one_apply, if_pos rfl] at h1
  have h2 := congrArg augmentation h1
  rw [augmentation_one, map_zero] at h2
  exact one_ne_zero h2

/-- The wheel with two spokes is not a relation: it does not vanish in the reduced space. -/
theorem wheel_two_notMem_reducedIdeal : wheel 2 ∉ reducedIdeal := by
  intro h
  have h1 := (mem_crossIdeal.1 (reducedIdeal_subset_crossIdeal h)).2
  rw [coe_wheel_two, map_sub, of_mul_of, crossCoeff_of, crossCoeff_of, if_neg (by decide),
    if_pos rfl] at h1
  norm_num at h1

/-- An element of the graded completion vanishes in the reduced space exactly when it is a
relation. -/
theorem mk_eq_zero_iff (x : Completion) : Reduced.mk x = 0 ↔ x ∈ reducedIdeal :=
  Submodule.Quotient.mk_eq_zero _

/-- Every element of the reduced space is the class of an element of the graded
completion. -/
theorem mk_surjective : Function.Surjective Reduced.mk :=
  Submodule.Quotient.mk_surjective _

/-- The arrow vanishes in the reduced space, and so does every multiple of it. -/
theorem mk_mul_arrow_mul (u v : Completion) : Reduced.mk (u * arrow * v) = 0 :=
  (mk_eq_zero_iff _).2 (mul_mul_mem_reducedIdeal arrow_mem_reducedIdeal u v)

/-- In the reduced space the product of the wheels with two and with three spokes is the
wheel with five spokes. -/
theorem mk_wheel_two_mul_wheel_three : Reduced.mk (wheel 2 * wheel 3) = Reduced.mk (wheel 5) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (mk_eq_zero_iff _).2 wheel_two_mul_wheel_three_sub_mem

/-- In the reduced space the product of two wheels, none with a single spoke, is the wheel
with the sum of their numbers of spokes. -/
theorem mk_wheel_mul_wheel {k l : ℕ} (hk : k ≠ 1) (hl : l ≠ 1) :
    Reduced.mk (wheel k * wheel l) = Reduced.mk (wheel (k + l)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (mk_eq_zero_iff _).2
    (subset_closure (TwoSidedIdeal.subset_span (Or.inr ⟨k, l, hk, hl, rfl⟩)))

/-- Modulo the relations of the reduced space, the series of wheels of a product of two power
series without linear term is the product of their series of wheels: with `w_k` identified
with `x ^ k`, the reduced space multiplies as the power series without linear term do. The
difference is an infinite sum of relations. -/
theorem mk_wheelSeries_mul {f g : PowerSeries ℚ} (hf : PowerSeries.coeff 1 f = 0)
    (hg : PowerSeries.coeff 1 g = 0) :
    Reduced.mk (wheelSeries f * wheelSeries g) = Reduced.mk (wheelSeries (f * g)) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  have hs : HasSum (fun p : ℕ × ℕ => (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) •
      (wheel p.1 * wheel p.2 - wheel (p.1 + p.2)))
      (wheelSeries f * wheelSeries g - wheelSeries (f * g)) := by
    refine hasSum_of_forall_finset fun m => ⟨Finset.antidiagonal m, fun p hp => ?_, ?_⟩
    · have hp' : m ≠ p.1 + p.2 := fun h => hp (Finset.mem_antidiagonal.2 h.symm)
      refine Subtype.ext ?_
      rw [Completion.smul_apply, Completion.sub_apply, Submodule.coe_smul, Submodule.coe_sub,
        coe_wheel_mul_wheel_apply, if_neg hp', wheel_apply_of_ne hp', Submodule.coe_zero,
        sub_zero, smul_zero]
    · refine Subtype.ext ?_
      rw [Submodule.coe_sum, Completion.sub_apply, Submodule.coe_sub, coe_mul_apply]
      have h2 : ((wheelSeries (f * g) m : degreePart m) : ArrowSpace) =
          ∑ p ∈ Finset.antidiagonal m,
            (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) • (wheel m m : ArrowSpace) := by
        rw [wheelSeries, Submodule.coe_smul, PowerSeries.coeff_mul, Finset.sum_smul]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rw [Completion.smul_apply, Completion.sub_apply, Submodule.coe_smul, Submodule.coe_sub,
        coe_wheel_mul_wheel_apply, if_pos hp'.symm, hp', smul_sub]
      congr 1
      simp only [wheelSeries, Submodule.coe_smul, smul_mul_smul_comm]
  refine isClosed_reducedIdeal.mem_of_tendsto hs (Filter.Eventually.of_forall fun t => ?_)
  refine sum_mem fun p _ => ?_
  by_cases h1 : p.1 = 1
  · rw [h1, hf, zero_mul, zero_smul]
    exact zero_mem _
  by_cases h2 : p.2 = 1
  · rw [h2, hg, mul_zero, zero_smul]
    exact zero_mem _
  exact Submodule.smul_of_tower_mem _ _
    (subset_closure (TwoSidedIdeal.subset_span (Or.inr ⟨p.1, p.2, h1, h2, rfl⟩)))

/-- The unit does not vanish in the reduced space. -/
theorem mk_one_ne_zero : Reduced.mk 1 ≠ 0 :=
  fun h => one_notMem_reducedIdeal ((mk_eq_zero_iff _).1 h)

/-- The wheel with two spokes does not vanish in the reduced space. -/
theorem mk_wheel_two_ne_zero : Reduced.mk (wheel 2) ≠ 0 :=
  fun h => wheel_two_notMem_reducedIdeal ((mk_eq_zero_iff _).1 h)

/-- The classes of the unit and of the wheel with two spokes are linearly independent in the
reduced space, as are the power series `1` and `x ^ 2`. -/
theorem mk_smul_one_add_smul_wheel_two (a b : ℚ) :
    Reduced.mk (a • 1 + b • wheel 2) = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h0, h2⟩ := mem_crossIdeal.1 (reducedIdeal_subset_crossIdeal ((mk_eq_zero_iff _).1 h))
    rw [Completion.add_apply, Completion.smul_apply, Completion.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul] at h0 h2
    refine ⟨?_, ?_⟩
    · rw [coe_one_apply, if_pos rfl, wheel_apply_of_ne (by decide), Submodule.coe_zero, smul_zero,
        add_zero] at h0
      have := congrArg augmentation h0
      simpa [augmentation_one] using this
    · rw [coe_one_apply, if_neg (by decide), smul_zero, zero_add, map_smul, coe_wheel_two,
        map_sub, of_mul_of, crossCoeff_of, crossCoeff_of, if_neg (by decide), if_pos rfl] at h2
      simpa using h2
  · rintro ⟨rfl, rfl⟩
    simp

/-- If the series of wheels of a power series vanishes in the reduced space, the series has
no constant term and no term in `x ^ 2`: the relations do not touch the coefficients of the
unit and of the wheel with two spokes. -/
theorem coeff_eq_zero_of_mk_wheelSeries_eq_zero {f : PowerSeries ℚ}
    (h : Reduced.mk (wheelSeries f) = 0) :
    PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 2 f = 0 := by
  obtain ⟨h0, h2⟩ := mem_crossIdeal.1 (reducedIdeal_subset_crossIdeal ((mk_eq_zero_iff _).1 h))
  have e : ∀ m, ((wheelSeries f m : degreePart m) : ArrowSpace) =
      PowerSeries.coeff m f • (wheel m m : ArrowSpace) := fun m => by
    rw [wheelSeries, Submodule.coe_smul]
  rw [e] at h0 h2
  refine ⟨?_, ?_⟩
  · rw [wheel_zero, coe_one_apply, if_pos rfl] at h0
    have := congrArg augmentation h0
    simpa [augmentation_one] using this
  · rw [map_smul, coe_wheel_two, map_sub, of_mul_of, crossCoeff_of, crossCoeff_of,
      if_neg (by decide), if_pos rfl] at h2
    simpa using h2

/-! ### Diagrams of long knots -/

/-- The diagram without crossings. -/
def unknot : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink, visited first on its upper strand. -/
def posKink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A negative kink, visited first on its upper strand. -/
def negKink : LongGaussDiagram := ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩

/-- A positive kink, visited first on its lower strand. -/
def posKinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- The right-handed long trefoil: three positive crossings. -/
def trefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
    Sum.inr (1, 1)], by decide⟩

/-- The left-handed long trefoil: three negative crossings. -/
def leftTrefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, -1), Sum.inr (2, -1), Sum.inl (1, -1), Sum.inr (0, -1), Sum.inl (2, -1),
    Sum.inr (1, -1)], by decide⟩

/-- The long figure-eight knot. -/
def figureEight : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, -1), Sum.inr (3, -1), Sum.inl (2, 1),
    Sum.inr (0, 1), Sum.inl (3, -1), Sum.inr (1, -1)], by decide⟩

/-- A diagram of a long w-knot with two crossings of opposite signs that is not a diagram of
a classical knot: the first crossing is visited over then under, the second under then over,
and each is visited once between the two visits of the other. -/
def crossedPair : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (1, -1), Sum.inr (0, 1), Sum.inl (1, -1)], by decide⟩

/-! ### The self-linking number -/

/-- The self-linking number of a kink is its sign. -/
theorem selfLinking_kink :
    (⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ : LongGaussDiagram).selfLinking = 1 ∧
      (⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩ : LongGaussDiagram).selfLinking = -1 := by
  decide

/-- The self-linking number of the left-handed trefoil. -/
theorem selfLinking_leftTrefoil : leftTrefoil.selfLinking = -3 := by
  decide

/-- The figure-eight knot has two positive and two negative crossings. -/
theorem selfLinking_figureEight : figureEight.selfLinking = 0 := by
  decide

/-- The self-linking number is not invariant under the first Reidemeister move: a kink and
the diagram without crossings have different self-linking numbers. -/
theorem selfLinking_posKink_ne : posKink.selfLinking ≠ unknot.selfLinking := by
  decide

/-- The self-linking number is the sum of signs that is used for the moves of diagrams. -/
theorem selfLinking_eq_signSum (K : LongGaussDiagram) : K.selfLinking = K.signSum :=
  rfl

/-- The self-linking number is invariant under the moves R1ˢ, R2, R3 and OC, so it is an
invariant of long w-knots. -/
theorem selfLinking_eq_of_wMove {K K' : LongGaussDiagram} (h : WMove K K') :
    K.selfLinking = K'.selfLinking :=
  signSum_eq_of_wMove h

/-- The concatenation `K # K'` of two diagrams: `K'` follows `K` along the skeleton, and the
crossings of `K'` are numbered after those of `K`. -/
def concat (K K' : LongGaussDiagram) : LongGaussDiagram :=
  ⟨K.word ++ K'.word.map
      (Sum.map (Prod.map (K.crossings + ·) id) (Prod.map (K.crossings + ·) id)), by
    obtain ⟨h1, h2⟩ := K.isGaussWord
    obtain ⟨h1', h2'⟩ := K'.isGaussWord
    refine ⟨?_, ?_⟩
    · rw [tails_append, tails_map, List.map_append, List.length_append, List.length_map,
        List.range_add, h1, List.map_map, ← h1', List.map_map]
      rfl
    · rw [tails_append, heads_append, tails_map, heads_map]
      exact h2.append (h2'.map _)⟩

/-- The self-linking number is additive under the concatenation of diagrams. -/
theorem selfLinking_concat (K K' : LongGaussDiagram) :
    (concat K K').selfLinking = K.selfLinking + K'.selfLinking := by
  simp only [selfLinking, concat, tails_append, tails_map, List.map_append, List.sum_append,
    List.map_map]
  rfl

/-- A positive kink followed by a negative kink: the self-linking number is `0`. -/
theorem selfLinking_concat_kinks :
    concat posKink negKink =
        ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ ∧
      (concat posKink negKink).selfLinking = 0 := by
  decide

/-! ### The Alexander polynomial -/

/-- The matrix of spans of the trefoil. -/
theorem inSpan_trefoil :
    ∀ i j : Fin 3, trefoil.InSpan i j ↔ (i, j) ∈ [((0 : Fin 3), (2 : Fin 3)), (1, 0), (2, 0)] := by
  decide

/-- The directions of the crossings of the trefoil: the third crossing is visited first on
its lower strand. -/
theorem direction_trefoil :
    trefoil.direction 0 = 1 ∧ trefoil.direction 1 = 1 ∧ trefoil.direction 2 = -1 := by
  decide

/-- The Alexander polynomial does not depend on the numbering of the crossings: it is the
determinant of formula (21) for the matrix of spans and the signs and directions of the
crossings listed in any order. -/
theorem alexander_eq_det_of_equiv {n : ℕ} (K : LongGaussDiagram) (e : Fin n ≃ Fin K.crossings) :
    K.alexander = (1 + (Matrix.of fun i j : Fin n =>
        if K.InSpan (e i) (e j) then (1 : ℤ) else 0).map LaurentPolynomial.C *
      (1 - Matrix.diagonal fun i => LaurentPolynomial.T (-(K.sign (e i) * K.direction (e i)))) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det := by
  rw [alexander, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  refine congrArg₂ (fun a b : LaurentPolynomial ℤ => a + b) ?_ ?_
  · simp [Matrix.one_apply]
  · refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    simp [Matrix.one_apply, Matrix.diagonal_apply, spanMatrix]

/-- The Alexander polynomial is the determinant of formula (21) for any way of writing the
matrix of spans and the signs times directions of the crossings. -/
theorem alexander_eq_det {n : ℕ} (K : LongGaussDiagram) (hn : K.crossings = n)
    (T : Matrix (Fin n) (Fin n) ℤ) (S : Fin n → ℤ)
    (hT : (Matrix.of fun i j : Fin n => if K.InSpan i j then (1 : ℤ) else 0) = T)
    (hS : ∀ i : Fin n, K.sign i * K.direction i = S i) :
    K.alexander = (1 + T.map LaurentPolynomial.C *
      (1 - Matrix.diagonal fun i => LaurentPolynomial.T (-S i)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det := by
  subst hn
  have h1 : K.spanMatrix = T := hT
  have h2 : (fun i : Fin K.crossings =>
      (LaurentPolynomial.T (-(K.sign i * K.direction i)) : LaurentPolynomial ℤ)) =
        fun i => LaurentPolynomial.T (-S i) := funext fun i => by rw [hS]
  rw [alexander, h1, h2]

/-- The diagram without crossings has Alexander polynomial `1`. -/
theorem alexander_unknot : unknot.alexander = 1 := by
  rw [alexander_eq_det unknot (n := 0) (by decide) 0 0 (by decide) (by decide)]
  exact Matrix.det_isEmpty

/-- A kink does not change the Alexander polynomial. -/
theorem alexander_posKink : posKink.alexander = 1 := by
  rw [alexander_eq_det posKink (n := 1) (by decide) 0 ![1] (by decide) (by decide)]
  simp

open LaurentPolynomial in
/-- The Alexander polynomial of the trefoil is `X - 1 + X⁻¹`. -/
theorem alexander_trefoil :
    (⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
      Sum.inr (1, 1)], by decide⟩ : LongGaussDiagram).alexander = T 1 - 1 + T (-1) := by
  change trefoil.alexander = _
  rw [alexander_eq_det trefoil (n := 3) (by decide) !![0, 0, 1; 1, 0, 0; 1, 0, 0] ![1, 1, -1]
    (by decide) (by decide), Matrix.det_fin_three]
  have hab : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply]
  linear_combination -hab

open LaurentPolynomial in
/-- The Alexander polynomial of the diagram with two crossed arrows of opposite signs, which
is not a diagram of a classical knot, is `2 X⁻¹ - X⁻²`: it is not symmetric. -/
theorem alexander_crossedPair :
    (⟨[Sum.inl (0, 1), Sum.inr (1, -1), Sum.inr (0, 1), Sum.inl (1, -1)], by decide⟩ :
      LongGaussDiagram).alexander = 2 * T (-1) - T (-2) := by
  change crossedPair.alexander = _
  rw [alexander_eq_det crossedPair (n := 2) (by decide) !![0, 1; 1, 0] ![1, 1]
    (by decide) (by decide), Matrix.det_fin_two]
  have hab : (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by rw [← T_add]; rfl
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.one_apply]
  rw [hab]
  ring

open LaurentPolynomial in
/-- The Alexander polynomial of the figure-eight knot is `-X + 3 - X⁻¹`. -/
theorem alexander_figureEight : figureEight.alexander = 3 - T 1 - T (-1) := by
  rw [alexander_eq_det figureEight (n := 4) (by decide)
    !![0, 0, 1, 1; 1, 0, 0, 1; 0, 0, 0, 1; 1, 0, 0, 0] ![1, -1, -1, 1] (by decide) (by decide),
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hab : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp
  simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal,
    Matrix.one_apply, Fin.succAbove]
  linear_combination (2 - T (-1)) * hab

/-- The value of the Alexander polynomial at `1` is `1`. -/
theorem alexander_eval_one (K : LongGaussDiagram) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 K.alexander = 1 := by
  have h : (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1).mapMatrix
      (1 + K.spanMatrix.map LaurentPolynomial.C * (1 - Matrix.diagonal fun i : Fin K.crossings =>
        LaurentPolynomial.T (-(K.sign i * K.direction i)))) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.sub_apply, Matrix.diagonal_apply, map_add, map_mul,
      map_sub, apply_ite (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1), map_one, map_zero,
      LaurentPolynomial.eval₂_T, Units.val_one, one_zpow, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]
  rw [alexander, RingHom.map_det, h, Matrix.det_one]

/-- The Alexander polynomial of a diagram at `e ^ x` is a power series `1 + a₂ x² + a₃ x³ + ⋯`:
its constant term is `1` and it has no term of degree one, for every diagram.  Here `u` is the
exponential series, as a unit of the ring of power series. -/
theorem coeff_eval₂_exp_alexander (K : LongGaussDiagram) (u : (PowerSeries ℚ)ˣ)
    (hu : (u : PowerSeries ℚ) = PowerSeries.exp ℚ) :
    PowerSeries.coeff 0 (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) u
        K.alexander) = 1 ∧
      PowerSeries.coeff 1 (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) u
        K.alexander) = 0 := by
  obtain rfl : u = (PowerSeries.isUnit_exp ℚ).unit := Units.ext hu
  exact ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_alexanderExp K,
    coeff_one_alexanderExp K⟩

open LaurentPolynomial in
/-- The coefficient of degree one at `e ^ x` changes its sign under `X ↦ X⁻¹`. -/
theorem coeff_one_exp_invert (f : ℤ[T;T⁻¹]) :
    PowerSeries.coeff 1 (eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        (invert f)) =
      -PowerSeries.coeff 1 (eval₂ (Int.castRingHom (PowerSeries ℚ))
        (PowerSeries.isUnit_exp ℚ).unit f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, neg_add]
  | C_mul_T n a =>
    have h (m : ℤ) : eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        (C a * T m) = a • (((PowerSeries.isUnit_exp ℚ).unit ^ m : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) := by
      rw [map_mul, eval₂_C, eval₂_T, eq_intCast, zsmul_eq_mul]
    rw [map_mul, invert_C, invert_T, h, h, map_zsmul, map_zsmul, coeff_isUnit_exp_unit_zpow,
      coeff_isUnit_exp_unit_zpow]
    simp

open LaurentPolynomial in
/-- **The Alexander polynomial of a knot.**  If the group of a diagram is the fundamental group of
a path connected space, such as the complement of a knot with this diagram, then the normalised
Alexander polynomial of the space is the Alexander polynomial of the diagram; there is one exactly
if the latter is symmetric. -/
theorem isNormalizedAlexanderPolynomial_iff (K : LongGaussDiagram) {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] {x : M}
    (e : PresentedGroup (Set.range K.wirtingerRelator) ≃* FundamentalGroup M x) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsNormalizedAlexanderPolynomial M Δ ↔ Δ = K.alexander ∧ invert Δ = Δ := by
  have hA : Alexander.IsAlexanderPolynomial M K.alexander :=
    (Alexander.isAlexanderPolynomial_iff_of_pathConnectedSpace x _).2
      (K.isAlexanderPolynomialOfGroup_alexander.congr e)
  refine ⟨fun ⟨h, hs, h1⟩ => ⟨?_, hs⟩, ?_⟩
  · have hu : Associated Δ K.alexander := by
      refine (h.associated_or hA).elim id fun h' => ?_
      have := h'.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])
      rwa [hs, involutive_invert] at this
    obtain ⟨u, hu⟩ := hu
    obtain ⟨n, hn | hn⟩ := int_isUnit_iff.1 u.isUnit
    · have h0 := K.constantCoeff_alexanderExp
      have h2 := K.coeff_one_alexanderExp
      have h3 := coeff_one_exp_invert Δ
      rw [hs] at h3
      rw [alexanderExp, ← hu, hn, map_mul, eval₂_T] at h0 h2
      have h4 : PowerSeries.constantCoeff (((PowerSeries.isUnit_exp ℚ).unit ^ n :
          (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_isUnit_exp_unit_zpow]
        simp
      rw [map_mul, h4, mul_one] at h0
      rw [PowerSeries.coeff_one_mul, h0, h4, coeff_isUnit_exp_unit_zpow] at h2
      have h5 : (n : ℚ) = 0 := by
        simp at h2
        linarith
      rw [← hu, hn, Int.cast_eq_zero.1 h5, T_zero, mul_one]
    · have h2 := alexander_eval_one K
      rw [← hu, hn, map_mul, h1, map_neg, eval₂_T, one_zpow] at h2
      exact absurd h2 (by decide)
  · rintro ⟨rfl, hs⟩
    exact ⟨hA, hs, alexander_eval_one K⟩

/-- For the trefoil, the torus knot `T(2, 3)`, this is `X - 1 + X⁻¹`. -/
theorem isNormalizedAlexanderPolynomial_trefoil (h : Int.gcd 2 3 = 1) :
    Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot 2 3 h).complement
      trefoil.alexander := by
  have ha := (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
    trefoil.alexander).2 alexander_trefoil
  exact ⟨ha.1, ha.2.1, ha.2.2⟩

/-! ### The expansion -/

/-- Cabling replaces each end of an arrow by the consecutive ends of its copies: here the
arrow `0` gets one copy and the arrow `1` two. -/
theorem cable_example :
    cable (fun a : ℕ => a + 1) [Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 0] =
      [Sum.inl (1, 0), Sum.inl (1, 1), Sum.inr (0, 0), Sum.inr (1, 0), Sum.inr (1, 1),
        Sum.inl (0, 0)] := by
  decide


/-- The term of degree zero of the expansion of any diagram is the empty diagram. -/
theorem coe_expansion_zero (K : LongGaussDiagram) : (K.expansion 0 : ArrowSpace) = 1 := by
  have hc : cable (0 : ℕ × ℤˣ → ℕ) K.word = [] := by
    simp [cable]
  have h0 : ArrowDiagram.ofWord ([] : List (((ℕ × ℤˣ) × ℕ) ⊕ ((ℕ × ℤˣ) × ℕ))) =
      ⟨[], by decide⟩ := by
    decide
  rw [expansion, Finset.piAntidiag_zero, Finset.sum_singleton, hc, h0]
  simp only [Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Finset.prod_const_one, one_smul]
  rw [← one_eq_of, coe_component_of_mem one_mem_degreePart]

/-- The expansion of the diagram without crossings is the unit. -/
theorem expansion_unknot : unknot.expansion = 1 := by
  refine Completion.ext fun m => Subtype.ext ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [coe_expansion_zero]
    exact (coe_of_apply_of_mem one_mem_degreePart 0).symm
  · have h1 : ((1 : Completion) m : ArrowSpace) = 0 := by
      have := coe_of_apply_of_mem one_mem_degreePart m
      rwa [if_neg hm.ne'] at this
    rw [h1, expansion]
    have : (tails unknot.word).toFinset = ∅ := by decide
    rw [this, Finset.piAntidiag_empty_of_ne_zero hm.ne', Finset.sum_empty]
    rfl

/-- The term of degree one of the expansion of a positive kink is the arrow. -/
theorem coe_expansion_posKink_one :
    ((⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ : LongGaussDiagram).expansion 1 :
      ArrowSpace) = ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have hS : (tails posKink.word).toFinset = {(0, 1)} := by decide
  change (posKink.expansion 1 : ArrowSpace) = _
  rw [expansion, hS, sum_piAntidiag_singleton, Finset.prod_singleton]
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then 1 else 0)
      posKink.word) = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide
  rw [hD, Submodule.coe_smul, coe_component_of, if_pos (by decide)]
  simp

/-- The term of degree one of the expansion of a negative kink is minus the arrow. -/
theorem coe_expansion_negKink_one :
    (negKink.expansion 1 : ArrowSpace) = -ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have hS : (tails negKink.word).toFinset = {(0, -1)} := by decide
  rw [expansion, hS, sum_piAntidiag_singleton, Finset.prod_singleton]
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, -1) then 1 else 0)
      negKink.word) = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide
  rw [hD, Submodule.coe_smul, coe_component_of, if_pos (by decide)]
  simp

/-- The term of degree two of the expansion of a kink is half the diagram with two parallel
arrows, which is the square of the arrow: the expansion of a kink is the exponential of the
arrow. -/
theorem coe_expansion_posKink_two :
    (posKink.expansion 2 : ArrowSpace) =
      (1 / 2 : ℚ) • ArrowSpace.of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by
  have hS : (tails posKink.word).toFinset = {(0, 1)} := by decide
  rw [expansion, hS, sum_piAntidiag_singleton, Finset.prod_singleton]
  have hD : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then 2 else 0)
      posKink.word) = ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by decide
  rw [hD, Submodule.coe_smul, coe_component_of, if_pos (by decide)]
  simp

/-- In degree two the expansion of a positive kink is the exponential of the arrow, as
formula (22) says: the self-linking number of a kink is `1` and its Alexander polynomial
is `1`. -/
theorem coe_exp_arrow_two :
    (NormedSpace.exp arrow 2 : ArrowSpace) = posKink.expansion 2 := by
  have h2 : ((arrow * arrow) 2 : ArrowSpace) =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by
    have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [coe_mul_apply, ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, arrow_apply_of_ne (by decide : (0 : ℕ) ≠ 1), Submodule.coe_zero,
      zero_mul, mul_zero, zero_add, add_zero, coe_arrow_apply, if_pos rfl, of_mul_of,
      of_parallel_eq]
    exact congrArg ArrowSpace.of (by decide)
  have h0 : ((1 : Completion) 2 : ArrowSpace) = 0 := by rw [coe_one_apply, if_neg (by decide)]
  have h1 : (arrow 2 : ArrowSpace) = 0 := by rw [coe_arrow_apply, if_neg (by decide)]
  rw [exp_apply (arrow_apply_of_ne (by decide)), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Submodule.coe_add, Submodule.coe_add, Completion.smul_apply,
    Completion.smul_apply, Completion.smul_apply, Submodule.coe_smul, Submodule.coe_smul,
    Submodule.coe_smul, pow_zero, pow_one, pow_two, h0, h1, h2, smul_zero, smul_zero, zero_add,
    zero_add]
  exact (coe_expansion_posKink_two.trans (by norm_num)).symm

/-- The term of degree two of the expansion of the diagram with two crossed arrows of
opposite signs is the wheel with two spokes, as formula (22) predicts: the self-linking
number of this diagram is `0` and its Alexander polynomial is `2 X⁻¹ - X⁻²`, whose value at
`e ^ x` is `1 - x ^ 2` up to terms of degree three. -/
theorem coe_expansion_crossedPair_two :
    (crossedPair.expansion 2 : ArrowSpace) = wheel 2 2 := by
  have hS : (tails crossedPair.word).toFinset = {(0, 1), (1, -1)} := by decide
  rw [expansion, hS, sum_piAntidiag_pair (by decide)]
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have hD0 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then ((0 : ℕ), (2 : ℕ)).1
      else if t = (1, -1) then ((0 : ℕ), (2 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩ := by decide
  have hD1 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then ((1 : ℕ), (1 : ℕ)).1
      else if t = (1, -1) then ((1 : ℕ), (1 : ℕ)).2 else 0) crossedPair.word) = crossed := by
    decide
  have hD2 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ => if t = (0, 1) then ((2 : ℕ), (0 : ℕ)).1
      else if t = (1, -1) then ((2 : ℕ), (0 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by decide
  rw [hD0, hD1, hD2]
  have hc : ∀ D : ArrowDiagram, D.degree = 2 →
      ((component 2 (ArrowSpace.of D) : degreePart 2) : ArrowSpace) = ArrowSpace.of D :=
    fun D h => by rw [coe_component_of, if_pos h]
  have hPL : ArrowSpace.of ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩ =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by
    have h1 : ArrowSpace.of ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩ =
        ArrowSpace.of ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩ :=
      of_eq_of_tcPair (by decide)
    have h2 : ArrowSpace.of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ =
        ArrowSpace.of ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩ :=
      of_eq_of_riPair (by decide)
    rw [h1, ← h2, of_eq_sq_of_mem_wheelTwo.1]
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    Submodule.coe_smul, hc _ (by decide), hc _ (by decide), hc _ (by decide), coe_wheel_two,
    hPL, of_parallel_eq, of_mul_of]
  have hj : arrowRight.juxtapose arrowRight =
      ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by decide
  rw [hj]
  simp
  module

/-- The term of degree `k` of the wheel with `k` spokes is the alternating sum of its `2 ^ k`
diagrams. -/
theorem coe_wheel_self (k : ℕ) :
    (wheel k k : ArrowSpace) = ∑ s : Finset (Fin k), ((-1) ^ s.card : ℚ) •
      ArrowSpace.of (ArrowDiagram.ofWord (wheelWord k s)) := by
  have hmem : (∑ s : Finset (Fin k), ((-1) ^ s.card : ℚ) •
      ArrowSpace.of (ArrowDiagram.ofWord (wheelWord k s))) ∈ degreePart k := by
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have := of_mem_degreePart (ArrowDiagram.ofWord (wheelWord k s))
    rwa [degree_ofWord_wheelWord] at this
  rw [wheel, coe_of_apply_of_mem hmem, if_pos rfl]

/-- The term of degree three of the wheel with three spokes: the alternating sum of its eight
diagrams, written out. -/
theorem coe_wheel_three :
    (wheel 3 3 : ArrowSpace) =
      ArrowSpace.of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2],
            by decide⟩ -
        ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2],
            by decide⟩ -
        ArrowSpace.of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2],
            by decide⟩ -
        ArrowSpace.of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1],
            by decide⟩ +
        ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2],
            by decide⟩ +
        ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1],
            by decide⟩ +
        ArrowSpace.of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1],
            by decide⟩ -
        ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1],
            by decide⟩ := by
  have hu : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 3 ∅) =
      ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ := by decide
  have h1 : ArrowDiagram.ofWord (wheelWord 3 {0}) =
      ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ := by decide
  have h2 : ArrowDiagram.ofWord (wheelWord 3 {1}) =
      ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ := by decide
  have h3 : ArrowDiagram.ofWord (wheelWord 3 {2}) =
      ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ := by decide
  have h4 : ArrowDiagram.ofWord (wheelWord 3 {0, 1}) =
      ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ := by decide
  have h5 : ArrowDiagram.ofWord (wheelWord 3 {0, 2}) =
      ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ := by decide
  have h6 : ArrowDiagram.ofWord (wheelWord 3 {1, 2}) =
      ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ := by decide
  have h7 : ArrowDiagram.ofWord (wheelWord 3 {0, 1, 2}) =
      ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ := by decide
  rw [coe_wheel_self, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2, h3, h4, h5, h6, h7]
  simp
  module

/-- The term of degree three of the expansion of the diagram with two crossed arrows of opposite
signs: the four ways of giving three parallel arrows to its two crossings, with the coefficients
of the exponential series. -/
theorem coe_expansion_crossedPair_three_eq :
    (crossedPair.expansion 3 : ArrowSpace) =
      (1 / 6 : ℚ) •
          ArrowSpace.of ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2],
            by decide⟩ -
        (1 / 2 : ℚ) •
            ArrowSpace.of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 2],
              by decide⟩ +
        (1 / 2 : ℚ) •
            ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2],
              by decide⟩ -
        (1 / 6 : ℚ) •
            ArrowSpace.of ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2],
              by decide⟩ := by
  have hS : (tails crossedPair.word).toFinset = {(0, 1), (1, -1)} := by decide
  rw [expansion, hS, sum_piAntidiag_pair (by decide)]
  have ha : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have hD0 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ =>
      if t = (0, 1) then ((0 : ℕ), (3 : ℕ)).1
      else if t = (1, -1) then ((0 : ℕ), (3 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inl 2], by decide⟩ := by decide
  have hD1 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ =>
      if t = (0, 1) then ((1 : ℕ), (2 : ℕ)).1
      else if t = (1, -1) then ((1 : ℕ), (2 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2], by decide⟩ := by decide
  have hD2 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ =>
      if t = (0, 1) then ((2 : ℕ), (1 : ℕ)).1
      else if t = (1, -1) then ((2 : ℕ), (1 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ := by decide
  have hD3 : ArrowDiagram.ofWord (cable (fun t : ℕ × ℤˣ =>
      if t = (0, 1) then ((3 : ℕ), (0 : ℕ)).1
      else if t = (1, -1) then ((3 : ℕ), (0 : ℕ)).2 else 0) crossedPair.word) =
        ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], by decide⟩ := by decide
  rw [hD0, hD1, hD2, hD3]
  have hc : ∀ D : ArrowDiagram, D.degree = 3 →
      ((component 3 (ArrowSpace.of D) : degreePart 3) : ArrowSpace) = ArrowSpace.of D :=
    fun D h => by rw [coe_component_of, if_pos h]
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
    Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, hc _ (by decide),
    hc _ (by decide), hc _ (by decide), hc _ (by decide)]
  simp [Nat.factorial]
  module

/-- The term of degree three of the expansion of the diagram with two crossed arrows of
opposite signs is minus the wheel with three spokes, as formula (22) predicts: the
self-linking number of this diagram is `0` and its Alexander polynomial is `2 X⁻¹ - X⁻²`,
whose value at `e ^ x` is `1 - x ^ 2 + x ^ 3` up to terms of degree four, with logarithm
`-x ^ 2 + x ^ 3`. With the other order of head and tail at the vertices of the wheel the
right side would change its sign. -/
theorem coe_expansion_crossedPair_three :
    (crossedPair.expansion 3 : ArrowSpace) = -(wheel 3 3 : ArrowSpace) := by
  rw [coe_expansion_crossedPair_three_eq, coe_wheel_three]
  exact cubic_crossed_eq_neg_wheelThree

/-! ### The expansion is an invariant of long w-knots, and an expansion -/

/-- The term of degree `m` of the expansion of a diagram is the sum over the cablings of its
word of the classes of the cabled words. -/
theorem coe_expansion (G : LongGaussDiagram) (m : ℕ) :
    (G.expansion m : ArrowSpace) = expansionTerm m G.word := by
  unfold LongGaussDiagram.expansion expansionTerm expSum expWeight
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Submodule.coe_smul]
  have hmem : ArrowSpace.of (ArrowDiagram.ofWord (cable k G.word)) ∈ ArrowSpace.degreePart m := by
    have h := ArrowSpace.ofWord_mem_degreePart (valid_flatMap_cableBlock G.valid_word k)
    rw [length_tails_flatMap_cableBlock, ← List.sum_toFinset _ G.valid_word.nodup_tails,
      (Finset.mem_piAntidiag.1 hk).1] at h
    exact h
  rw [ArrowSpace.coe_component_of_mem hmem]
  rfl

/-- The expansion does not change under the moves R1ˢ, R2, R3 and OC of diagrams. -/
theorem expansion_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    G.expansion = G'.expansion := by
  funext m
  refine Subtype.ext ?_
  rw [coe_expansion G, coe_expansion G']
  exact expansionTerm_eq_of_wMove m h

/-- The linear map `expansionMap` on formal combinations of long w-knots sends the long
w-knot of a diagram to the expansion of the diagram. -/
theorem expansionMap_single_mk_eq_expansion (G : LongGaussDiagram) :
    expansionMap (Finsupp.single (LongWKnot.mk G) 1) = G.expansion := by
  funext m
  refine Subtype.ext ?_
  rw [coe_expansion G]
  exact expansionMap_single_mk G m

/-- The expansion is an invariant of long w-knots: two diagrams of the same long w-knot have
the same expansion. -/
theorem expansion_eq_of_mk_eq {G G' : LongGaussDiagram} (h : LongWKnot.mk G = LongWKnot.mk G') :
    G.expansion = G'.expansion := by
  rw [← expansionMap_single_mk_eq_expansion G, h, expansionMap_single_mk_eq_expansion G']

/-- The Alexander polynomial is an invariant of long w-knots: two diagrams of the same long
w-knot have the same Alexander polynomial. -/
theorem alexander_eq_of_mk_eq {G G' : LongGaussDiagram} (h : LongWKnot.mk G = LongWKnot.mk G') :
    G.alexander = G'.alexander := by
  refine eval₂_exp_injective (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one
    G.reduction_expansion_mul) (G.reduction_expansion_mul.trans ?_))
  rw [expansion_eq_of_mk_eq h]
  exact G'.reduction_expansion_mul.symm

/-- The expansion of diagrams, extended linearly to formal combinations of long w-knots, is an
expansion: on the resolution of a singular diagram with `m` semi-virtual crossings it vanishes
below the degree `m`, and its term of degree `m` is the underlying arrow diagram. -/
theorem exists_isExpansion_eq_expansion :
    ∃ Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion, IsExpansion Z ∧
      ∀ G : LongGaussDiagram, Z (Finsupp.single (LongWKnot.mk G) 1) = G.expansion :=
  ⟨expansionMap, isExpansion_expansionMap, expansionMap_single_mk_eq_expansion⟩

/-! ### Another placement of the reservoirs -/

/-- The reservoir of a crossing may be placed in another way: if the `k a` arrows that replace
the crossing `a` have their heads in the opposite order to their tails, the expansion is the
same, by the TC relations. -/
theorem expansion_apply_eq_sum_headsReversed (K : LongGaussDiagram) (m : ℕ) :
    K.expansion m = ∑ k ∈ Finset.piAntidiag (tails K.word).toFinset m,
      (∏ a ∈ (tails K.word).toFinset, ((a.snd : ℤ) : ℚ) ^ k a / (k a).factorial) •
        ArrowSpace.component m (ArrowSpace.of (ArrowDiagram.ofWord
          (K.word.flatMap fun x => (List.range (k (arrowOf x))).map fun c =>
            Sum.map (·, c) (·, k (arrowOf x) - 1 - c) x))) := by
  rw [expansion]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg _ (congrArg _ (ArrowSpace.ofWord_flatMap_cableBlockRev K.valid_word k).symm)

/-! ### The expansion of a kink is the exponential of the arrow -/

/-- The word of `n` arrows in a row, each with its tail right before its head. -/
def rowWord (n : ℕ) : List (ℕ ⊕ ℕ) :=
  (List.range n).flatMap fun i => [Sum.inl i, Sum.inr i]

theorem rowWord_succ (n : ℕ) : rowWord (n + 1) = rowWord n ++ [Sum.inl n, Sum.inr n] := by
  simp [rowWord, List.range_succ]

theorem tails_rowWord (n : ℕ) : tails (rowWord n) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowWord_succ, tails, List.filterMap_append, ← tails, ih, List.range_succ]; rfl

theorem heads_rowWord (n : ℕ) : heads (rowWord n) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowWord_succ, heads, List.filterMap_append, ← heads, ih, List.range_succ]; rfl

/-- The diagram of `n` arrows in a row, each with its tail right before its head. -/
def rowDiagram (n : ℕ) : ArrowDiagram :=
  ⟨rowWord n, by
    rw [IsArrowWord, tails_rowWord, heads_rowWord, List.length_range]
    exact ⟨rfl, .rfl⟩⟩

/-- Placing one more arrow after a row of arrows. -/
theorem rowDiagram_juxtapose_arrowRight (n : ℕ) :
    (rowDiagram n).juxtapose arrowRight = rowDiagram (n + 1) := by
  have hd : (rowDiagram n).degree = n := by
    rw [ArrowDiagram.degree]
    exact (congrArg List.length (tails_rowWord n)).trans List.length_range
  refine ArrowDiagram.ext_word ?_
  rw [word_juxtapose, hd]
  exact (rowWord_succ n).symm

/-- The `n`-th power of the arrow is the row of `n` arrows, in degree `n`. -/
theorem coe_arrow_pow_apply (n m : ℕ) :
    ((arrow ^ n) m : ArrowSpace) = if m = n then ArrowSpace.of (rowDiagram n) else 0 := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, coe_one_apply]
    rw [one_eq_of (by decide)]
    rfl
  | succ n ih =>
    rw [pow_succ, coe_mul_apply]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single (n, 1)]
      · rw [ih, if_pos rfl, coe_arrow_apply, if_pos rfl, of_mul_of,
          rowDiagram_juxtapose_arrowRight]
      · intro p hp hne
        have hp' := Finset.mem_antidiagonal.1 hp
        rw [ih, coe_arrow_apply]
        by_cases h1 : p.1 = n
        · exact absurd (Prod.ext h1 (by simp only; omega)) hne
        · rw [if_neg h1, zero_mul]
      · intro h
        exact absurd (Finset.mem_antidiagonal.2 (rfl : (n, 1).1 + (n, 1).2 = n + 1)) h
    · refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rw [ih, coe_arrow_apply]
      by_cases h1 : p.1 = n
      · rw [if_neg (show ¬p.2 = 1 by omega), mul_zero]
      · rw [if_neg h1, zero_mul]

/-- The term of degree `m` of the expansion of a diagram with a single crossing of sign `s`,
visited over and then under or under and then over: `s ^ m / m!` times the row of `m`
arrows. -/
theorem coe_expansion_apply_of_word_eq {K : LongGaussDiagram} {s : ℤˣ}
    (hK : K.word = [Sum.inl (0, s), Sum.inr (0, s)] ∨
      K.word = [Sum.inr (0, s), Sum.inl (0, s)]) (m : ℕ) :
    (K.expansion m : ArrowSpace) =
      (((s : ℤ) : ℚ) ^ m / m.factorial) • ArrowSpace.of (rowDiagram m) := by
  have hS : (tails K.word).toFinset = {(0, s)} := by
    rcases hK with hK | hK <;> rw [hK] <;> rfl
  have e : (((List.range m).map fun c => (((0 : ℕ), s), c)).flatMap fun a =>
      [Sum.inl a, Sum.inr a]) =
      (rowWord m).map (Sum.map (fun c => (((0 : ℕ), s), c)) (fun c => (((0 : ℕ), s), c))) := by
    simp [rowWord, List.flatMap_map, List.map_flatMap]
  have hr : ArrowSpace.ofWord (rowWord m) = ArrowSpace.of (rowDiagram m) :=
    congrArg ArrowSpace.of (ArrowDiagram.ofWord_word (rowDiagram m))
  have hv := valid_flatMap_cableBlock K.valid_word fun t => if t = (0, s) then m else 0
  rw [coe_expansion, expansionTerm, expSum, hS, sum_piAntidiag_singleton, expWeight,
    Finset.prod_singleton, if_pos rfl]
  congr 1
  rcases hK with hK | hK
  · have hc : ([Sum.inl ((0 : ℕ), s), Sum.inr (0, s)].flatMap
        (cableBlock fun t => if t = (0, s) then m else 0)) =
        [] ++ ((List.range m).map fun c => (((0 : ℕ), s), c)).map Sum.inl ++
          ((List.range m).map fun c => (((0 : ℕ), s), c)).map Sum.inr ++ [] := by
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, cableBlock_inl, cableBlock_inr,
        if_pos rfl, List.nil_append, List.append_nil, List.append_nil]
    rw [hK, hc] at hv
    rw [hK, hc, ArrowSpace.ofWord_tails_heads hv, List.nil_append, List.append_nil, e,
      ArrowSpace.ofWord_map _ _ (Function.Injective.injOn fun a b h => (Prod.ext_iff.1 h).2), hr]
  · have hc : ([Sum.inr ((0 : ℕ), s), Sum.inl (0, s)].flatMap
        (cableBlock fun t => if t = (0, s) then m else 0)) =
        [] ++ ((List.range m).map fun c => (((0 : ℕ), s), c)).map Sum.inr ++
          ((List.range m).map fun c => (((0 : ℕ), s), c)).map Sum.inl ++ [] := by
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, cableBlock_inl, cableBlock_inr,
        if_pos rfl, List.nil_append, List.append_nil, List.append_nil]
    rw [hK, hc] at hv
    rw [hK, hc, ArrowSpace.ofWord_heads_tails hv, List.nil_append, List.append_nil, e,
      ArrowSpace.ofWord_map _ _ (Function.Injective.injOn fun a b h => (Prod.ext_iff.1 h).2), hr]

/-- The term of degree `m` of the exponential of a multiple of the arrow: the row of `m`
arrows, divided by `m!`. -/
theorem coe_exp_smul_arrow_apply (c : ℚ) (m : ℕ) :
    (NormedSpace.exp (c • arrow) m : ArrowSpace) =
      (c ^ m / m.factorial) • ArrowSpace.of (rowDiagram m) := by
  have h0 : (c • arrow) 0 = 0 := by
    rw [Completion.smul_apply, arrow_apply_of_ne (by decide), smul_zero]
  rw [exp_apply h0, Finset.sum_eq_single_of_mem m (Finset.self_mem_range_succ m), smul_pow,
    Completion.smul_apply, Completion.smul_apply, Submodule.coe_smul, Submodule.coe_smul,
    coe_arrow_pow_apply, if_pos rfl, smul_smul, div_eq_inv_mul]
  intro n _ hn
  refine Subtype.ext ?_
  rw [smul_pow, Completion.smul_apply, Completion.smul_apply, Submodule.coe_smul,
    Submodule.coe_smul, coe_arrow_pow_apply, if_neg (Ne.symm hn), smul_zero, smul_zero,
    Submodule.coe_zero]

/-- The expansion of a positive kink is the exponential of the arrow, in every degree: the
crossing is replaced by the exponential of an arrow, whose `m`-th power is `m` parallel
arrows. This is formula (22) for the kink, whose self-linking number is `1` and whose
Alexander polynomial is `1`. -/
theorem expansion_posKink : posKink.expansion = NormedSpace.exp arrow := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_expansion_apply_of_word_eq (s := 1) (Or.inl rfl), ← one_smul ℚ arrow,
    coe_exp_smul_arrow_apply]
  norm_num

/-- The expansion of a negative kink is the exponential of minus the arrow. -/
theorem expansion_negKink : negKink.expansion = NormedSpace.exp (-arrow) := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_expansion_apply_of_word_eq (s := -1) (Or.inl rfl), ← neg_one_smul ℚ arrow,
    coe_exp_smul_arrow_apply]
  norm_num

/-- The expansion of the positive kink that is visited under and then over is again the
exponential of the arrow: the arrow pointing left and the arrow pointing right have the same
class. -/
theorem expansion_posKinkUnder : posKinkUnder.expansion = NormedSpace.exp arrow := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_expansion_apply_of_word_eq (s := 1) (Or.inr rfl), ← one_smul ℚ arrow,
    coe_exp_smul_arrow_apply]
  norm_num

/-- The parallel arrows at a crossing may be placed with their tails in any order: by the TC
relation the class of a cabled word does not change when the block of the tails of the copies
of an arrow is rearranged. -/
theorem ofWord_cable_perm_tails {ι : Type*} [DecidableEq ι] (k : ι → ℕ) {u v : List (ι ⊕ ι)}
    {a : ι} (h : Valid (u ++ Sum.inl a :: v)) {t : List (ι × ℕ)}
    (p : ((List.range (k a)).map fun c => (a, c)).Perm t) :
    ArrowSpace.ofWord (cable k u ++ t.map Sum.inl ++ cable k v) =
      ArrowSpace.ofWord (cable k (u ++ Sum.inl a :: v)) := by
  have e : cable k (u ++ Sum.inl a :: v) =
      cable k u ++ ((List.range (k a)).map fun c => (a, c)).map Sum.inl ++ cable k v := by
    change (u ++ Sum.inl a :: v).flatMap (cableBlock k) = _
    rw [List.flatMap_append, List.flatMap_cons, cableBlock_inl, List.append_assoc]
    rfl
  have hv := valid_flatMap_cableBlock h k
  change Valid (cable k (u ++ Sum.inl a :: v)) at hv
  rw [e] at hv ⊢
  exact (ArrowSpace.ofWord_perm_tails p hv).symm

/-! ### The weights of the arrow and of the wheels with two and three spokes -/

/-- The weight system sends the arrow to the variable `X 0`. -/
theorem weightSystem_arrow_one :
    ArrowSpace.weightSystem (arrow 1 : ArrowSpace) = MvPolynomial.X 0 := by
  rw [coe_arrow_one]
  exact weightSystem_of_arrowRight

/-- The weight system sends the wheel with two spokes to the variable `X 1`. -/
theorem weightSystem_wheel_two :
    ArrowSpace.weightSystem (wheel 2 2 : ArrowSpace) = MvPolynomial.X 1 := by
  have h : ArrowSpace.weightSystem (ArrowSpace.of arrowRight) = MvPolynomial.X 0 :=
    weightSystem_of_arrowRight
  rw [coe_wheel_two, map_sub, map_mul, weightSystem_of_crossed, h]
  ring

/-- The weight system sends the wheel with three spokes to the variable `X 2`. -/
theorem weightSystem_wheel_three :
    ArrowSpace.weightSystem (wheel 3 3 : ArrowSpace) = MvPolynomial.X 2 := by
  rw [coe_wheel_three]
  exact weightSystem_wheelThree

/-- The wheel with three spokes is not zero. -/
theorem wheel_three_ne_zero : wheel 3 ≠ 0 := by
  intro h
  have h3 := weightSystem_wheel_three
  rw [h, Completion.zero_apply, Submodule.coe_zero, map_zero] at h3
  exact MvPolynomial.X_ne_zero (R := ℚ) 2 h3.symm

/-- The term of degree three of the product of the arrow and the wheel with two spokes. -/
theorem coe_arrow_mul_wheel_two_three :
    ((arrow * wheel 2) 3 : ArrowSpace) = (arrow 1 : ArrowSpace) * wheel 2 2 := by
  rw [coe_mul_apply]
  refine Finset.sum_eq_single_of_mem (1, 2) (Finset.mem_antidiagonal.2 rfl) fun q hq hne => ?_
  have hq' := Finset.mem_antidiagonal.1 hq
  by_cases h1 : q.1 = 1
  · exact absurd (Prod.ext h1 (by simp only; omega)) hne
  · rw [arrow_apply_of_ne h1, Submodule.coe_zero, zero_mul]

/-- In degree three the cube of the arrow, the arrow times the wheel with two spokes and the
wheel with three spokes are linearly independent, as are the monomials `D ^ 3`, `D w_2` and
`w_3` of the power series in the arrow and the wheels. -/
theorem smul_arrow_pow_three_add_eq_zero_iff (a b c : ℚ) :
    a • arrow ^ 3 + b • (arrow * wheel 2) + c • wheel 3 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h3 := congrArg (fun x : Completion => ArrowSpace.weightSystem (x 3 : ArrowSpace)) h
    have hrow : ArrowSpace.weightSystem (ArrowSpace.of (rowDiagram 3)) =
        MvPolynomial.X 0 ^ 3 +
          ((0 : ℤ) : MvPolynomial ℕ ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
            ((0 : ℤ) : MvPolynomial ℕ ℚ) * MvPolynomial.X 2 :=
      (weightSystem_of _).trans
        (wordWeight_of_tails_three (w := rowWord 3) (by decide) 0 0 (by decide) (by decide))
    simp only [Completion.add_apply, Completion.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Completion.zero_apply, Submodule.coe_zero, map_add, map_smul, map_zero,
      coe_arrow_pow_apply, if_true, coe_arrow_mul_wheel_two_three, map_mul, weightSystem_arrow_one,
      weightSystem_wheel_two, weightSystem_wheel_three, hrow] at h3
    have e1 := congrArg (MvPolynomial.eval fun i : ℕ => if i = 0 then (1 : ℚ) else 0) h3
    have e2 := congrArg (MvPolynomial.eval fun i : ℕ => if i = 2 then (1 : ℚ) else 0) h3
    have e3 := congrArg (MvPolynomial.eval fun i : ℕ => if i = 2 then (0 : ℚ) else 1) h3
    simp at e1 e2 e3
    refine ⟨e1, ?_, e2⟩
    rw [e1] at e3
    simpa using e3
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-! ### The wheel with three spokes in the reduced space -/

/-- The coefficient of `X 2` in the weight of an element of the space of arrow diagrams: on an
element of degree three it is the coefficient of the wheel with three spokes. -/
noncomputable def threeCoeff : ArrowSpace →ₗ[ℚ] ℚ :=
  (MvPolynomial.lcoeff ℚ (Finsupp.single 2 1)).comp ArrowSpace.weightSystem.toLinearMap

theorem threeCoeff_apply (x : ArrowSpace) :
    threeCoeff x = MvPolynomial.coeff (Finsupp.single 2 1) (ArrowSpace.weightSystem x) :=
  rfl

/-- The coefficient of the wheel with three spokes in itself is `1`. -/
theorem threeCoeff_wheel_three : threeCoeff (wheel 3 3 : ArrowSpace) = 1 := by
  rw [threeCoeff_apply, weightSystem_wheel_three, MvPolynomial.coeff_X]
  exact if_pos rfl

/-- A multiple of an element of degree one has no wheel with three spokes. -/
theorem threeCoeff_mul_of_mem_one {x : ArrowSpace} (hx : x ∈ degreePart 1) (y : ArrowSpace) :
    threeCoeff (x * y) = 0 ∧ threeCoeff (y * x) = 0 := by
  rw [degreePart_one, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  have h0 : (0 : ℕ) ∉ (Finsupp.single 2 1 : ℕ →₀ ℕ).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg (by decide)]
    exact fun h => h rfl
  refine ⟨?_, ?_⟩
  · rw [threeCoeff_apply, smul_mul_assoc, map_smul, map_mul, weightSystem_arrow_one,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_X_mul', if_neg h0, smul_zero]
  · rw [threeCoeff_apply, mul_smul_comm, map_smul, map_mul, weightSystem_arrow_one,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_mul_X', if_neg h0, smul_zero]

/-- The elements of the graded completion whose term of degree zero vanishes and whose term
of degree three has no wheel with three spokes form a two-sided ideal. -/
noncomputable def threeIdeal : TwoSidedIdeal Completion :=
  TwoSidedIdeal.mk' {a | (a 0 : ArrowSpace) = 0 ∧ threeCoeff (a 3 : ArrowSpace) = 0}
    ⟨rfl, by simp [Completion.zero_apply]⟩
    (fun {x y} hx hy => by
      refine ⟨?_, ?_⟩
      · rw [Completion.add_apply, Submodule.coe_add, hx.1, hy.1, add_zero]
      · rw [Completion.add_apply, Submodule.coe_add, map_add, hx.2, hy.2, add_zero])
    (fun {x} hx => by
      refine ⟨?_, ?_⟩
      · rw [Completion.neg_apply, Submodule.coe_neg, hx.1, neg_zero]
      · rw [Completion.neg_apply, Submodule.coe_neg, map_neg, hx.2, neg_zero])
    (fun {x y} hy => by
      have ha : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
      refine ⟨?_, ?_⟩
      · rw [coe_mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hy.1, mul_zero]
      · obtain ⟨c, hc⟩ := exists_smul_one_of_mem_zero (x 0).2
        rw [coe_mul_apply, ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, hy.1, mul_zero, add_zero, map_add,
          map_add, (threeCoeff_mul_of_mem_one (x 1).2 _).1,
          (threeCoeff_mul_of_mem_one (y 1).2 _).2, ← hc, smul_one_mul, map_smul, hy.2, smul_zero,
          add_zero, add_zero])
    (fun {x y} hx => by
      have ha : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
      refine ⟨?_, ?_⟩
      · rw [coe_mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hx.1, zero_mul]
      · obtain ⟨c, hc⟩ := exists_smul_one_of_mem_zero (y 0).2
        rw [coe_mul_apply, ha, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, hx.1, zero_mul, zero_add, map_add,
          map_add, (threeCoeff_mul_of_mem_one (x 1).2 _).1,
          (threeCoeff_mul_of_mem_one (y 1).2 _).2, ← hc, mul_smul_one, map_smul, hx.2, smul_zero,
          add_zero, add_zero])

theorem mem_threeIdeal {a : Completion} :
    a ∈ threeIdeal ↔ (a 0 : ArrowSpace) = 0 ∧ threeCoeff (a 3 : ArrowSpace) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- Every relation of the reduced space has no term of degree zero and no wheel with three
spokes in its term of degree three. -/
theorem reducedIdeal_subset_threeIdeal : (reducedIdeal : Set Completion) ⊆ threeIdeal := by
  refine reducedIdeal_le threeIdeal ?_ ?_ ?_
  · have h0 : IsClosed {a : Completion | (a 0 : ArrowSpace) = 0} :=
      ⟨isLocallyConstant_apply 0 {y | (y : ArrowSpace) = 0}ᶜ⟩
    have h3 : IsClosed {a : Completion | threeCoeff (a 3 : ArrowSpace) = 0} :=
      ⟨isLocallyConstant_apply 3 {y | threeCoeff (y : ArrowSpace) = 0}ᶜ⟩
    have e : (threeIdeal : Set Completion) =
        {a : Completion | (a 0 : ArrowSpace) = 0} ∩
          {a : Completion | threeCoeff (a 3 : ArrowSpace) = 0} := by
      ext a
      exact mem_threeIdeal
    rw [e]
    exact h0.inter h3
  · rw [mem_threeIdeal, arrow_apply_of_ne (by decide), arrow_apply_of_ne (by decide)]
    exact ⟨rfl, map_zero _⟩
  · intro k l hk hl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [wheel_zero, one_mul, zero_add, sub_self]
      exact threeIdeal.zero_mem
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [wheel_zero, mul_one, add_zero, sub_self]
      exact threeIdeal.zero_mem
    have hz : ∀ m ≤ 3, ((wheel k * wheel l - wheel (k + l)) m : ArrowSpace) = 0 := by
      intro m hm
      rw [Completion.sub_apply, Submodule.coe_sub, coe_wheel_mul_wheel_apply,
        if_neg (by omega), wheel_apply_of_ne (by omega : m ≠ k + l), Submodule.coe_zero,
        sub_zero]
    rw [mem_threeIdeal, hz 0 (by omega), hz 3 le_rfl]
    exact ⟨rfl, map_zero _⟩

/-- The wheel with three spokes is not a relation: it does not vanish in the reduced space. -/
theorem mk_wheel_three_ne_zero : Reduced.mk (wheel 3) ≠ 0 := by
  intro h
  have h3 := (mem_threeIdeal.1 (reducedIdeal_subset_threeIdeal ((mk_eq_zero_iff _).1 h))).2
  rw [threeCoeff_wheel_three] at h3
  exact one_ne_zero h3

/-- The classes of the unit and of the wheels with two and with three spokes are linearly
independent in the reduced space, as are the power series `1`, `x ^ 2` and `x ^ 3`. -/
theorem mk_smul_one_add_smul_wheel_two_add_smul_wheel_three (a b c : ℚ) :
    Reduced.mk (a • 1 + b • wheel 2 + c • wheel 3) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hmem := (mk_eq_zero_iff _).1 h
    have h3 := (mem_threeIdeal.1 (reducedIdeal_subset_threeIdeal hmem)).2
    rw [Completion.add_apply, Completion.add_apply, Completion.smul_apply, Completion.smul_apply,
      Completion.smul_apply, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, Submodule.coe_smul, coe_one_apply, if_neg (by decide),
      wheel_apply_of_ne (by decide : (3 : ℕ) ≠ 2), Submodule.coe_zero, smul_zero, smul_zero,
      zero_add, zero_add, map_smul, threeCoeff_wheel_three, smul_eq_mul, mul_one] at h3
    subst h3
    rw [zero_smul, add_zero] at h
    obtain ⟨ha, hb⟩ := (mk_smul_one_add_smul_wheel_two a b).1 h
    exact ⟨ha, hb, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-! ### The reduced space is the space of power series without linear term -/

/-- Modulo the relations of the reduced space, every element of the graded completion is a
series of wheels without linear term. -/
theorem exists_mk_eq_mk_wheelSeries (a : Completion) :
    ∃ f : PowerSeries ℚ, PowerSeries.coeff 1 f = 0 ∧ Reduced.mk a = Reduced.mk (wheelSeries f) := by
  refine ⟨reduction a, coeff_one_reduction a, ?_⟩
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact sub_wheelSeries_reduction_mem a

/-- The class of a series of wheels vanishes in the reduced space exactly when all the
coefficients of the series but the linear one vanish: the classes of the wheels `w_k`,
`k ≠ 1`, are independent, also in infinite sums, and `w_1 = 0`. -/
theorem mk_wheelSeries_eq_zero_iff (f : PowerSeries ℚ) :
    Reduced.mk (wheelSeries f) = 0 ↔ ∀ k : ℕ, k ≠ 1 → PowerSeries.coeff k f = 0 := by
  constructor
  · intro h k hk
    have h1 : PowerSeries.coeff 1 (f - PowerSeries.coeff 1 f • PowerSeries.X) = 0 := by
      rw [map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one, sub_self]
    have h2 : wheelSeries (f - PowerSeries.coeff 1 f • PowerSeries.X) = wheelSeries f := by
      rw [sub_eq_add_neg, ← neg_smul, wheelSeries_add, wheelSeries_smul, wheelSeries_X,
        smul_zero, add_zero]
    have h3 := reduction_wheelSeries h1
    rw [show ArrowSpace.Completion.wheelSeries (f - PowerSeries.coeff 1 f • PowerSeries.X) =
      wheelSeries f from h2, reduction_eq_zero_of_mem ((mk_eq_zero_iff _).1 h)] at h3
    have h4 := congrArg (PowerSeries.coeff k) h3
    rw [map_zero, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_X, if_neg hk, smul_zero,
      sub_zero] at h4
    exact h4.symm
  · intro h
    have h0 : wheelSeries f = 0 := by
      refine Completion.ext fun m => ?_
      by_cases hm : m = 1
      · subst hm
        rw [wheelSeries, wheel_one]
        exact smul_zero _
      · rw [wheelSeries, h m hm, zero_smul]
        rfl
    rw [h0, map_zero]

/-- The reduced space is the space of the power series in `x` without linear term, the wheel
with `k` spokes being identified with `x ^ k`: every element of the reduced space is the class
of the series of wheels `∑ c_k w_k` of exactly one power series `∑ c_k x ^ k` with `c_1 = 0`. -/
theorem existsUnique_mk_wheelSeries (r : Reduced) :
    ∃! f : PowerSeries ℚ, PowerSeries.coeff 1 f = 0 ∧ Reduced.mk (wheelSeries f) = r := by
  obtain ⟨a, rfl⟩ := mk_surjective r
  obtain ⟨f, hf, he⟩ := exists_mk_eq_mk_wheelSeries a
  refine ⟨f, ⟨hf, he.symm⟩, ?_⟩
  rintro g ⟨hg, hge⟩
  have h : Reduced.mk (wheelSeries (g - f)) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℚ f, wheelSeries_add, wheelSeries_smul, map_add, map_smul,
      hge, he, neg_one_smul, add_neg_cancel]
  ext k
  by_cases hk : k = 1
  · subst hk
    rw [hg, hf]
  · have := (mk_wheelSeries_eq_zero_iff _).1 h k hk
    rwa [map_sub, sub_eq_zero] at this

/-- Formula (23) of Bar-Natan and Dancso: within the reduced space the expansion of a diagram
is the inverse of its Alexander polynomial at `e ^ x`, the power `x ^ k` being read as the
wheel with `k` spokes. -/
theorem mk_expansion (K : LongGaussDiagram) :
    ∃ f : PowerSeries ℚ,
      f * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ))
        (PowerSeries.isUnit_exp ℚ).unit K.alexander = 1 ∧
      Reduced.mk K.expansion = Reduced.mk (wheelSeries f) := by
  refine ⟨reduction K.expansion, K.reduction_expansion_mul, ?_⟩
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact sub_wheelSeries_reduction_mem K.expansion

/-- Within the reduced space the expansion of a kink is the unit: the exponential of the arrow
is killed by the relation `D_A = 0`, and the Alexander polynomial of a kink is `1`. -/
theorem mk_expansion_posKink : Reduced.mk posKink.expansion = Reduced.mk 1 := by
  obtain ⟨f, hf, h⟩ := mk_expansion posKink
  rw [alexander_posKink, map_one, mul_one] at hf
  rw [h, hf, wheelSeries_one]

open LaurentPolynomial in
/-- Within the reduced space the expansion of the trefoil starts with `1 - w_2`: its Alexander
polynomial `X - 1 + X⁻¹` at `e ^ x` is `1 + x ^ 2 + …`, whose inverse is `1 - x ^ 2 + …`. -/
theorem mk_expansion_trefoil :
    ∃ f : PowerSeries ℚ, Reduced.mk trefoil.expansion = Reduced.mk (wheelSeries f) ∧
      PowerSeries.coeff 0 f = 1 ∧ PowerSeries.coeff 1 f = 0 ∧ PowerSeries.coeff 2 f = -1 := by
  obtain ⟨f, hf, h⟩ := mk_expansion trefoil
  have ha : trefoil.alexander = T 1 - 1 + T (-1) := alexander_trefoil
  have hE : ∀ j : ℕ, PowerSeries.coeff j (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ))
      (PowerSeries.isUnit_exp ℚ).unit trefoil.alexander) =
      1 / (j.factorial : ℚ) - (if j = 0 then 1 else 0) + (-1) ^ j * (1 / (j.factorial : ℚ)) := by
    intro j
    rw [ha, map_add, map_sub, map_one, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
      map_add, map_sub, coeff_isUnit_exp_unit_zpow, coeff_isUnit_exp_unit_zpow,
      PowerSeries.coeff_one]
    simp
  have h0 := congrArg (PowerSeries.coeff 0) hf
  have h1 := congrArg (PowerSeries.coeff 1) hf
  have h2 := congrArg (PowerSeries.coeff 2) hf
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0 h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hE, PowerSeries.coeff_one] at h0 h1 h2
  norm_num [Nat.factorial] at h0 h1 h2
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 h2
  exact ⟨f, h, h0, h1, by linarith⟩

end WKnot.Expansion.Sanity
