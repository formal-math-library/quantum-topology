import Canon.WKnot.Wheel
import Canon.Lemmas.WKnot.WeightWheel
import Canon.Lemmas.WKnot.DegreeTwo
import Mathlib.Tactic.Module

/-!
# Tests for the arrow `D_A` and the wheels

The element `D_A` is the class of the arrow pointing right and of the arrow pointing left, it
spans the part of degree one of `𝒜ˢʷ(↑)`, and it is not zero. The wheel with `k` spokes has
degree `k`; the wheel without spokes is the unit, the wheel with one spoke is `D_L - D_R`,
which vanishes, and the wheel with two spokes is the square of `D_A` minus the diagram of two
crossed arrows; the eight diagrams of the wheel with three spokes are written out with
their signs. The weight system of `Canon.Lemmas.WKnot.WeightSystem` sends `D_A` and the
wheels with two, three, … spokes to the variables of a polynomial ring, so that `𝒜ˢʷ(↑)` is
the polynomial algebra on these elements (Exercise 3.16 of Bar-Natan and Dancso). In the
graded completion the two notions give the arrow and the wheels used for the expansion of
long w-knots.
-/

namespace WKnot.Wheel.Sanity

open ArrowSpace

/-! ### The arrow -/

/-- `D_A` is the class of the arrow pointing right, `D_R`. -/
theorem arrowDA_eq_right : arrowDA = of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ :=
  congrArg of (by decide)

/-- `D_A` is the class of the arrow pointing left, `D_L`, as well. -/
theorem arrowDA_eq_left : arrowDA = of ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ :=
  arrowDA_eq_right.trans (of_eq_of_riPair (by decide))

/-- `D_A` has degree one. -/
theorem arrowDA_mem_degreePart : arrowDA ∈ degreePart 1 :=
  arrowClass_mem_degreePart

/-- `D_A` is not zero: the RI relation identifies the two arrows and kills neither. -/
theorem arrowDA_ne_zero : arrowDA ≠ 0 :=
  of_ne_zero _

/-- `D_A` has no other degree. -/
theorem arrowDA_not_mem_degreePart {m : ℕ} (hm : m ≠ 1) : arrowDA ∉ degreePart m := by
  intro h
  have h0 := degreeCount_eq_zero_of_mem hm h
  rw [arrowDA_eq_right, degreeCount_of, if_pos (by decide)] at h0
  exact one_ne_zero h0

/-- The part of degree one of `𝒜ˢʷ(↑)` is the line spanned by `D_A`. -/
theorem degreePart_one : degreePart 1 = Submodule.span ℚ {arrowDA} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rcases ArrowDiagram.word_of_degree_eq_one hD with h | h
    · have hD' : D = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [hD', ← arrowDA_eq_right]; rfl)
    · have hD' : D = ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [hD', ← arrowDA_eq_left]; rfl)
  · rintro _ rfl
    exact arrowDA_mem_degreePart

/-- The square of `D_A` is the diagram of two arrows side by side, and also the diagram of
two parallel arrows. -/
theorem mul_arrowDA_arrowDA :
    mul arrowDA arrowDA = of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ ∧
      mul arrowDA arrowDA = of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by
  have h : mul arrowDA arrowDA = of ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩ := by
    rw [mul_apply, arrowDA_eq_right, of_mul_of]
    exact congrArg of (by decide)
  exact ⟨h, h.trans of_parallel_eq.symm⟩

/-- `D_A` commutes with every element of `𝒜ˢʷ(↑)`. -/
theorem mul_arrowDA (x : ArrowSpace) : mul arrowDA x = mul x arrowDA :=
  arrowClass_mul x

/-- The image of `D_A` in the graded completion is the arrow of the expansion of long
w-knots. -/
theorem completion_of_arrowDA : Completion.of arrowDA = Completion.arrow :=
  rfl

/-! ### The wheels -/

/-- The wheel without spokes is the unit, the class of the empty diagram. -/
theorem wheel_zero : wheel 0 = of ⟨[], by decide⟩ :=
  wheelClass_zero

/-- The wheel with one spoke is the arrow pointing left minus the arrow pointing right. -/
theorem wheel_one_eq :
    wheel 1 = of ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ - of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 1 ∅) = ⟨[Sum.inr 0, Sum.inl 0], by decide⟩ := by
    decide
  have h1 : ArrowDiagram.ofWord (wheelWord 1 {0}) = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
    decide
  rw [wheel, hu, Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1]
  simp [sub_eq_add_neg]

/-- The wheel with one spoke vanishes, by the RI relation. -/
theorem wheel_one : wheel 1 = 0 :=
  wheelClass_one

/-- The four diagrams of the wheel with two spokes, with their signs. -/
theorem wheel_two_eq :
    wheel 2 = of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ -
      of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩ -
      of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ +
      of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ := by
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h0 : ArrowDiagram.ofWord (wheelWord 2 ∅) =
      ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ := by decide
  have h1 : ArrowDiagram.ofWord (wheelWord 2 {0}) =
      ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩ := by decide
  have h2 : ArrowDiagram.ofWord (wheelWord 2 {1}) =
      ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide
  have h3 : ArrowDiagram.ofWord (wheelWord 2 {0, 1}) =
      ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide
  rw [wheel, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3]
  simp
  abel

/-- The wheel with two spokes is the square of `D_A` minus the diagram of two crossed arrows
whose heads lie between their tails. -/
theorem wheel_two :
    wheel 2 = mul arrowDA arrowDA -
      of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩ := by
  obtain ⟨e1, e2, e3⟩ := of_eq_sq_of_mem_wheelTwo
  rw [wheel_two_eq, mul_arrowDA_arrowDA.1, e1, e2, e3]
  abel

/-- The eight diagrams of the wheel with three spokes, with their signs: the diagram in which
the head comes first at every vertex has the sign `+`, and each vertex at which the tail comes
first changes the sign. -/
theorem wheel_three_eq :
    wheel 3 =
      of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ := by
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
  rw [wheel, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2, h3, h4, h5, h6, h7]
  simp
  module

/-- The wheel with `k` spokes has degree `k`. -/
theorem wheel_mem_degreePart (k : ℕ) : wheel k ∈ degreePart k :=
  wheelClass_mem_degreePart k

/-- The image of a wheel in the graded completion is the wheel of the expansion of long
w-knots. -/
theorem completion_of_wheel (k : ℕ) : Completion.of (wheel k) = Completion.wheel k :=
  rfl

/-! ### The structure of `𝒜ˢʷ(↑)` -/

/-- The weight system sends `D_A` to the first variable. -/
theorem weightSystem_arrowDA : weightSystem arrowDA = MvPolynomial.X 0 :=
  weightSystem_arrowClass

/-- The weight system sends the wheels with two, three, … spokes to the further variables. -/
theorem weightSystem_wheel (k : ℕ) : weightSystem (wheel (k + 2)) = MvPolynomial.X (k + 1) :=
  weightSystem_wheelClass k

/-- A wheel with at least two spokes is not zero. -/
theorem wheel_ne_zero (k : ℕ) : wheel (k + 2) ≠ 0 := by
  intro h
  have h' := weightSystem_wheel k
  rw [h, map_zero] at h'
  exact MvPolynomial.X_ne_zero _ h'.symm

/-- Wheels with different numbers of spokes are different. -/
theorem wheel_injective {j k : ℕ} (h : wheel (j + 2) = wheel (k + 2)) : j = k := by
  have h' := congrArg weightSystem h
  rw [weightSystem_wheel, weightSystem_wheel] at h'
  simpa using MvPolynomial.X_injective h'

/-- The wheel with two spokes is not a multiple of the square of `D_A`. -/
theorem wheel_two_ne_smul (c : ℚ) : wheel 2 ≠ c • mul arrowDA arrowDA := by
  intro h
  have h' := congrArg weightSystem h
  rw [weightSystem_wheel 0, map_smul, mul_apply, map_mul, weightSystem_arrowDA] at h'
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h'
  rw [zero_add, MvPolynomial.coeff_X, MvPolynomial.coeff_smul, ← pow_two,
    MvPolynomial.coeff_X_pow] at h2
  have hne : (Finsupp.single 0 2 : ℕ →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro e
    have := DFunLike.congr_fun e 0
    simp at this
  rw [if_neg hne, smul_zero, if_pos rfl] at h2
  exact one_ne_zero h2

/-- `D_A` and the wheels generate `𝒜ˢʷ(↑)` as an algebra. -/
theorem adjoin_arrowDA_wheel :
    Algebra.adjoin ℚ (insert arrowDA (Set.range wheel)) = ⊤ :=
  adjoin_arrowClass_wheelClass

/-- The space `𝒜ˢʷ(↑)` is the polynomial algebra on `D_A` and the wheels with at least two
spokes: an isomorphism of algebras to the polynomials in countably many variables carries
`D_A` and the wheels with two, three, … spokes to the variables. -/
theorem exists_algEquiv_mvPolynomial :
    ∃ e : ArrowSpace ≃ₐ[ℚ] MvPolynomial ℕ ℚ,
      e arrowDA = MvPolynomial.X 0 ∧ ∀ k, e (wheel (k + 2)) = MvPolynomial.X (k + 1) :=
  ⟨AlgEquiv.ofBijective weightSystem ⟨weightSystem_injective, weightSystem_surjective⟩,
    weightSystem_arrowDA, weightSystem_wheel⟩

end WKnot.Wheel.Sanity
