import Canon.Lemmas.WKnot.ArrowAlgebra
import Canon.Lemmas.WKnot.Coproduct
import Canon.Lemmas.WKnot.Sliding
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests for the algebra of arrow diagrams

The juxtaposition product on the classes of diagrams, its laws (associative, with the empty
diagram as unit, compatible with the grading, multiplicative augmentation), the square of the
arrow: by a 6T relation it is the diagram with two parallel arrows, the commutativity of the
product, and the compatibility of the product with the co-product of the space of arrow
diagrams. The graded completion: the convergence of a sequence, and the product with its terms,
its laws, and the product of two exponential series of the arrow.
-/

namespace WKnot.ArrowAlgebra.Sanity

open ArrowSpace

/-- The diagram with one arrow whose tail comes before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- The diagram with one arrow whose head comes before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-- Two parallel arrows: the two tails, then the two heads in the same order. -/
def parallel : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩

/-- Two nested arrows: the two tails, then the two heads in the opposite order. -/
def nested : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩

/-- Three arrows forming a triangle: the arrows `0` and `1` start together, the arrow `0`
ends where the arrow `2` starts, and the arrows `1` and `2` end together. -/
def triangle : ArrowDiagram :=
  ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩

/-- The product of the classes of two diagrams is the class of their juxtaposition. -/
theorem mul_of_of (D E : ArrowDiagram) : mul (of D) (of E) = of (D.juxtapose E) :=
  of_mul_of D E

/-- The product of the classes of two diagrams, written out: the class of the diagram whose
word is the word of the first followed by the word of the second, the arrows of the second
numbered after those of the first. -/
theorem mul_of_of_eq (D E : ArrowDiagram) :
    mul (of D) (of E) =
      of ⟨D.word ++ E.word.map (Sum.map (D.degree + ·) (D.degree + ·)),
        isArrowWord_append_shift D E⟩ := by
  rw [mul_of_of]
  exact congrArg of (ArrowDiagram.ext_word (word_juxtapose D E))

/-- An arrow pointing right times an arrow pointing left. -/
theorem mul_of_arrowRight_of_arrowLeft :
    mul (of arrowRight) (of arrowLeft) =
      of ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩ := by
  rw [mul_of_of]
  exact congrArg of (by decide)

/-- The class of the empty diagram is a left unit. -/
theorem of_empty_mul (x : ArrowSpace) : mul (of ⟨[], by decide⟩) x = x :=
  one_mul x

/-- The class of the empty diagram is a right unit. -/
theorem mul_of_empty (x : ArrowSpace) : mul x (of ⟨[], by decide⟩) = x :=
  mul_one x

/-- The product is associative. -/
theorem mul_mul (x y z : ArrowSpace) : mul (mul x y) z = mul x (mul y z) :=
  mul_assoc x y z

/-- The product is compatible with the grading by the number of arrows. -/
theorem mul_mem_degreePart {i j : ℕ} {x y : ArrowSpace} (hx : x ∈ degreePart i)
    (hy : y ∈ degreePart j) : mul x y ∈ degreePart (i + j) :=
  ArrowSpace.mul_mem_degreePart hx hy

/-- The augmentation, which sends every diagram to `1`, is multiplicative. -/
theorem augmentation_mul (x y : ArrowSpace) :
    augmentation (mul x y) = augmentation x * augmentation y :=
  ArrowSpace.augmentation_mul x y

/-- The product of the classes of two diagrams is not zero. -/
theorem mul_of_of_ne_zero (D E : ArrowDiagram) : mul (of D) (of E) ≠ 0 := by
  rw [mul_of_of]
  exact of_ne_zero _

/-- The two diagrams with one arrow have the same class, by an RI relation. -/
theorem of_arrowRight : of arrowRight = of arrowLeft := by
  have key := mk_eq_zero_of_mem (Or.inl ⟨arrowRight, arrowLeft, Or.inr (by decide), rfl⟩)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at key
  exact key

/-- Two parallel arrows and two nested arrows have the same class, by a TC relation. -/
theorem of_parallel : of parallel = of nested := by
  have key := mk_eq_zero_of_mem (Or.inl ⟨parallel, nested, Or.inl (by decide), rfl⟩)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at key
  exact key

/-- The square of the arrow is the diagram with two parallel arrows: this is the 6T relation
of the triangle, in which four of the six terms cancel by a TC relation. -/
theorem mul_of_arrowRight_of_arrowRight : mul (of arrowRight) (of arrowRight) = of parallel := by
  have h6 : sixTerms triangle.word 0 1 2 =
      [(1, parallel), (1, arrowRight.juxtapose arrowRight), (1, parallel), (-1, nested),
        (-1, parallel), (-1, nested)] := by decide
  have key := mk_eq_zero_of_mem (Or.inr ⟨triangle, 0, 1, 2, by decide, rfl⟩)
  rw [h6] at key
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
    Int.cast_neg, Finsupp.single_neg, Submodule.Quotient.mk_add, Submodule.Quotient.mk_neg] at key
  change of parallel + (of (arrowRight.juxtapose arrowRight) + (of parallel + (-of nested +
    (-of parallel + -of nested)))) = 0 at key
  rw [mul_of_of, ← sub_eq_zero, ← key, ← of_parallel]
  abel

/-- The two diagrams with one arrow commute. -/
theorem mul_of_arrowLeft_of_arrowRight :
    mul (of arrowLeft) (of arrowRight) = mul (of arrowRight) (of arrowLeft) := by
  rw [of_arrowRight]

/-- The product is commutative: the arrow and the wheels generate the space of arrow diagrams
and commute with each other, so the order of the two factors along the skeleton does not
matter. -/
theorem mul_comm_apply (x y : ArrowSpace) : mul x y = mul y x := by
  rw [ArrowSpace.mul_apply, ArrowSpace.mul_apply, mul_comm']

/-! ### Compatibility with the co-product -/

open scoped TensorProduct

/-- Every set `S` of arrows of a diagram splits it into two sub-diagrams, the arrows in `S` and
the others; the co-product of the class of the diagram adds up, over all `S`, the class of the
first tensor the class of the second. -/
theorem comul_of_eq_sum (D : ArrowDiagram) :
    comul (of D) = ∑ S ∈ (Finset.range D.degree).powerset,
      of (ArrowDiagram.ofWord (D.word.filter fun x => decide (arrowOf x ∈ S))) ⊗ₜ[ℚ]
        of (ArrowDiagram.ofWord (D.word.filter fun x => decide (arrowOf x ∉ S))) := by
  rw [comul_of]
  unfold ArrowDiagram.comul coWord ArrowDiagram.degree
  rw [D.isArrowWord.1, List.toFinset_range, List.length_range]
  rfl

/-- The product of the tensor square of the space of arrow diagrams is the juxtaposition
product on each factor. -/
theorem tmul_mul_tmul (a b c d : ArrowSpace) :
    (a ⊗ₜ[ℚ] b) * (c ⊗ₜ[ℚ] d) = mul a c ⊗ₜ[ℚ] mul b d :=
  Algebra.TensorProduct.tmul_mul_tmul a c b d

/-- **The product is compatible with the co-product**: the space of arrow diagrams is a
bi-algebra.  The co-product of a product is the product of the co-products in the tensor
square. -/
theorem comul_mul (x y : ArrowSpace) : comul (mul x y) = comul x * comul y :=
  ArrowSpace.comul_mul x y

/-- The co-product is co-commutative: exchanging the two co-factors does not change it. -/
theorem comm_comul (x : ArrowSpace) :
    TensorProduct.comm ℚ ArrowSpace ArrowSpace (comul x) = comul x :=
  ArrowSpace.comm_comul x

/-- The co-product of the unit, the class of the empty diagram, is the unit of the tensor
square. -/
theorem comul_of_empty : comul (of ⟨[], by decide⟩) = 1 ⊗ₜ[ℚ] 1 := by
  rw [comul_of]
  have hp : (tails (⟨[], by decide⟩ : ArrowDiagram).word).toFinset.powerset = {∅} := by decide
  unfold ArrowDiagram.comul coWord
  rw [hp, Finset.sum_singleton]
  rfl

/-- The arrow is primitive: its co-product is `1 ⊗ a + a ⊗ 1`. -/
theorem comul_of_arrowRight :
    comul (of arrowRight) = 1 ⊗ₜ[ℚ] of arrowRight + of arrowRight ⊗ₜ[ℚ] 1 := by
  have hp : (tails arrowRight.word).toFinset.powerset = {∅, {0}} := by decide
  have h1 : ArrowDiagram.ofWord (keepArrows ∅ arrowRight.word) = ⟨[], by decide⟩ := by decide
  have h2 : ArrowDiagram.ofWord (dropArrows ∅ arrowRight.word) = arrowRight := by decide
  have h3 : ArrowDiagram.ofWord (keepArrows {0} arrowRight.word) = arrowRight := by decide
  have h4 : ArrowDiagram.ofWord (dropArrows {0} arrowRight.word) = ⟨[], by decide⟩ := by decide
  rw [comul_of]
  unfold ArrowDiagram.comul coWord
  rw [hp, Finset.sum_pair (by decide), h1, h2, h3, h4]
  rfl

/-- The co-product of the square of the arrow: `(1 ⊗ a + a ⊗ 1)² = 1 ⊗ a² + 2 a ⊗ a + a² ⊗ 1`,
where `a²` is the diagram with two parallel arrows. -/
theorem comul_mul_of_arrowRight_of_arrowRight :
    comul (mul (of arrowRight) (of arrowRight)) =
      1 ⊗ₜ[ℚ] of parallel + (2 : ℚ) • of arrowRight ⊗ₜ[ℚ] of arrowRight +
        of parallel ⊗ₜ[ℚ] 1 := by
  rw [WKnot.ArrowAlgebra.Sanity.comul_mul, comul_of_arrowRight, add_mul, mul_add, mul_add,
    tmul_mul_tmul, tmul_mul_tmul, tmul_mul_tmul, tmul_mul_tmul, mul_of_arrowRight_of_arrowRight]
  simp only [mul_apply, one_mul, mul_one, two_smul]
  abel

/-! ### The topology of the graded completion -/

/-- A sequence of series converges if and only if its terms of every degree are eventually those of
the limit. -/
theorem tendsto_completion_iff (u : ℕ → Completion) (a : Completion) :
    Filter.Tendsto u Filter.atTop (nhds a) ↔ ∀ m, ∀ᶠ n in Filter.atTop, u n m = a m := by
  let _ : ∀ m, TopologicalSpace (degreePart m) := fun _ => ⊥
  have : ∀ m, DiscreteTopology (degreePart m) := fun _ => ⟨rfl⟩
  refine tendsto_pi_nhds.trans (forall_congr' fun m => ?_)
  rw [nhds_discrete, Filter.tendsto_pure]

/-! ### The product of the graded completion -/

/-- The term of degree `m` of a product of two series is the sum of the juxtaposition products
of the terms of degrees `i` and `j` of the factors, over all `i + j = m`. -/
theorem completionMul_apply (a b : Completion) (m : ℕ) :
    ((Completion.mul a b m : degreePart m) : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m, mul (a p.1 : ArrowSpace) (b p.2 : ArrowSpace) :=
  Completion.coe_mul_apply a b m

/-- The inclusion of the space of arrow diagrams into its graded completion sends the class of a
diagram to the series whose one term is this class, in the degree given by the number of arrows. -/
theorem completionOf_of_apply (D : ArrowDiagram) (m : ℕ) :
    ((Completion.of (of D) m : degreePart m) : ArrowSpace) = if D.degree = m then of D else 0 :=
  coe_component_of m D

/-- The inclusion of the space of arrow diagrams into its graded completion is
multiplicative. -/
theorem completionMul_of_of (x y : ArrowSpace) :
    Completion.mul (Completion.of x) (Completion.of y) = Completion.of (mul x y) :=
  (Completion.of_mul x y).symm

/-- The square of the arrow in the graded completion is the diagram with two parallel
arrows. -/
theorem completionMul_of_arrowRight :
    Completion.mul (Completion.of (of arrowRight)) (Completion.of (of arrowRight)) =
      Completion.of (of parallel) := by
  rw [completionMul_of_of, mul_of_arrowRight_of_arrowRight]

/-- The class of the empty diagram is a unit of the product of the graded completion, on the
left. -/
theorem of_empty_completionMul (a : Completion) :
    Completion.mul (Completion.of (of ⟨[], by decide⟩)) a = a :=
  Completion.one_mul a

/-- The class of the empty diagram is a unit of the product of the graded completion, on the
right. -/
theorem completionMul_of_empty (a : Completion) :
    Completion.mul a (Completion.of (of ⟨[], by decide⟩)) = a :=
  Completion.mul_one a

/-- The product of the graded completion is associative. -/
theorem completionMul_assoc (a b c : Completion) :
    Completion.mul (Completion.mul a b) c = Completion.mul a (Completion.mul b c) :=
  Completion.mul_assoc a b c

/-- The product of the graded completion is commutative, as the juxtaposition product is. -/
theorem completionMul_comm (a b : Completion) : Completion.mul a b = Completion.mul b a := by
  funext m
  apply Subtype.ext
  rw [completionMul_apply, completionMul_apply, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => mul_comm_apply _ _

/-- The product of the graded completion is additive in the second factor. -/
theorem completionMul_add (a b c : Completion) :
    Completion.mul a (b + c) = Completion.mul a b + Completion.mul a c :=
  Completion.mul_add a b c

/-- The product of the graded completion is homogeneous in the first factor. -/
theorem smul_completionMul (c : ℚ) (a b : Completion) :
    Completion.mul (c • a) b = c • Completion.mul a b :=
  Completion.smul_mul c a b

/-- The `m`-th power of the arrow, `m` arrows in a row, is homogeneous of degree `m`. -/
theorem pow_of_arrowRight_mem (m : ℕ) : of arrowRight ^ m ∈ degreePart m := by
  induction m with
  | zero => exact one_mem_degreePart
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_degreePart ih ((of_mem_degreePart_iff _ _).2 (by decide))

/-- The exponential series of `c` times the arrow, an infinite sum: its term of degree `m` is
`c ^ m / m!` times the `m`-th power of the arrow. -/
noncomputable def expArrow (c : ℚ) : Completion := fun m =>
  ⟨(c ^ m / m.factorial : ℚ) • of arrowRight ^ m,
    Submodule.smul_mem _ _ (pow_of_arrowRight_mem m)⟩

/-- The product of two exponential series of multiples of the arrow is the exponential series
of the sum: in every degree the finitely many products of terms add up by the binomial
formula. -/
theorem completionMul_expArrow (a b : ℚ) :
    Completion.mul (expArrow a) (expArrow b) = expArrow (a + b) := by
  funext m
  apply Subtype.ext
  rw [completionMul_apply]
  have hs : ∑ p ∈ Finset.antidiagonal m,
      (a ^ p.1 / p.1.factorial : ℚ) * (b ^ p.2 / p.2.factorial : ℚ) =
        (a + b) ^ m / m.factorial := by
    have h := congrArg (PowerSeries.coeff m) (PowerSeries.exp_mul_exp_eq_exp_add a b)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [div_eq_mul_one_div, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
    ring
  calc ∑ p ∈ Finset.antidiagonal m, mul (expArrow a p.1 : ArrowSpace) (expArrow b p.2)
      = ∑ p ∈ Finset.antidiagonal m,
          ((a ^ p.1 / p.1.factorial : ℚ) * (b ^ p.2 / p.2.factorial : ℚ)) •
            of arrowRight ^ m := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mul_apply]
        change (_ • of arrowRight ^ p.1) * (_ • of arrowRight ^ p.2) = _
        rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]
    _ = ((a + b) ^ m / m.factorial : ℚ) • of arrowRight ^ m := by
        rw [← Finset.sum_smul, hs]

/-- The exponential series of the arrow and of its negative are inverse to each other: all
the terms of positive degree of their product cancel. -/
theorem completionMul_expArrow_neg :
    Completion.mul (expArrow 1) (expArrow (-1)) = Completion.of (of ⟨[], by decide⟩) := by
  rw [completionMul_expArrow, add_neg_cancel]
  funext m
  apply Subtype.ext
  have h := Completion.coe_of_apply_of_mem one_mem_degreePart m
  rw [one_eq_of (by decide)] at h
  rw [h]
  change ((0 : ℚ) ^ m / m.factorial : ℚ) • of arrowRight ^ m = _
  rcases m with _ | m
  · simp [one_eq_of (by decide)]
  · simp

end WKnot.ArrowAlgebra.Sanity

/-! ### The graded completion is the general graded completion -/

namespace WKnot

namespace ArrowSpace

/-- The parts of each degree of the algebra of arrow diagrams form a multiplicative family: the
unit has degree `0`, and the product of elements of degrees `i` and `j` has degree `i + j`. -/
instance degreePart.gradedMonoid : SetLike.GradedMonoid degreePart where
  one_mem := one_mem_degreePart
  mul_mem := fun _ _ _ _ hx hy => mul_mem_degreePart hx hy

namespace Completion

/-- The graded completion of the space of arrow diagrams is the general graded completion
`GradedCompletion` of the algebra of arrow diagrams along its parts of each degree: there is a
linear equivalence which keeps the term of every degree, is the reading of a series as a power
series with coefficients in the space of arrow diagrams, and carries the product of two series
to the product of the general completion. -/
theorem exists_equiv_gradedCompletion :
    ∃ e : Completion ≃ₗ[ℚ] GradedCompletion degreePart,
      (∀ (a : Completion) (d : ℕ),
        GradedCompletion.component degreePart d (e a) = (a d : ArrowSpace)) ∧
      (∀ a : Completion, ((e a : GradedCompletion degreePart) : PowerSeries ArrowSpace) =
        toPowerSeries a) ∧
      ∀ a b : Completion, e (mul a b) = e a * e b := by
  have hcomp : ∀ (a : Completion) (d : ℕ),
      GradedCompletion.component degreePart d ((GradedCompletion.equivPi degreePart).symm a) =
        (a d : ArrowSpace) := fun a d => GradedCompletion.component_mk (𝒜 := degreePart) a d
  have hps : ∀ a : Completion,
      (((GradedCompletion.equivPi degreePart).symm a : GradedCompletion degreePart) :
        PowerSeries ArrowSpace) = toPowerSeries a := by
    intro a
    ext d
    rw [coeff_toPowerSeries, ← hcomp a d, GradedCompletion.component_apply]
  refine ⟨(GradedCompletion.equivPi degreePart).symm, hcomp, hps, fun a b => ?_⟩
  apply Subtype.ext
  exact (hps (mul a b)).trans ((toPowerSeries_mul a b).trans
    (congrArg₂ (· * ·) (hps a).symm (hps b).symm))

end Completion

end ArrowSpace

end WKnot
