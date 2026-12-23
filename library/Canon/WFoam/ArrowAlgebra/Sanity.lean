import Canon.WFoam.ArrowAlgebra
import Canon.Lemmas.WFoam.ArrowKnotEquiv
import Canon.Lemmas.WFoam.StrandWeight
import Canon.Lemmas.WFoam.Translate.Vertex
import Canon.Lemmas.WFoam.ShortArrowCentral
import Canon.Lemmas.WFoam.Structure.NormalForm
import Canon.Models.FurtherNotions.FramedArrowAlgebra
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Tests for the algebra of arrow diagrams on strands

Computed trees, wheels and relation terms, and the first identities in the algebra
`WFoamB.ArrowAlgebra K n`. Maps out of the algebra separate its elements: the count of the
tails on a strand, an algebra homomorphism to polynomials, shows that arrows do not vanish; a
function on the diagrams with two arrows on three strands shows that the arrows `a₁₂` and `a₂₃`
do not commute, so that a head and a tail may not be exchanged. The two-wheel does not vanish.
The number of arrows is a grading: the parts of different degrees are independent, they span
the algebra and they multiply. The wheels of cyclic words have no terms of degree zero and one,
on one strand the monomial `x^k` is read as the wheel with `k` spokes, and the trees of a
tangential derivation have no short arrow in degree one. In degree two the commutator of a tree
with an arrow is a tree again, the trees of a tangential derivation with their heads below
their tails minus the trees with their heads above them are the wheels of its divergence. The
wheel of a cyclic word has the same expansion at all its spokes. In degree three, on three
strands, the wheel of the cyclic word `x₁ x₂ x₃` is the difference of the trees of
`([x₂, [x₃, x₁]], 0, 0)` with their heads below and above the tail on the first strand: this
fixes the direction in which the word of a wheel is read: a weight system, built from the
Euclidean motions of three-space, takes different values on the wheels of `x₁ x₂ x₃` and of the
reversed word. The exponentials of the arrows on three strands satisfy the Yang–Baxter
equation. The map `u` is linear on `tder_n ⊕ a_n`, which is the space of the tuples of Lie
series; its value is the sum of the trees of the derivation and of the short arrows with the
scalars as coefficients; the short arrows do not vanish and are not the trees of a tangential
derivation, by a functional that counts the ends on a strand; and the same weight system tells
the trees with their heads above their tails from the trees with their heads below them. On one
strand the algebra is the space of arrow diagrams on a long line of `WKnot.ArrowSpace`, by a
linear bijection that matches the diagrams with the same word, the degrees and the products; so
on one strand the algebra is commutative, while on three strands it is not. On any number of
strands the wheels with one spoke vanish, so that the wheels of a cyclic word of one letter are
zero, and the map `ι` on the quotient of the cyclic words by their part of degree one is
injective. The values of `ι` are primitive. The map `u` is a map of Lie algebras, and the
primitive series are the sums `u(D, α) + ι(b)`, each in one way: this is the split exact
sequence of the source. Both maps are those into the algebra `𝒜ʷ(↑ₙ)`, without RI, followed by
the quotient by RI. This quotient is injective on the values of `u`. The one-wheels, which it
kills, are not zero in `𝒜ʷ(↑ₙ)`: there `ι` is injective on all cyclic words.
-/

namespace WFoamB

namespace ArrowAlgebraSanity

open StrandDiagram

/-- The tree of a one-letter word with its head on the strand of its tail is a short arrow. -/
theorem tree_single : tree (1 : Fin 2) [1] = arrow 1 1 := by
  decide

/-- The tree of the word `x₂ x₁` on strand one: the heads stand above the tail, in the order
of the word. -/
theorem tree_word :
    (tree (0 : Fin 2) [1, 0]).1 = ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]] := by
  decide

/-- The signed head orders of the commutator `[x₀, x₁]` and of `[x₀, [x₁, x₂]]`. -/
theorem combOrders_values :
    combOrders 1 = [(1, [0, 1]), (-1, [1, 0])] ∧
      combOrders 2 = [(1, [0, 1, 2]), (-1, [1, 2, 0]), (-1, [0, 2, 1]), (1, [2, 1, 0])] := by
  decide

/-- The four diagrams of the wheel with two spokes on one strand. -/
theorem wheelTerms_two :
    wheelTerms ([0, 0] : List (Fin 1)) =
      [(1, ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]])] := by
  decide

/-- The wheel of a two-letter word on two strands has its heads on the strand of the last
letter. -/
theorem wheelTerms_two_strands :
    wheelTerms ([0, 1] : List (Fin 2)) =
      [(1, ofWord ![[Sum.inl 0], [Sum.inr 0, Sum.inr 1, Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0, Sum.inr 1]]),
        (-1, ofWord ![[Sum.inl 0], [Sum.inr 1, Sum.inr 0, Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 1, Sum.inr 0]])] := by
  decide

/-- The empty word has no wheel. -/
theorem wheelTerms_nil : wheelTerms ([] : List (Fin 2)) = [] := by
  decide

/-- The product of the monoid of diagrams is stacking, the left factor below. -/
theorem mul_val :
    ((arrow (0 : Fin 2) 1 * arrow 1 0 : StrandDiagram 2)).1 =
      ![[Sum.inl 0, Sum.inr 1], [Sum.inr 0, Sum.inl 1]] := by
  decide

section Algebraic

variable (K : Type*) [Field K] {n : ℕ}

/-- A relation vanishes in the algebra of arrow diagrams. -/
theorem mk_eq_zero {x : MonoidAlgebra K (StrandDiagram n)} (h : x ∈ arrowRelations K n) :
    ArrowAlgebra.mk K n x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span h)

/-- The class of a formal sum of diagrams. -/
theorem mk_formalSum (ts : List (ℤ × StrandDiagram n)) :
    ArrowAlgebra.mk K n (formalSum K ts) =
      (ts.map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
  unfold formalSum ArrowAlgebra.of
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- Diagrams that differ by a renumbering of their arrows have the same class. -/
theorem of_eq_of_rename (D D' : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : ArrowAlgebra.of K D = ArrowAlgebra.of K D' := by
  have h0 := mk_eq_zero K (x := MonoidAlgebra.single D 1 - MonoidAlgebra.single D' 1)
    (Or.inl (Or.inl ⟨D, D', σ, h, rfl⟩))
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- TC in `ArrowAlgebra K 3`: the relation for two arrows that leave the first of three
strands has their tails in the two orders, with opposite signs, so the two arrows commute. -/
theorem tc_commute :
    tcTerms (stack (arrow (0 : Fin 3) 1) (arrow 0 2)) 0 1 =
        [(1, ofWord ![[Sum.inl 0, Sum.inl 1], [Sum.inr 0], [Sum.inr 1]]),
          (-1, ofWord ![[Sum.inl 1, Sum.inl 0], [Sum.inr 0], [Sum.inr 1]])] ∧
      ArrowAlgebra.of K (arrow (0 : Fin 3) 1) * ArrowAlgebra.of K (arrow 0 2) =
        ArrowAlgebra.of K (arrow 0 2) * ArrowAlgebra.of K (arrow 0 1) := by
  refine ⟨by decide, ?_⟩
  rw [← ArrowAlgebra.of_mul, ← ArrowAlgebra.of_mul]
  have h1 := mk_eq_zero K
    (x := formalSum K (tcTerms (arrow (0 : Fin 3) 1 * arrow 0 2) 0 1))
    (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide, Or.inl rfl⟩))
  rw [mk_formalSum] at h1
  have hv : tcTerms (arrow (0 : Fin 3) 1 * arrow 0 2) 0 1 =
      [(1, arrow 0 1 * arrow 0 2),
        (-1, ofWord ![[Sum.inl 1, Sum.inl 0], [Sum.inr 0], [Sum.inr 1]])] := by decide
  rw [hv] at h1
  have h2 := of_eq_of_rename K
    (ofWord ![[Sum.inl 1, Sum.inl 0], [Sum.inr 0], [Sum.inr 1]] : StrandDiagram 3)
    (arrow 0 2 * arrow 0 1) (fun a => 1 - a) (by decide)
  rw [← h2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero] at h1
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)

/-- 4T in `ArrowAlgebra K 3`: the relation for an arrow from strand one to strand two
followed by an arrow from strand two to strand three is
`a₁₂ a₂₃ - a₂₃ a₁₂ + a₁₃ a₂₃ - a₂₃ a₁₃`, so `[a₁₂, a₂₃] + [a₁₃, a₂₃] = 0`. -/
theorem fourT_example :
    fourTTerms (stack (arrow (0 : Fin 3) 1) (arrow 1 2)) 0 1 =
        [(1, ofWord ![[Sum.inl 0], [Sum.inr 0, Sum.inl 1], [Sum.inr 1]]),
          (-1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]]),
          (1, ofWord ![[Sum.inl 0], [Sum.inl 1], [Sum.inr 0, Sum.inr 1]]),
          (-1, ofWord ![[Sum.inl 0], [Sum.inl 1], [Sum.inr 1, Sum.inr 0]])] ∧
      ArrowAlgebra.of K (arrow (0 : Fin 3) 1) * ArrowAlgebra.of K (arrow 1 2) -
          ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow 0 1) +
          (ArrowAlgebra.of K (arrow 0 2) * ArrowAlgebra.of K (arrow 1 2) -
            ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow 0 2)) = 0 := by
  refine ⟨by decide, ?_⟩
  simp only [← ArrowAlgebra.of_mul]
  have h1 := mk_eq_zero K
    (x := formalSum K (fourTTerms (arrow (0 : Fin 3) 1 * arrow 1 2) 0 1))
    (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide, Or.inr rfl⟩))
  rw [mk_formalSum] at h1
  have hv : fourTTerms (arrow (0 : Fin 3) 1 * arrow 1 2) 0 1 =
      [(1, arrow 0 1 * arrow 1 2),
        (-1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]]),
        (1, arrow 0 2 * arrow 1 2),
        (-1, ofWord ![[Sum.inl 0], [Sum.inl 1], [Sum.inr 1, Sum.inr 0]])] := by decide
  rw [hv] at h1
  have h2 := of_eq_of_rename K
    (ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]] : StrandDiagram 3)
    (arrow 1 2 * arrow 0 1) (fun a => 1 - a) (by decide)
  have h3 := of_eq_of_rename K
    (ofWord ![[Sum.inl 0], [Sum.inl 1], [Sum.inr 1, Sum.inr 0]] : StrandDiagram 3)
    (arrow 1 2 * arrow 0 2) (fun a => 1 - a) (by decide)
  rw [← h2, ← h3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero] at h1
  rw [← h1]
  abel

/-- The first two terms of the 4T relation for `a₁₂ a₂₃`, where the head of `a₁₂` stands next
to the tail of `a₂₃`: the diagram `a₁₂ a₂₃` itself with the sign `+`, then the diagram with
that head above the tail with the sign `-`. The second diagram is `a₂₃ a₁₂` with its arrows
renumbered, so the two terms make the commutator `[a₁₂, a₂₃]` in `ArrowAlgebra K 3`. -/
theorem fourT_tail_terms :
    (fourTTerms (arrow (0 : Fin 3) 1 * arrow 1 2) 0 1).take 2 =
        [(1, arrow 0 1 * arrow 1 2),
          (-1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]])] ∧
      ArrowAlgebra.of K (ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]]) =
        ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow (0 : Fin 3) 1) := by
  refine ⟨by decide, ?_⟩
  rw [← ArrowAlgebra.of_mul]
  exact of_eq_of_rename K _ _ (fun a => 1 - a) (by decide)

/-- RI in `ArrowAlgebra K 1`: the relation for a short arrow is head below tail minus head
above tail, so the short arrow with its head above its tail equals the one with its head
below its tail. -/
theorem ri_example :
    riTerms (arrow (0 : Fin 1) 0) 0 =
        [(1, ofWord ![[Sum.inr 0, Sum.inl 0]]), (-1, ofWord ![[Sum.inl 0, Sum.inr 0]])] ∧
      ArrowAlgebra.of K (arrow (0 : Fin 1) 0) =
        ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inl 0]]) := by
  refine ⟨by decide, ?_⟩
  have h1 := mk_eq_zero K (x := formalSum K (riTerms (arrow (0 : Fin 1) 0) 0))
    (Or.inr ⟨_, 0, by decide, rfl⟩)
  rw [mk_formalSum] at h1
  have hv : riTerms (arrow (0 : Fin 1) 0) 0 =
      [(1, ofWord ![[Sum.inr 0, Sum.inl 0]]), (-1, arrow 0 0)] := by decide
  rw [hv] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero] at h1
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)).symm

/-- 4T in `ArrowAlgebra K 3` for the strands in another order:
`[a₂₁, a₁₃] + [a₂₃, a₁₃] = 0`. -/
theorem fourT_swap :
    ArrowAlgebra.of K (arrow (1 : Fin 3) 0) * ArrowAlgebra.of K (arrow 0 2) -
        ArrowAlgebra.of K (arrow 0 2) * ArrowAlgebra.of K (arrow 1 0) +
        (ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow 0 2) -
          ArrowAlgebra.of K (arrow 0 2) * ArrowAlgebra.of K (arrow 1 2)) = 0 := by
  simp only [← ArrowAlgebra.of_mul]
  have h1 := mk_eq_zero K
    (x := formalSum K (fourTTerms (arrow (1 : Fin 3) 0 * arrow 0 2) 0 1))
    (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide, Or.inr rfl⟩))
  rw [mk_formalSum] at h1
  have hv : fourTTerms (arrow (1 : Fin 3) 0 * arrow 0 2) 0 1 =
      [(1, arrow 1 0 * arrow 0 2),
        (-1, ofWord ![[Sum.inl 1, Sum.inr 0], [Sum.inl 0], [Sum.inr 1]]),
        (1, arrow 1 2 * arrow 0 2),
        (-1, ofWord ![[Sum.inl 1], [Sum.inl 0], [Sum.inr 1, Sum.inr 0]])] := by decide
  rw [hv] at h1
  have h2 := of_eq_of_rename K
    (ofWord ![[Sum.inl 1, Sum.inr 0], [Sum.inl 0], [Sum.inr 1]] : StrandDiagram 3)
    (arrow 0 2 * arrow 1 0) (fun a => 1 - a) (by decide)
  have h3 := of_eq_of_rename K
    (ofWord ![[Sum.inl 1], [Sum.inl 0], [Sum.inr 1, Sum.inr 0]] : StrandDiagram 3)
    (arrow 0 2 * arrow 1 2) (fun a => 1 - a) (by decide)
  rw [← h2, ← h3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero] at h1
  rw [← h1]
  abel

/-- An arrow lies in degree one, the unit in degree zero, a product of two arrows in degree
two. -/
theorem degreePart_examples :
    ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ∈ ArrowAlgebra.degreePart K 2 1 ∧
      (1 : ArrowAlgebra K 2) ∈ ArrowAlgebra.degreePart K 2 0 ∧
      ArrowAlgebra.of K (arrow (0 : Fin 2) 1) * ArrowAlgebra.of K (arrow 1 0) ∈
        ArrowAlgebra.degreePart K 2 2 := by
  have ha : ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ∈ ArrowAlgebra.degreePart K 2 1 :=
    Submodule.subset_span ⟨arrow 0 1, by decide, rfl⟩
  have hb : ArrowAlgebra.of K (arrow (1 : Fin 2) 0) ∈ ArrowAlgebra.degreePart K 2 1 :=
    Submodule.subset_span ⟨arrow 1 0, by decide, rfl⟩
  have hab : ArrowAlgebra.of K (arrow (0 : Fin 2) 1) * ArrowAlgebra.of K (arrow 1 0) ∈
      ArrowAlgebra.degreePart K 2 (1 + 1) := SetLike.GradedMul.mul_mem ha hb
  exact ⟨ha, SetLike.GradedOne.one_mem, hab⟩

/-- The part of degree zero is spanned by the unit. -/
theorem degreePart_zero (n : ℕ) :
    ArrowAlgebra.degreePart K n 0 = Submodule.span K {(1 : ArrowAlgebra K n)} := by
  unfold ArrowAlgebra.degreePart
  congr 1
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hD' : D = 1 := by
      apply Subtype.ext
      funext i
      have h1 : (ArrowWord.ends D.1).length = 0 := by
        have h2 := D.2.length_eq
        have h3 : ArrowWord.degree D.1 = 0 := hD
        rw [h3] at h2
        simpa using h2
      have h4 : D.1 i ⊆ ArrowWord.ends D.1 := by
        intro e he
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩
      rw [List.length_eq_zero_iff.mp h1] at h4
      exact List.eq_nil_of_subset_nil h4
    rw [hD']
    exact (map_one (ArrowAlgebra.mk K n)).symm ▸ rfl
  · rintro rfl
    exact ⟨1, StrandDiagram.degree_empty n, (map_one (ArrowAlgebra.mk K n)).symm⟩

/-- A sum over the words of length one. -/
theorem sum_fun_one {M : Type*} [AddCommMonoid M] {m : ℕ} (f : (Fin 1 → Fin m) → M) :
    ∑ w, f w = ∑ i, f fun _ => i := by
  rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
  rfl

/-- A sum over the words of length two. -/
theorem sum_fun_two {M : Type*} [AddCommMonoid M] {m : ℕ} (f : (Fin 2 → Fin m) → M) :
    ∑ w, f w = ∑ i, ∑ j, f ![i, j] := by
  rw [← (finTwoArrowEquiv (Fin m)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The class of a diagram with `d` arrows, in the part of degree `d`. -/
theorem homogeneous_eq {d : ℕ} (D : StrandDiagram n) (h : D.degree = d) :
    (ArrowAlgebra.homogeneous K d D : ArrowAlgebra K n) = ArrowAlgebra.of K D := by
  unfold ArrowAlgebra.homogeneous
  rw [dif_pos h]

/-- A signed sum of homogeneous terms of degree `d` is the signed sum of the classes of its
diagrams, when all of them have `d` arrows. -/
theorem coe_sum_homogeneous {d : ℕ} (L : List (ℤ × StrandDiagram n))
    (h : ∀ t ∈ L, t.2.degree = d) :
    (((L.map fun t => (t.1 : K) • ArrowAlgebra.homogeneous K d t.2).sum :
        ArrowAlgebra.degreePart K n d) : ArrowAlgebra K n) =
      (L.map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Submodule.coe_add,
      Submodule.coe_smul, homogeneous_eq K a.2 (h a (by simp)),
      ih fun t ht => h t (by simp [ht])]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `(x₂, 0)`, the derivation `x₁ ↦ [x₁, x₂]`, is a tangential derivation. -/
theorem gen_mem_tder : (![KV.Ass.gen 1, 0] : Fin 2 → KV.Ass K (Fin 2)) ∈ KV.tder K 2 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · refine ⟨KV.gen_mem_lie 1, ?_⟩
    change KV.Ass.coeff [0] (KV.Ass.gen (1 : Fin 2) : KV.Ass K (Fin 2)) = 0
    rw [KV.Ass.coeff_gen, if_neg (by decide)]
  · exact ⟨(KV.lie K (Fin 2)).zero_mem, map_zero _⟩

/-- At the scalars `α = 0` the map `u` is the sum of the trees of the tuple of a tangential
derivation. -/
theorem upper_tder (D : KV.tder K n) :
    ArrowAlgebra.upper D 0 = GradedCompletion.mk _ fun d => ∑ j : Fin n, ∑ w : Fin d → Fin n,
      KV.Ass.coeff (List.ofFn w) ((D : Fin n → KV.Ass K (Fin n)) j) •
        ArrowAlgebra.homogeneous K d (StrandDiagram.tree j (List.ofFn w)) := by
  unfold ArrowAlgebra.upper
  simp only [Pi.zero_apply, zero_smul, add_zero]

/-- The tree of the word `x₂` with its head on strand one is the arrow from strand two to
strand one, so the map `u` sends the tangential derivation with tuple `(x₂, 0)`, the
derivation `x₁ ↦ [x₁, x₂]`, to this arrow. -/
theorem upper_gen (D : KV.tder K 2)
    (hD : (D : Fin 2 → KV.Ass K (Fin 2)) = ![KV.Ass.gen 1, 0]) :
    tree (0 : Fin 2) [1] = arrow 1 0 ∧
      GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 (ArrowAlgebra.upper D 0) =
        ArrowAlgebra.of K (arrow 1 0) := by
  refine ⟨by decide, ?_⟩
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [hD, Fin.sum_univ_two, sum_fun_one, Submodule.coe_add, Submodule.coe_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_smul, add_zero,
    List.ofFn_succ, List.ofFn_zero, KV.Ass.coeff_gen]
  simp only [show ([0] : List (Fin 2)) ≠ [1] by decide, if_false, if_true, zero_smul, one_smul,
    zero_add]
  have h1 : tree (0 : Fin 2) [1] = arrow 1 0 := by decide
  rw [h1]
  exact homogeneous_eq K (arrow (1 : Fin 2) 0) (d := 1) (by decide)

/-- The map `u` has no term of degree zero. -/
theorem upper_component_zero (D : KV.tder K 2) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0 (ArrowAlgebra.upper D 0) = 0 := by
  have h : ∀ j, KV.Ass.coeff [] ((D : Fin 2 → KV.Ass K (Fin 2)) j) = 0 := fun j =>
    KV.coeff_nil_of_mem_lie (KV.mem_tder_iff.1 D.2 j).1
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp [h]

/-- The term of degree `d` of the wheels of the class of a series: the wheel cut at the last
letter of a word `w` of `d` letters has the mean of the coefficients of the `d` rotations of
`w`. -/
theorem wheelSum_mk_component [CharZero K] (x : KV.Ass K (Fin n)) (d : ℕ) :
    GradedCompletion.component (ArrowAlgebra.degreePart K n) d
        (ArrowAlgebra.wheelsOfTr (KV.tr.mk x)) =
      ∑ w : Fin d → Fin n,
        ((d : K)⁻¹ * ∑ r ∈ Finset.range d, KV.Ass.coeff ((List.ofFn w).rotate r) x) •
          (((wheelTerms (List.ofFn w)).map fun t =>
            (t.1 : K) • ArrowAlgebra.homogeneous K d t.2).sum : ArrowAlgebra K n) := by
  change GradedCompletion.component (ArrowAlgebra.degreePart K n) d
    (ArrowAlgebra.wheelSeries x) = _
  unfold ArrowAlgebra.wheelSeries
  rw [LinearMap.comp_apply]
  change GradedCompletion.component (ArrowAlgebra.degreePart K n) d
    (GradedCompletion.mk _ _) = _
  rw [GradedCompletion.component_mk, LinearMap.pi_apply, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

/-- The wheel with one spoke is the short arrow with its head below its tail minus the one
with its head above its tail, the relation `w₁ = D_L - D_R` of part I, and it vanishes by RI:
the wheels of a combination of cyclic words on one strand have no term of degree one. -/
theorem wheelSum_component_one [CharZero K] (b : KV.tr K (Fin 1)) :
    wheelTerms ([0] : List (Fin 1)) =
        [(1, ofWord ![[Sum.inr 0, Sum.inl 0]]), (-1, ofWord ![[Sum.inl 0, Sum.inr 0]])] ∧
      GradedCompletion.component (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.wheelsOfTr b) = 0 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨x, rfl⟩ := KV.tr.mk_surjective b
  rw [wheelSum_mk_component, Fintype.sum_unique]
  have hw : List.ofFn (default : Fin 1 → Fin 1) = [0] := by decide
  have ht : wheelTerms ([0] : List (Fin 1)) =
      [(1, ofWord ![[Sum.inr 0, Sum.inl 0]]), (-1, arrow 0 0)] := by decide
  rw [hw, ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero, Submodule.coe_smul, Submodule.coe_add]
  rw [homogeneous_eq K (arrow (0 : Fin 1) 0) (d := 1) (by decide),
    homogeneous_eq K (ofWord ![[Sum.inr 0, Sum.inl 0]] : StrandDiagram 1) (d := 1) (by decide),
    (ri_example K).2, add_neg_cancel, smul_zero]

/-- RI on either of two strands: the short arrow with its head above its tail equals the one
with its head below its tail. -/
theorem ri_two :
    ArrowAlgebra.of K (arrow (0 : Fin 2) 0) =
        ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inl 0], []]) ∧
      ArrowAlgebra.of K (arrow (1 : Fin 2) 1) =
        ArrowAlgebra.of K (ofWord ![[], [Sum.inr 0, Sum.inl 0]]) := by
  constructor
  · have h1 := mk_eq_zero K (x := formalSum K (riTerms (arrow (0 : Fin 2) 0) 0))
      (Or.inr ⟨_, 0, by decide, rfl⟩)
    rw [mk_formalSum] at h1
    have hv : riTerms (arrow (0 : Fin 2) 0) 0 =
        [(1, ofWord ![[Sum.inr 0, Sum.inl 0], []]), (-1, arrow 0 0)] := by decide
    rw [hv] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
      Int.cast_neg, neg_smul, add_zero] at h1
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)).symm
  · have h1 := mk_eq_zero K (x := formalSum K (riTerms (arrow (1 : Fin 2) 1) 0))
      (Or.inr ⟨_, 0, by decide, rfl⟩)
    rw [mk_formalSum] at h1
    have hv : riTerms (arrow (1 : Fin 2) 1) 0 =
        [(1, ofWord ![[], [Sum.inr 0, Sum.inl 0]]), (-1, arrow 1 1)] := by decide
    rw [hv] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
      Int.cast_neg, neg_smul, add_zero] at h1
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)).symm

/-- The wheels of a combination of cyclic words on two strands have no term of degree one:
the wheels with one spoke vanish. -/
theorem wheelSum_component_one_two [CharZero K] (b : KV.tr K (Fin 2)) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 (ArrowAlgebra.wheelsOfTr b) = 0 := by
  obtain ⟨x, rfl⟩ := KV.tr.mk_surjective b
  rw [wheelSum_mk_component, sum_fun_one, Fin.sum_univ_two]
  have h0 : wheelTerms (List.ofFn (fun _ : Fin 1 => (0 : Fin 2))) =
      [(1, ofWord ![[Sum.inr 0, Sum.inl 0], []]), (-1, arrow 0 0)] := by decide
  have h1 : wheelTerms (List.ofFn (fun _ : Fin 1 => (1 : Fin 2))) =
      [(1, ofWord ![[], [Sum.inr 0, Sum.inl 0]]), (-1, arrow 1 1)] := by decide
  rw [h0, h1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero, Submodule.coe_smul, Submodule.coe_add]
  rw [homogeneous_eq K (arrow (0 : Fin 2) 0) (d := 1) (by decide),
    homogeneous_eq K (ofWord ![[Sum.inr 0, Sum.inl 0], []] : StrandDiagram 2) (d := 1)
      (by decide),
    homogeneous_eq K (arrow (1 : Fin 2) 1) (d := 1) (by decide),
    homogeneous_eq K (ofWord ![[], [Sum.inr 0, Sum.inl 0]] : StrandDiagram 2) (d := 1)
      (by decide),
    (ri_two K).1, (ri_two K).2, add_neg_cancel, add_neg_cancel, smul_zero, smul_zero, add_zero]

/-- The wheels of a combination of cyclic words have no term of degree zero: the empty word
has no wheel. -/
theorem wheelSum_component_zero [CharZero K] (b : KV.tr K (Fin n)) :
    GradedCompletion.component (ArrowAlgebra.degreePart K n) 0 (ArrowAlgebra.wheelsOfTr b) = 0 := by
  obtain ⟨x, rfl⟩ := KV.tr.mk_surjective b
  rw [wheelSum_mk_component, Fintype.sum_unique]
  have hw : List.ofFn (default : Fin 0 → Fin n) = [] := rfl
  have ht : wheelTerms ([] : List (Fin n)) = [] := rfl
  rw [hw, ht, List.map_nil, List.sum_nil, Submodule.coe_zero, smul_zero]

/-- The wheels of a product of two series do not depend on the order of the factors: a
cyclic word has one wheel, whatever the letter at which it is cut. -/
theorem wheelSum_mk_mul_comm [CharZero K] (a b : KV.Ass K (Fin n)) :
    ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk (a * b))) =
      ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk (b * a))) := by
  simp only [ArrowAlgebra.wheelSum_mk]
  rw [KV.tr.mk_mul_comm]

/-- The term of degree one of the trees of a tangential derivation is a combination of the two
arrows between different strands: a tangential derivation has no short arrow. -/
theorem upper_component_one (D : KV.tder K 2) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.upper D 0) =
      KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) • ArrowAlgebra.of K (arrow 1 0) +
        KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) • ArrowAlgebra.of K (arrow 0 1) := by
  have hD := D.2
  unfold KV.tder at hD
  rw [Submodule.mem_iInf] at hD
  have h00 : KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) = 0 := (hD 0).2
  have h11 : KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) = 0 := (hD 1).2
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [Fin.sum_univ_two, sum_fun_one, Submodule.coe_add, Submodule.coe_smul,
    List.ofFn_succ, List.ofFn_zero]
  have t01 : tree (0 : Fin 2) [1] = arrow 1 0 := by decide
  have t10 : tree (1 : Fin 2) [0] = arrow 0 1 := by decide
  rw [h00, h11, zero_smul, zero_smul, zero_add, add_zero, t01, t10,
    homogeneous_eq K (arrow (1 : Fin 2) 0) (d := 1) (by decide),
    homogeneous_eq K (arrow (0 : Fin 2) 1) (d := 1) (by decide)]

/-- The term of degree one of the trees of the tuple `(x₂, 0, 0)` on three strands. -/
theorem upper_three_gen (D : KV.tder K 3)
    (h0 : (D : Fin 3 → KV.Ass K (Fin 3)) 0 = KV.Ass.gen 1)
    (h1 : (D : Fin 3 → KV.Ass K (Fin 3)) 1 = 0) (h2 : (D : Fin 3 → KV.Ass K (Fin 3)) 2 = 0) :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 1
        (ArrowAlgebra.upper D 0) : ArrowAlgebra K 3) = ArrowAlgebra.of K (arrow 1 0) := by
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [Fin.sum_univ_three, sum_fun_one, Submodule.coe_add, Submodule.coe_smul, h0, h1, h2,
    map_zero, zero_smul, add_zero, List.ofFn_succ, List.ofFn_zero, KV.Ass.coeff_gen]
  simp only [show ([0] : List (Fin 3)) ≠ [1] by decide, show ([2] : List (Fin 3)) ≠ [1] by decide,
    if_false, if_true, zero_smul, one_smul, zero_add, add_zero]
  have h1 : tree (0 : Fin 3) [1] = arrow 1 0 := by decide
  rw [h1]
  exact homogeneous_eq K (arrow (1 : Fin 3) 0) (d := 1) (by decide)

/-- The term of degree two of the tree of `[x₁, x₂]` planted on the third of three strands:
the commutator of the arrows from strands one and two. -/
theorem upper_three_bracket (D : KV.tder K 3)
    (h0 : (D : Fin 3 → KV.Ass K (Fin 3)) 0 = 0) (h1 : (D : Fin 3 → KV.Ass K (Fin 3)) 1 = 0)
    (h2 : (D : Fin 3 → KV.Ass K (Fin 3)) 2 =
      KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0) :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 2
        (ArrowAlgebra.upper D 0) : ArrowAlgebra K 3) =
      ArrowAlgebra.of K (arrow 0 2) * ArrowAlgebra.of K (arrow 1 2) -
        ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow 0 2) := by
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [Fin.sum_univ_three, sum_fun_two, Submodule.coe_add, Submodule.coe_smul, h0, h1, h2,
    map_zero, zero_smul, zero_add, List.ofFn_succ, List.ofFn_zero, map_sub,
    KV.Ass.coeff_gen_mul, KV.Ass.coeff_gen, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp only [List.head?_cons, List.tail_cons,
    show (some (0 : Fin 3) = some 1) = False by decide,
    show (some (1 : Fin 3) = some 0) = False by decide,
    show (some (2 : Fin 3) = some 0) = False by decide,
    show (some (2 : Fin 3) = some 1) = False by decide,
    show (([0] : List (Fin 3)) = [1]) = False by decide,
    show (([1] : List (Fin 3)) = [0]) = False by decide,
    show (([2] : List (Fin 3)) = [0]) = False by decide,
    show (([2] : List (Fin 3)) = [1]) = False by decide,
    if_true, if_false, sub_zero, zero_sub, sub_self, zero_smul, one_smul, neg_smul, add_zero,
    zero_add]
  have t1 : tree (2 : Fin 3) [0, 1] = arrow 0 2 * arrow 1 2 := by decide
  have t2 : tree (2 : Fin 3) [1, 0] = arrow 1 2 * arrow 0 2 := by decide
  rw [t1, t2, homogeneous_eq K (arrow (0 : Fin 3) 2 * arrow 1 2) (d := 2) (by decide),
    homogeneous_eq K (arrow (1 : Fin 3) 2 * arrow 0 2) (d := 2) (by decide),
    ArrowAlgebra.of_mul, ArrowAlgebra.of_mul, sub_eq_add_neg]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `(x₂, 0, 0)` is a tangential derivation of three letters. -/
theorem gen_mem_tder_three :
    (![KV.Ass.gen 1, 0, 0] : Fin 3 → KV.Ass K (Fin 3)) ∈ KV.tder K 3 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · refine ⟨KV.gen_mem_lie 1, ?_⟩
    change KV.Ass.coeff [0] (KV.Ass.gen (1 : Fin 3) : KV.Ass K (Fin 3)) = 0
    rw [KV.Ass.coeff_gen, if_neg (by decide)]
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `(0, 0, [x₁, x₂])` is a tangential derivation of three letters. -/
theorem bracket_mem_tder_three :
    (![0, 0, KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0] :
      Fin 3 → KV.Ass K (Fin 3)) ∈ KV.tder K 3 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩
  · refine ⟨KV.mul_sub_mul_mem_lie (KV.gen_mem_lie 0) (KV.gen_mem_lie 1), ?_⟩
    change KV.Ass.coeff [2] (KV.Ass.gen (0 : Fin 3) * KV.Ass.gen 1 -
      KV.Ass.gen 1 * KV.Ass.gen 0 : KV.Ass K (Fin 3)) = 0
    rw [map_sub, KV.Ass.coeff_gen_mul, KV.Ass.coeff_gen_mul, if_neg (by decide),
      if_neg (by decide), sub_zero]

/-- The commutator of `u(D)` with the arrow from strand one to strand three is the tree of
`D(x₁) = [x₁, x₂]` planted on strand three, for the tuple `D = (x₂, 0, 0)`: the heads of a
tree follow the letters of its words upwards. -/
theorem upper_commutator :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 1
          (ArrowAlgebra.upper (⟨![KV.Ass.gen 1, 0, 0], gen_mem_tder_three K⟩ : KV.tder K 3) 0) :
          ArrowAlgebra K 3) *
        ArrowAlgebra.of K (arrow 0 2) -
      ArrowAlgebra.of K (arrow 0 2) *
        (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 1
          (ArrowAlgebra.upper (⟨![KV.Ass.gen 1, 0, 0], gen_mem_tder_three K⟩ : KV.tder K 3) 0) :
          ArrowAlgebra K 3) =
      GradedCompletion.component (ArrowAlgebra.degreePart K 3) 2
        (ArrowAlgebra.upper
          (⟨![0, 0, KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0],
            bracket_mem_tder_three K⟩ : KV.tder K 3) 0) := by
  rw [upper_three_gen K _ rfl rfl rfl, upper_three_bracket K _ rfl rfl rfl]
  have h := fourT_swap K
  rw [← sub_eq_zero, ← h]
  abel

/-- **The wheel of a cyclic word**: its expansions at its spokes are equal in the algebra, for every
word. -/
theorem wheel_cut_rotate [CharZero K] (v : List (Fin n)) (r : ℕ) :
    ((wheelTerms (v.rotate r)).map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum =
      ((wheelTerms v).map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum :=
  StrandWords.wheelClass_rotate v r

/-- The two expansions of the wheel of the cyclic word `x₁ x₂` on two strands, at its second
and at its first spoke, are equal in the algebra. -/
theorem wheel_cut_two [CharZero K] :
    ((wheelTerms ([0, 1] : List (Fin 2))).map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum =
      ((wheelTerms ([1, 0] : List (Fin 2))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum :=
  wheel_cut_rotate K [1, 0] 1

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `([x₁, x₂], 0)` is a tangential derivation of two letters. -/
theorem bracket_mem_tder :
    (![KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0, 0] :
      Fin 2 → KV.Ass K (Fin 2)) ∈ KV.tder K 2 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · refine ⟨KV.mul_sub_mul_mem_lie (KV.gen_mem_lie 0) (KV.gen_mem_lie 1), ?_⟩
    change KV.Ass.coeff [0] (KV.Ass.gen (0 : Fin 2) * KV.Ass.gen 1 -
      KV.Ass.gen 1 * KV.Ass.gen 0 : KV.Ass K (Fin 2)) = 0
    rw [map_sub, KV.Ass.coeff_gen_mul, KV.Ass.coeff_gen_mul, if_pos (by decide),
      if_neg (by decide), KV.Ass.coeff_gen, if_neg (by decide), sub_zero]
  · exact ⟨(KV.lie K (Fin 2)).zero_mem, map_zero _⟩

/-- The trees of the words `x₁ x₂` and `x₂ x₁` with their heads on the first strand have
their two heads above the tail that stands on this strand, in the order of the word. Hence
the term of degree two of the trees of the tuple `([x₁, x₂], 0)` on two strands, with their
heads above their tails: the map `u`, not the map `l` that plants the heads below the
tails. -/
theorem upper_two_bracket (D : KV.tder K 2)
    (h0 : (D : Fin 2 → KV.Ass K (Fin 2)) 0 =
      KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0)
    (h1 : (D : Fin 2 → KV.Ass K (Fin 2)) 1 = 0) :
    tree (0 : Fin 2) [0, 1] = ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]] ∧
      tree (0 : Fin 2) [1, 0] = ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]] ∧
      (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
          (ArrowAlgebra.upper D 0) : ArrowAlgebra K 2) =
        ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]]) -
          ArrowAlgebra.of K (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]]) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [Fin.sum_univ_two, sum_fun_two, Submodule.coe_add, Submodule.coe_smul, h0, h1,
    map_zero, zero_smul, add_zero, List.ofFn_succ, List.ofFn_zero, map_sub,
    KV.Ass.coeff_gen_mul, KV.Ass.coeff_gen, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp only [List.head?_cons, List.tail_cons,
    show (some (0 : Fin 2) = some 1) = False by decide,
    show (some (1 : Fin 2) = some 0) = False by decide,
    show (([0] : List (Fin 2)) = [1]) = False by decide,
    show (([1] : List (Fin 2)) = [0]) = False by decide,
    if_true, if_false, sub_zero, zero_sub, sub_self, zero_smul, one_smul, neg_smul, add_zero,
    zero_add]
  have t1 : tree (0 : Fin 2) [0, 1] =
      ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]] := by decide
  have t2 : tree (0 : Fin 2) [1, 0] =
      ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]] := by decide
  rw [t1, t2, homogeneous_eq K _ (d := 2) (by decide), homogeneous_eq K _ (d := 2) (by decide),
    sub_eq_add_neg]

/-- The coefficients of the word `x_y x_z`. -/
theorem coeff_gen_mul_gen {m : ℕ} (y z : Fin m) (w : List (Fin m)) :
    KV.Ass.coeff w (KV.Ass.gen y * KV.Ass.gen z : KV.Ass K (Fin m)) =
      if w = [y, z] then 1 else 0 := by
  have h := KV.Ass.coeff_prod_map_gen (K := K) [y, z] w
  rwa [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one] at h

/-- On two strands the term of degree two of the wheels of the class of a series is the
combination of the wheels of the cyclic words `x₁ x₁`, `x₁ x₂` and `x₂ x₂`, each expanded at
its last letter: the wheel of `x₁ x₂` takes the sum of the coefficients of the words `x₁ x₂`
and `x₂ x₁`. -/
theorem wheelSum_mk_component_two [CharZero K] (x : KV.Ass K (Fin 2)) :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
        (ArrowAlgebra.wheelsOfTr (KV.tr.mk x)) : ArrowAlgebra K 2) =
      KV.Ass.coeff [0, 0] x • ((wheelTerms ([0, 0] : List (Fin 2))).map fun t =>
          (t.1 : K) • ArrowAlgebra.of K t.2).sum +
        (KV.Ass.coeff [0, 1] x + KV.Ass.coeff [1, 0] x) •
          ((wheelTerms ([0, 1] : List (Fin 2))).map fun t =>
            (t.1 : K) • ArrowAlgebra.of K t.2).sum +
        KV.Ass.coeff [1, 1] x • ((wheelTerms ([1, 1] : List (Fin 2))).map fun t =>
          (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
  rw [wheelSum_mk_component]
  simp only [Fin.sum_univ_two, sum_fun_two, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.succ_zero_eq_one,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, List.rotate_zero,
    show ([0, 0] : List (Fin 2)).rotate 1 = [0, 0] from rfl,
    show ([0, 1] : List (Fin 2)).rotate 1 = [1, 0] from rfl,
    show ([1, 0] : List (Fin 2)).rotate 1 = [0, 1] from rfl,
    show ([1, 1] : List (Fin 2)).rotate 1 = [1, 1] from rfl]
  rw [coe_sum_homogeneous K _ (by decide), coe_sum_homogeneous K _ (by decide),
    coe_sum_homogeneous K _ (by decide), coe_sum_homogeneous K _ (by decide),
    ← wheel_cut_two K]
  have h2 : ∀ a b : K, ((2 : ℕ) : K)⁻¹ * (a + b) + ((2 : ℕ) : K)⁻¹ * (b + a) = a + b := by
    intro a b
    push_cast
    field_simp
    ring
  have h1 : ∀ a : K, ((2 : ℕ) : K)⁻¹ * (a + a) = a := by
    intro a
    push_cast
    field_simp
    ring
  rw [h1, h1, add_assoc, add_assoc, ← add_assoc (_ • _) (_ • _) (_ • _), ← add_smul, h2]

/-- The divergence of the tuple `([x₁, x₂], 0)` is `-tr(x₁ x₂)`. -/
theorem div_bracket_two :
    KV.div (![KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0, 0] :
      Fin 2 → KV.Ass K (Fin 2)) = -KV.tr.mk (KV.Ass.gen 0 * KV.Ass.gen 1) := by
  rw [KV.div_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_zero, mul_zero, add_zero,
    KV.Ass.partialDeriv_mul_gen]
  rw [if_pos trivial, if_neg (by decide), mul_sub, mul_zero, map_sub, map_zero, zero_sub]

/-- Definition 3.21 and Proposition 3.23 of the source in degree two, for the tangential
derivation `D = ([x₁, x₂], 0)`: the trees of `D` with their heads below their tails, minus
the trees with their heads above them, are the wheels of the divergence of `D`, which is
`-tr(x₁ x₂)`. This fixes the sign of the wheels. -/
theorem lower_sub_upper [CharZero K] :
    ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 0], [Sum.inl 1]]) -
        ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]]) -
        GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
          (ArrowAlgebra.upper
            (⟨![KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0, 0],
              bracket_mem_tder K⟩ : KV.tder K 2) 0) =
      GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
        (ArrowAlgebra.wheelsOfTr (KV.div (![KV.Ass.gen 0 * KV.Ass.gen 1 -
          KV.Ass.gen 1 * KV.Ass.gen 0, 0] : Fin 2 → KV.Ass K (Fin 2)))) := by
  rw [(upper_two_bracket K _ rfl rfl).2.2, div_bracket_two, map_neg, map_neg,
    wheelSum_mk_component_two]
  simp only [coeff_gen_mul_gen,
    show (([0, 0] : List (Fin 2)) = [0, 1]) = False by decide,
    show (([1, 0] : List (Fin 2)) = [0, 1]) = False by decide,
    show (([1, 1] : List (Fin 2)) = [0, 1]) = False by decide,
    if_true, if_false, zero_smul, add_zero, zero_add, one_smul]
  rw [wheel_cut_two K]
  have hv : wheelTerms ([1, 0] : List (Fin 2)) =
      [(1, ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]]),
        (-1, ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]]),
        (-1, ofWord ![[Sum.inr 1, Sum.inr 0, Sum.inl 1], [Sum.inl 0]]),
        (1, ofWord ![[Sum.inl 1, Sum.inr 1, Sum.inr 0], [Sum.inl 0]])] := by decide
  rw [hv]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero]
  have e1 := of_eq_of_rename K
    (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 0], [Sum.inl 1]] : StrandDiagram 2)
    (ofWord ![[Sum.inr 1, Sum.inr 0, Sum.inl 1], [Sum.inl 0]]) (fun a => 1 - a) (by decide)
  have e2 := of_eq_of_rename K
    (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]] : StrandDiagram 2)
    (ofWord ![[Sum.inl 1, Sum.inr 1, Sum.inr 0], [Sum.inl 0]]) (fun a => 1 - a) (by decide)
  rw [e1, e2]
  abel

/-- On two strands the wheel of the cyclic word `x₁ x₂` is its expansion at either spoke:
the term of degree two of the wheels of `tr(x₁ x₂)` is the expansion of the wheel at its
second spoke, and also the expansion at its first spoke. -/
theorem wheelSum_two_strands [CharZero K] :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
          (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk (KV.Ass.gen 0 * KV.Ass.gen 1)))) :
          ArrowAlgebra K 2) =
        ArrowAlgebra.of K (ofWord ![[Sum.inl 0], [Sum.inr 0, Sum.inr 1, Sum.inl 1]]) -
          ArrowAlgebra.of K (ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0, Sum.inr 1]]) -
          ArrowAlgebra.of K (ofWord ![[Sum.inl 0], [Sum.inr 1, Sum.inr 0, Sum.inl 1]]) +
          ArrowAlgebra.of K (ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 1, Sum.inr 0]]) ∧
      (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
          (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk (KV.Ass.gen 0 * KV.Ass.gen 1)))) :
          ArrowAlgebra K 2) =
        ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]]) -
          ArrowAlgebra.of K (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]]) -
          ArrowAlgebra.of K (ofWord ![[Sum.inr 1, Sum.inr 0, Sum.inl 1], [Sum.inl 0]]) +
          ArrowAlgebra.of K (ofWord ![[Sum.inl 1, Sum.inr 1, Sum.inr 0], [Sum.inl 0]]) := by
  simp only [ArrowAlgebra.wheelSum_mk]
  have hA : wheelTerms ([0, 1] : List (Fin 2)) =
      [(1, ofWord ![[Sum.inl 0], [Sum.inr 0, Sum.inr 1, Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0, Sum.inr 1]]),
        (-1, ofWord ![[Sum.inl 0], [Sum.inr 1, Sum.inr 0, Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 0], [Sum.inl 1, Sum.inr 1, Sum.inr 0]])] := by decide
  have hB : wheelTerms ([1, 0] : List (Fin 2)) =
      [(1, ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]]),
        (-1, ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]]),
        (-1, ofWord ![[Sum.inr 1, Sum.inr 0, Sum.inl 1], [Sum.inl 0]]),
        (1, ofWord ![[Sum.inl 1, Sum.inr 1, Sum.inr 0], [Sum.inl 0]])] := by decide
  have hcut := wheel_cut_two K
  have key : (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
      (ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.Ass.gen 0 * KV.Ass.gen 1))) : ArrowAlgebra K 2) =
      ((wheelTerms ([0, 1] : List (Fin 2))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
    rw [wheelSum_mk_component_two]
    simp only [coeff_gen_mul_gen,
      show (([0, 0] : List (Fin 2)) = [0, 1]) = False by decide,
      show (([1, 0] : List (Fin 2)) = [0, 1]) = False by decide,
      show (([1, 1] : List (Fin 2)) = [0, 1]) = False by decide,
      if_true, if_false, zero_smul, add_zero, zero_add, one_smul]
  refine ⟨?_, ?_⟩
  · rw [key, hA]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      one_smul, Int.cast_neg, neg_smul, add_zero]
    abel
  · rw [key, hcut, hB]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      one_smul, Int.cast_neg, neg_smul, add_zero]
    abel

end Algebraic

/-! ### A wheel with three spokes on three strands -/

section ThreeSpokes

variable (K : Type*) [Field K] {n : ℕ}

/-- The expansions of the wheel of the cyclic word `x₂ x₃ x₁` on three strands at its last
spoke and at its second spoke are equal in the algebra. -/
theorem wheel_cut_three_left [CharZero K] :
    ((wheelTerms ([1, 2, 0] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum =
      ((wheelTerms ([2, 0, 1] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum :=
  (wheel_cut_rotate K [1, 2, 0] 1).symm

/-- The expansions of the wheel of the cyclic word `x₂ x₃ x₁` on three strands at its last
spoke and at its first spoke are equal in the algebra. -/
theorem wheel_cut_three_right [CharZero K] :
    ((wheelTerms ([1, 2, 0] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum =
      ((wheelTerms ([0, 1, 2] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum :=
  wheel_cut_rotate K [0, 1, 2] 1

/-- A sum over the words of `d` letters, weighted by the coefficients of their `r`-th
rotations in the word `v`, picks out the one word whose `r`-th rotation is `v`. -/
theorem sum_coeff_rotate {M : Type*} [AddCommGroup M] [Module K M] {m d : ℕ}
    (v : List (Fin m)) (r : ℕ) (w₀ : Fin d → Fin m) (h₀ : (List.ofFn w₀).rotate r = v)
    (h : ∀ w : Fin d → Fin m, (List.ofFn w).rotate r = v → w = w₀)
    (f : (Fin d → Fin m) → M) :
    ∑ w : Fin d → Fin m,
        KV.Ass.coeff ((List.ofFn w).rotate r) ((v.map KV.Ass.gen).prod : KV.Ass K (Fin m)) •
          f w = f w₀ := by
  rw [Finset.sum_eq_single w₀]
  · rw [KV.Ass.coeff_prod_map_gen, if_pos h₀, one_smul]
  · intro w _ hw
    rw [KV.Ass.coeff_prod_map_gen, if_neg fun hh => hw (h w hh), zero_smul]
  · intro hw
    exact absurd (Finset.mem_univ _) hw

/-- A sum over the words of `d` letters, weighted by their coefficients in the word `v`, picks
out the word `v`. -/
theorem sum_coeff_word {M : Type*} [AddCommGroup M] [Module K M] {m d : ℕ}
    (v : List (Fin m)) (w₀ : Fin d → Fin m) (h₀ : List.ofFn w₀ = v)
    (f : (Fin d → Fin m) → M) :
    ∑ w : Fin d → Fin m,
        KV.Ass.coeff (List.ofFn w) ((v.map KV.Ass.gen).prod : KV.Ass K (Fin m)) • f w =
      f w₀ := by
  have h := sum_coeff_rotate K v 0 w₀ (by rw [List.rotate_zero, h₀])
    (fun w hw => List.ofFn_injective (by rw [List.rotate_zero] at hw; rw [hw, h₀])) f
  simpa only [List.rotate_zero] using h

/-- The Lie word `[x₂, [x₃, x₁]]` as a combination of four words. -/
theorem comb_three_eq :
    (KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
        (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1 :
        KV.Ass K (Fin 3)) =
      (([1, 2, 0] : List (Fin 3)).map KV.Ass.gen).prod -
        (([1, 0, 2] : List (Fin 3)).map KV.Ass.gen).prod -
        (([2, 0, 1] : List (Fin 3)).map KV.Ass.gen).prod +
        (([0, 2, 1] : List (Fin 3)).map KV.Ass.gen).prod := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
  abel

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `([x₂, [x₃, x₁]], 0, 0)` is a tangential derivation of three letters. -/
theorem comb_mem_tder_three :
    (![KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
        (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1, 0, 0] :
      Fin 3 → KV.Ass K (Fin 3)) ∈ KV.tder K 3 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · refine ⟨KV.mul_sub_mul_mem_lie (KV.gen_mem_lie 1)
      (KV.mul_sub_mul_mem_lie (KV.gen_mem_lie 2) (KV.gen_mem_lie 0)), ?_⟩
    change KV.Ass.coeff [0] (KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 -
      KV.Ass.gen 0 * KV.Ass.gen 2) - (KV.Ass.gen 2 * KV.Ass.gen 0 -
      KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1 : KV.Ass K (Fin 3)) = 0
    rw [comb_three_eq, map_add, map_sub, map_sub, KV.Ass.coeff_prod_map_gen,
      KV.Ass.coeff_prod_map_gen, KV.Ass.coeff_prod_map_gen, KV.Ass.coeff_prod_map_gen,
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩
  · exact ⟨(KV.lie K (Fin 3)).zero_mem, map_zero _⟩

/-- The term of degree three of the trees of the tuple `([x₂, [x₃, x₁]], 0, 0)` on three
strands: the four words of the Lie word, with their heads on the first strand above the tail
that stands there. -/
theorem upper_three_comb (D : KV.tder K 3)
    (h0 : (D : Fin 3 → KV.Ass K (Fin 3)) 0 =
      KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
        (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1)
    (h1 : (D : Fin 3 → KV.Ass K (Fin 3)) 1 = 0) (h2 : (D : Fin 3 → KV.Ass K (Fin 3)) 2 = 0) :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
        (ArrowAlgebra.upper D 0) : ArrowAlgebra K 3) =
      ArrowAlgebra.of K
          (ofWord ![[Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 1]]) -
        ArrowAlgebra.of K
          (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 2]]) -
        ArrowAlgebra.of K
          (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 0]]) +
        ArrowAlgebra.of K
          (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 1]]) := by
  rw [upper_tder]
  rw [GradedCompletion.component_mk]
  simp only [Fin.sum_univ_three, h0, h1, h2, map_zero, zero_smul, Finset.sum_const_zero,
    add_zero, comb_three_eq, map_add, map_sub, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_coeff_word K [1, 2, 0] ![1, 2, 0] (by decide)
      (fun w => ArrowAlgebra.homogeneous K 3 (tree (0 : Fin 3) (List.ofFn w))),
    sum_coeff_word K [1, 0, 2] ![1, 0, 2] (by decide)
      (fun w => ArrowAlgebra.homogeneous K 3 (tree (0 : Fin 3) (List.ofFn w))),
    sum_coeff_word K [2, 0, 1] ![2, 0, 1] (by decide)
      (fun w => ArrowAlgebra.homogeneous K 3 (tree (0 : Fin 3) (List.ofFn w))),
    sum_coeff_word K [0, 2, 1] ![0, 2, 1] (by decide)
      (fun w => ArrowAlgebra.homogeneous K 3 (tree (0 : Fin 3) (List.ofFn w)))]
  have t1 : tree (0 : Fin 3) (List.ofFn ![1, 2, 0]) =
      ofWord ![[Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 1]] := by
    decide
  have t2 : tree (0 : Fin 3) (List.ofFn ![1, 0, 2]) =
      ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 2]] := by
    decide
  have t3 : tree (0 : Fin 3) (List.ofFn ![2, 0, 1]) =
      ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 0]] := by
    decide
  have t4 : tree (0 : Fin 3) (List.ofFn ![0, 2, 1]) =
      ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 1]] := by
    decide
  rw [t1, t2, t3, t4, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sub,
    homogeneous_eq K _ (d := 3) (by decide), homogeneous_eq K _ (d := 3) (by decide),
    homogeneous_eq K _ (d := 3) (by decide), homogeneous_eq K _ (d := 3) (by decide)]

/-- The divergence of the tuple `([x₂, [x₃, x₁]], 0, 0)` is the cyclic word `x₁ x₂ x₃`: of the
four words of the Lie word only `x₂ x₃ x₁` ends with `x₁`. -/
theorem div_comb_three :
    KV.div (![KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
        (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1, 0, 0] :
      Fin 3 → KV.Ass K (Fin 3)) =
      KV.tr.mk ((([0, 1, 2] : List (Fin 3)).map KV.Ass.gen).prod) := by
  have h : (KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
      (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1 :
      KV.Ass K (Fin 3)) =
      KV.Ass.gen 1 * KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 1 * KV.Ass.gen 0 * KV.Ass.gen 2 -
        KV.Ass.gen 2 * KV.Ass.gen 0 * KV.Ass.gen 1 +
        KV.Ass.gen 0 * KV.Ass.gen 2 * KV.Ass.gen 1 := by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc]
    abel
  rw [KV.div_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_zero, mul_zero, add_zero, h, map_add, map_sub,
    KV.Ass.partialDeriv_mul_gen]
  rw [if_pos trivial, if_neg (by decide), if_neg (by decide), if_neg (by decide), sub_zero,
    sub_zero, add_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- On three strands the term of degree three of the wheels of the cyclic word `x₁ x₂ x₃` is
the expansion of its wheel at the spoke of `x₁`, with the tree of `[x₂, [x₃, x₁]]`: the three
expansions, at the three spokes, are equal, and the wheel is their mean. -/
theorem wheelSum_mk_three [CharZero K] :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
        (ArrowAlgebra.wheelsOfTr (KV.tr.mk ((([0, 1, 2] : List (Fin 3)).map KV.Ass.gen).prod :
          KV.Ass K (Fin 3)))) : ArrowAlgebra K 3) =
      ((wheelTerms ([1, 2, 0] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum := by
  rw [wheelSum_mk_component]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add, add_smul,
    Finset.sum_add_distrib, mul_smul]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
  have s0 := sum_coeff_rotate K ([0, 1, 2] : List (Fin 3)) 0 ![0, 1, 2] (by decide)
    (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
      (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
  have s1 := sum_coeff_rotate K ([0, 1, 2] : List (Fin 3)) 1 ![2, 0, 1] (by decide)
    (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
      (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
  have s2 := sum_coeff_rotate K ([0, 1, 2] : List (Fin 3)) 2 ![1, 2, 0] (by decide)
    (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
      (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
  rw [s0, s1, s2]
  have l0 : List.ofFn (![0, 1, 2] : Fin 3 → Fin 3) = [0, 1, 2] := by decide
  have l1 : List.ofFn (![2, 0, 1] : Fin 3 → Fin 3) = [2, 0, 1] := by decide
  have l2 : List.ofFn (![1, 2, 0] : Fin 3 → Fin 3) = [1, 2, 0] := by decide
  rw [l0, l1, l2, coe_sum_homogeneous K _ (by decide), coe_sum_homogeneous K _ (by decide),
    coe_sum_homogeneous K _ (by decide), ← wheel_cut_three_left K, ← wheel_cut_three_right K,
    ← add_smul, ← add_smul]
  have h3 : ((3 : ℕ) : K)⁻¹ + ((3 : ℕ) : K)⁻¹ + ((3 : ℕ) : K)⁻¹ = 1 := by
    have h0 : ((3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by decide)
    field_simp
    norm_num
  rw [h3, one_smul]

/-- Definition 3.21 and Proposition 3.23 of the source in degree three, on three strands,
for the tangential derivation `D = ([x₂, [x₃, x₁]], 0, 0)`: the trees of `D` with their heads
below the tail on the first strand, minus the trees with their heads above it, are the wheels
of the divergence of `D`, the cyclic word `x₁ x₂ x₃`. With three distinct letters this fixes
the direction in which the word of a wheel is read: the tree of `[x₂, [x₃, x₁]]` closed at
its last leaf is the wheel of `x₁ x₂ x₃`, not of the reversed word. -/
theorem lower_sub_upper_three [CharZero K] :
    ArrowAlgebra.of K
          (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]]) -
        ArrowAlgebra.of K
          (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 1], [Sum.inl 0], [Sum.inl 2]]) -
        ArrowAlgebra.of K
          (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 1], [Sum.inl 2], [Sum.inl 0]]) +
        ArrowAlgebra.of K
          (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0], [Sum.inl 2], [Sum.inl 1]]) -
        GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
          (ArrowAlgebra.upper
            (⟨![KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
              (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1, 0, 0],
              comb_mem_tder_three K⟩ : KV.tder K 3) 0) =
      GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
        (ArrowAlgebra.wheelsOfTr (KV.div
          (![KV.Ass.gen 1 * (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) -
            (KV.Ass.gen 2 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 2) * KV.Ass.gen 1, 0, 0] :
            Fin 3 → KV.Ass K (Fin 3)))) := by
  rw [upper_three_comb K _ rfl rfl rfl, div_comb_three, wheelSum_mk_three]
  have hA : wheelTerms ([1, 2, 0] : List (Fin 3)) =
      [(1, ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 1]]),
        (-1, ofWord ![[Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0], [Sum.inl 0], [Sum.inl 1]]),
        (-1, ofWord ![[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1], [Sum.inl 0], [Sum.inl 1]]),
        (1, ofWord ![[Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 2, Sum.inr 2, Sum.inr 1, Sum.inr 0], [Sum.inl 0], [Sum.inl 1]])] :=
    by decide
  rw [hA]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero]
  have l2 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 1], [Sum.inl 0], [Sum.inl 2]])
    (ofWord ![[Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]])
    (fun k => (3 - k) % 3) (by decide)
  have l3 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 1], [Sum.inl 2], [Sum.inl 0]])
    (ofWord ![[Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]])
    (fun k => (k + 1) % 3) (by decide)
  have l4 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 0], [Sum.inl 2], [Sum.inl 1]])
    (ofWord ![[Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 2], [Sum.inl 0], [Sum.inl 1]])
    (fun k => 2 - k) (by decide)
  have u2 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 0], [Sum.inl 2]])
    (ofWord ![[Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1], [Sum.inl 0], [Sum.inl 1]])
    (fun k => (3 - k) % 3) (by decide)
  have u3 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 0]])
    (ofWord ![[Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0], [Sum.inl 0], [Sum.inl 1]])
    (fun k => (k + 1) % 3) (by decide)
  have u4 := of_eq_of_rename K (n := 3)
    (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2], [Sum.inl 2], [Sum.inl 1]])
    (ofWord ![[Sum.inl 2, Sum.inr 2, Sum.inr 1, Sum.inr 0], [Sum.inl 0], [Sum.inl 1]])
    (fun k => 2 - k) (by decide)
  linear_combination (norm := abel) -l2 - l3 + l4 + u2 + u3 - u4

end ThreeSpokes

/-! ### Counting tails: arrows are not zero -/

section Counting

variable (K : Type*) [Field K] {n : ℕ}

/-- The number of arrow tails on strand `i` of a family of words. -/
def tailCount (i : Fin n) (w : Fin n → List (ℕ ⊕ ℕ)) : ℕ :=
  ((w i).filter Sum.isLeft).length

/-- Families of words that agree strand by strand up to the order of the letters give
diagrams with the same number of tails on every strand. -/
theorem tailCount_ofWord_eq_of_perm (i : Fin n) {w w' : Fin n → List (ℕ ⊕ ℕ)}
    (h : ∀ k, (w k).Perm (w' k)) : tailCount i (ofWord w).1 = tailCount i (ofWord w').1 := by
  have hp : (ArrowWord.ends w).Perm (ArrowWord.ends w') :=
    List.Perm.flatMap_left _ fun k _ => h k
  by_cases hw : ArrowWord.IsValid w
  · have hw' := (ArrowWord.isValid_iff_of_perm hp).1 hw
    rw [ofWord_val hw, ofWord_val hw']
    unfold tailCount
    exact ((h i).filter _).length_eq
  · have hw' : ¬ArrowWord.IsValid w' := fun h' => hw ((ArrowWord.isValid_iff_of_perm hp).2 h')
    have h1 : ofWord w = empty n := dif_neg hw
    have h2 : ofWord w' = empty n := dif_neg hw'
    rw [h1, h2]

/-- Moving an arrow end to either side of another end gives the same number of tails on every
strand. -/
theorem tailCount_reattach (i : Fin n) (D : StrandDiagram n) (m m' : ℕ ⊕ ℕ) :
    tailCount i (D.reattach m m' true).1 = tailCount i (D.reattach m m' false).1 := by
  refine tailCount_ofWord_eq_of_perm i fun k => List.Perm.flatMap_left _ fun e _ => ?_
  by_cases h1 : e = m
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : e = m'
    · rw [if_pos h2, if_pos h2]
      exact List.Perm.swap _ _ _
    · rw [if_neg h2, if_neg h2]

/-- The numbers of tails add under stacking. -/
theorem tailCount_mul (i : Fin n) (D E : StrandDiagram n) :
    tailCount i (D * E).1 = tailCount i D.1 + tailCount i E.1 := by
  change tailCount i (stack D E).1 = _
  rw [stack_val]
  unfold tailCount
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 2
  refine List.filter_congr fun e _ => ?_
  cases e <;> rfl

/-- The algebra homomorphism from formal combinations of arrow diagrams to polynomials that
sends a diagram to the power of the variable counting the tails on strand `i`. -/
noncomputable def tailHom (i : Fin n) :
    MonoidAlgebra K (StrandDiagram n) →ₐ[K] Polynomial K :=
  MonoidAlgebra.lift K (Polynomial K) (StrandDiagram n)
    { toFun := fun D => Polynomial.X ^ tailCount i D.1
      map_one' := by
        have h : tailCount i (1 : StrandDiagram n).1 = 0 := rfl
        rw [h, pow_zero]
      map_mul' := fun D E => by rw [tailCount_mul, pow_add] }

/-- The value of the tail count homomorphism on a multiple of a diagram. -/
theorem tailHom_single (i : Fin n) (D : StrandDiagram n) (c : K) :
    tailHom K i (MonoidAlgebra.single D c) = c • Polynomial.X ^ tailCount i D.1 := by
  unfold tailHom
  rw [MonoidAlgebra.lift_single]
  rfl

/-- The tail count homomorphism vanishes on the relations of arrow diagrams. -/
theorem tailHom_rel (i : Fin n) (r : MonoidAlgebra K (StrandDiagram n))
    (hr : r ∈ arrowRelations K n) : tailHom K i r = 0 := by
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, -, -, -, rfl | rfl⟩) | ⟨D, a, -, rfl⟩
  · rw [map_sub, tailHom_single, tailHom_single]
    have h : tailCount i D'.1 = tailCount i D.1 := by
      rw [hσ]
      unfold tailCount ArrowWord.rename
      rw [List.filter_map, List.length_map]
      congr 2
      funext e
      cases e <;> rfl
    rw [h, sub_self]
  · have h := tailCount_reattach i D (Sum.inl a) (Sum.inl b)
    simp [formalSum, StrandDiagram.tcTerms, tailHom_single, h]
  · have h1 := tailCount_reattach i D (Sum.inr a) (Sum.inl b)
    have h2 := tailCount_reattach i D (Sum.inr a) (Sum.inr b)
    simp [formalSum, StrandDiagram.fourTTerms, tailHom_single, h1, h2]
  · have h := tailCount_reattach i D (Sum.inr a) (Sum.inl a)
    simp [formalSum, StrandDiagram.riTerms, tailHom_single, h]

/-- Counting the tails on a strand is an algebra homomorphism from the algebra of arrow
diagrams to polynomials in one variable: a diagram goes to the power of the variable given by
its number of tails on strand `i`. -/
theorem exists_tailHom (i : Fin n) :
    ∃ φ : ArrowAlgebra K n →ₐ[K] Polynomial K, ∀ D : StrandDiagram n,
      φ (ArrowAlgebra.of K D) = Polynomial.X ^ tailCount i D.1 := by
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ TwoSidedIdeal.ker (tailHom K i) :=
    TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (tailHom_rel K i r hr)
  refine ⟨Ideal.Quotient.liftₐ _ (tailHom K i) fun x hx =>
    (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx)), fun D => ?_⟩
  change tailHom K i (MonoidAlgebra.single D 1) = _
  rw [tailHom_single, one_smul]

/-- A single arrow between two strands is not zero in `ArrowAlgebra K 2`. -/
theorem of_arrow_ne_zero : ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_tailHom K (0 : Fin 2)
  intro h
  have h1 := hφ (arrow 0 1)
  rw [h, map_zero] at h1
  have h2 : tailCount (0 : Fin 2) (arrow (0 : Fin 2) 1).1 = 1 := by decide
  rw [h2, pow_one] at h1
  exact Polynomial.X_ne_zero h1.symm

/-- The two arrows between two strands are different in `ArrowAlgebra K 2`, and neither is a
multiple of the other. -/
theorem of_arrow_ne_smul (c : K) :
    ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ≠ c • ArrowAlgebra.of K (arrow 1 0) := by
  obtain ⟨φ, hφ⟩ := exists_tailHom K (0 : Fin 2)
  intro h
  have h1 := congrArg φ h
  rw [map_smul, hφ, hφ] at h1
  have h2 : tailCount (0 : Fin 2) (arrow (0 : Fin 2) 1).1 = 1 := by decide
  have h3 : tailCount (0 : Fin 2) (arrow (1 : Fin 2) 0).1 = 0 := by decide
  rw [h2, h3, pow_one, pow_zero] at h1
  have h4 := congrArg (fun p => Polynomial.coeff p 1) h1
  simp [Polynomial.coeff_one] at h4

/-- An arrow does not lie in the part of degree zero. -/
theorem of_arrow_not_mem_degreePart_zero :
    ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ∉ ArrowAlgebra.degreePart K 2 0 := by
  obtain ⟨φ, hφ⟩ := exists_tailHom K (0 : Fin 2)
  rw [degreePart_zero]
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg φ hc
  rw [map_smul, map_one, hφ] at h1
  have h2 : tailCount (0 : Fin 2) (arrow (0 : Fin 2) 1).1 = 1 := by decide
  rw [h2, pow_one] at h1
  have h4 := congrArg (fun p => Polynomial.coeff p 1) h1
  simp [Polynomial.coeff_one] at h4

/-- The tree of the tuple `(x₂, 0)` is not zero: the map `u` does not vanish in degree one. -/
theorem upper_gen_ne_zero :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
      (ArrowAlgebra.upper (⟨![KV.Ass.gen 1, 0], gen_mem_tder K⟩ : KV.tder K 2) 0) ≠ 0 := by
  intro h
  have h1 := (upper_gen K ⟨![KV.Ass.gen 1, 0], gen_mem_tder K⟩ rfl).2
  rw [h] at h1
  obtain ⟨φ, hφ⟩ := exists_tailHom K (1 : Fin 2)
  have h2 := hφ (arrow 1 0)
  rw [← h1] at h2
  have h3 : tailCount (1 : Fin 2) (arrow (1 : Fin 2) 0).1 = 1 := by decide
  rw [h3, pow_one, map_zero] at h2
  exact Polynomial.X_ne_zero h2.symm

/-- The algebra homomorphism from formal combinations of arrow diagrams to polynomials that
sends a diagram to the power of the variable counting its arrows. -/
noncomputable def degreeHom : MonoidAlgebra K (StrandDiagram n) →ₐ[K] Polynomial K :=
  MonoidAlgebra.lift K (Polynomial K) (StrandDiagram n)
    { toFun := fun D => Polynomial.X ^ D.degree
      map_one' := by
        have h : (1 : StrandDiagram n).degree = 0 := StrandDiagram.degree_empty n
        rw [h, pow_zero]
      map_mul' := fun D E => by
        have h : (D * E).degree = D.degree + E.degree := StrandDiagram.degree_stack D E
        rw [h, pow_add] }

/-- The value of the arrow count homomorphism on a multiple of a diagram. -/
theorem degreeHom_single (D : StrandDiagram n) (c : K) :
    degreeHom K (MonoidAlgebra.single D c) = c • Polynomial.X ^ D.degree := by
  unfold degreeHom
  rw [MonoidAlgebra.lift_single]
  rfl

/-- The arrow count homomorphism vanishes on the relations of arrow diagrams. -/
theorem degreeHom_rel (r : MonoidAlgebra K (StrandDiagram n))
    (hr : r ∈ arrowRelations K n) : degreeHom K r = 0 := by
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, -, -, -, rfl | rfl⟩) | ⟨D, a, -, rfl⟩
  · rw [map_sub, degreeHom_single, degreeHom_single]
    have h : D'.degree = D.degree := by
      unfold StrandDiagram.degree
      rw [hσ]
      exact ArrowWord.degree_rename σ D.1
    rw [h, sub_self]
  · have h := StrandDiagram.degree_reattach D (Sum.inl a) (Sum.inl b)
    simp [formalSum, StrandDiagram.tcTerms, degreeHom_single, h]
  · have h1 := StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inl b)
    have h2 := StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inr b)
    simp [formalSum, StrandDiagram.fourTTerms, degreeHom_single, h1, h2]
  · have h := StrandDiagram.degree_reattach D (Sum.inr a) (Sum.inl a)
    simp [formalSum, StrandDiagram.riTerms, degreeHom_single, h]

/-- Counting arrows is an algebra homomorphism from the algebra of arrow diagrams to
polynomials in one variable: a diagram with `d` arrows goes to the `d`-th power of the
variable, so the relations are homogeneous. -/
theorem exists_degreeHom :
    ∃ φ : ArrowAlgebra K n →ₐ[K] Polynomial K, ∀ D : StrandDiagram n,
      φ (ArrowAlgebra.of K D) = Polynomial.X ^ D.degree := by
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ TwoSidedIdeal.ker (degreeHom K) :=
    TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (degreeHom_rel K r hr)
  refine ⟨Ideal.Quotient.liftₐ _ (degreeHom K) fun x hx =>
    (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx)), fun D => ?_⟩
  change degreeHom K (MonoidAlgebra.single D 1) = _
  rw [degreeHom_single, one_smul]

/-- An algebra homomorphism that counts arrows sends the part of degree `d` to the multiples
of the `d`-th power of the variable. -/
theorem exists_map_eq_smul_of_mem_degreePart (φ : ArrowAlgebra K n →ₐ[K] Polynomial K)
    (hφ : ∀ D : StrandDiagram n, φ (ArrowAlgebra.of K D) = Polynomial.X ^ D.degree) {d : ℕ}
    {x : ArrowAlgebra K n} (hx : x ∈ ArrowAlgebra.degreePart K n d) :
    ∃ c : K, φ x = c • Polynomial.X ^ d := by
  unfold ArrowAlgebra.degreePart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact ⟨1, by rw [hφ, hD, one_smul]⟩
  | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a * c, by rw [map_smul, hc, smul_smul]⟩

/-- The class of a diagram with `d` arrows lies in the part of degree `d` and in no other
part: the parts are the pieces of a grading, not the steps of a filtration. -/
theorem of_not_mem_degreePart (D : StrandDiagram n) {e : ℕ} (h : D.degree ≠ e) :
    ArrowAlgebra.of K D ∉ ArrowAlgebra.degreePart K n e := by
  obtain ⟨φ, hφ⟩ := exists_degreeHom K (n := n)
  intro hD
  obtain ⟨c, hc⟩ := exists_map_eq_smul_of_mem_degreePart K φ hφ hD
  rw [hφ] at hc
  have h1 := congrArg (fun p => Polynomial.coeff p D.degree) hc
  simp only [Polynomial.coeff_X_pow, Polynomial.coeff_smul, if_neg h, smul_zero] at h1
  exact one_ne_zero h1

/-- The unit does not lie in the part of degree one. -/
theorem one_not_mem_degreePart_one :
    (1 : ArrowAlgebra K n) ∉ ArrowAlgebra.degreePart K n 1 := by
  have h := of_not_mem_degreePart K (1 : StrandDiagram n) (e := 1)
    (by rw [show (1 : StrandDiagram n).degree = 0 from StrandDiagram.degree_empty n]; decide)
  have h1 : ArrowAlgebra.of K (1 : StrandDiagram n) = 1 := map_one (ArrowAlgebra.mk K n)
  rwa [h1] at h

end Counting

/-! ### The grading by the number of arrows -/

section Grading

variable (K : Type*) [Field K] {n : ℕ}

/-- The algebra homomorphism from formal combinations of arrow diagrams to polynomials over
the algebra of arrow diagrams that sends a diagram with `d` arrows to its class times the
`d`-th power of the variable. -/
noncomputable def gradeHom :
    MonoidAlgebra K (StrandDiagram n) →ₐ[K] Polynomial (ArrowAlgebra K n) :=
  MonoidAlgebra.lift K (Polynomial (ArrowAlgebra K n)) (StrandDiagram n)
    { toFun := fun D => Polynomial.monomial D.degree (ArrowAlgebra.of K D)
      map_one' := by
        have h : (1 : StrandDiagram n).degree = 0 := StrandDiagram.degree_empty n
        have h1 : ArrowAlgebra.of K (1 : StrandDiagram n) = 1 := map_one (ArrowAlgebra.mk K n)
        rw [h, h1]
        rfl
      map_mul' := fun D E => by
        have h : (D * E).degree = D.degree + E.degree := StrandDiagram.degree_stack D E
        rw [h, ArrowAlgebra.of_mul, Polynomial.monomial_mul_monomial] }

/-- The value of the graded homomorphism on a multiple of a diagram. -/
theorem gradeHom_single (D : StrandDiagram n) (c : K) :
    gradeHom K (MonoidAlgebra.single D c) =
      Polynomial.monomial D.degree (c • ArrowAlgebra.of K D) := by
  unfold gradeHom
  rw [MonoidAlgebra.lift_single]
  change c • Polynomial.monomial D.degree (ArrowAlgebra.of K D) = _
  rw [Polynomial.smul_monomial]

/-- The value of the graded homomorphism on a signed sum of diagrams with `m` arrows each is
the class of the sum times the `m`-th power of the variable. -/
theorem gradeHom_formalSum (ts : List (ℤ × StrandDiagram n)) (m : ℕ)
    (h : ∀ t ∈ ts, t.2.degree = m) :
    gradeHom K (formalSum K ts) =
      Polynomial.monomial m (ArrowAlgebra.mk K n (formalSum K ts)) := by
  rw [mk_formalSum]
  unfold formalSum
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, map_add,
      ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'), gradeHom_single,
      h t List.mem_cons_self]

/-- The graded homomorphism vanishes on the relations of arrow diagrams: they are
homogeneous. -/
theorem gradeHom_rel (r : MonoidAlgebra K (StrandDiagram n))
    (hr : r ∈ arrowRelations K n) : gradeHom K r = 0 := by
  have h0 := mk_eq_zero K hr
  have hmemL : ∀ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree →
      (Sum.inl a : ℕ ⊕ ℕ) ∈ ArrowWord.ends D.1 := fun D a ha =>
    (ArrowWord.IsValid.mem_ends D.2 _).2 (Finset.mem_range.1 ha)
  have hmemR : ∀ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree →
      (Sum.inr a : ℕ ⊕ ℕ) ∈ ArrowWord.ends D.1 := fun D a ha =>
    (ArrowWord.IsValid.mem_ends D.2 _).2 (Finset.mem_range.1 ha)
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb, hab, rfl | rfl⟩) | ⟨D, a, ha, rfl⟩
  · rw [map_sub, gradeHom_single, gradeHom_single]
    have h : D'.degree = D.degree := by
      unfold StrandDiagram.degree
      rw [hσ]
      exact ArrowWord.degree_rename σ D.1
    rw [h, one_smul, one_smul, of_eq_of_rename K D D' σ hσ, sub_self]
  · have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
    rw [gradeHom_formalSum K _ D.degree, h0, map_zero]
    intro t ht
    simp only [tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact degree_reattach_eq D (hmemL D a ha) (hmemL D b hb) hne _
  · have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
    have hne' : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
    rw [gradeHom_formalSum K _ D.degree, h0, map_zero]
    intro t ht
    simp only [fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact degree_reattach_eq D (hmemR D a ha) (hmemL D b hb) hne _
    · exact degree_reattach_eq D (hmemR D a ha) (hmemL D b hb) hne _
    · exact degree_reattach_eq D (hmemR D a ha) (hmemR D b hb) hne' _
    · exact degree_reattach_eq D (hmemR D a ha) (hmemR D b hb) hne' _
  · have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := Sum.inr_ne_inl
    rw [gradeHom_formalSum K _ D.degree, h0, map_zero]
    intro t ht
    simp only [riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact degree_reattach_eq D (hmemR D a ha) (hmemL D a ha) hne _

/-- The algebra of arrow diagrams is graded by the number of arrows: there is an algebra
homomorphism to polynomials over itself that multiplies every element of the part of degree
`d` by the `d`-th power of the variable. -/
theorem exists_gradeHom :
    ∃ Ψ : ArrowAlgebra K n →ₐ[K] Polynomial (ArrowAlgebra K n), ∀ (d : ℕ),
      ∀ x ∈ ArrowAlgebra.degreePart K n d, Ψ x = Polynomial.monomial d x := by
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ TwoSidedIdeal.ker (gradeHom K) :=
    TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (gradeHom_rel K r hr)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ArrowAlgebra K n →ₐ[K] Polynomial (ArrowAlgebra K n),
      ∀ D : StrandDiagram n,
        Ψ (ArrowAlgebra.of K D) = Polynomial.monomial D.degree (ArrowAlgebra.of K D) := by
    refine ⟨Ideal.Quotient.liftₐ _ (gradeHom K) fun x hx =>
      (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx)), fun D => ?_⟩
    change gradeHom K (MonoidAlgebra.single D 1) = _
    rw [gradeHom_single, one_smul]
  refine ⟨Ψ, fun d x hx => ?_⟩
  unfold ArrowAlgebra.degreePart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [hΨ, hD]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add]
  | smul a x _ hx => rw [map_smul, hx, Polynomial.smul_monomial]

/-- The parts of the algebra of arrow diagrams are independent: a sum of elements of the
parts of different degrees vanishes only if each of them vanishes. -/
theorem degreePart_independent (s : Finset ℕ) (x : ℕ → ArrowAlgebra K n)
    (hx : ∀ d ∈ s, x d ∈ ArrowAlgebra.degreePart K n d) (h : ∑ d ∈ s, x d = 0) :
    ∀ d ∈ s, x d = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_gradeHom K (n := n)
  intro d hd
  have h1 := congrArg Ψ h
  rw [map_sum, map_zero, Finset.sum_congr rfl fun e he => hΨ e (x e) (hx e he)] at h1
  have h2 := congrArg (fun p => Polynomial.coeff p d) h1
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h2
  rw [Finset.sum_ite_eq' s d, if_pos hd] at h2
  exact h2

/-- The parts of all degrees together span the algebra of arrow diagrams. -/
theorem iSup_degreePart : ⨆ d, ArrowAlgebra.degreePart K n d = ⊤ := by
  have hall : ∀ y : MonoidAlgebra K (StrandDiagram n),
      ArrowAlgebra.mk K n y ∈ ⨆ d, ArrowAlgebra.degreePart K n d := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single D c =>
      have h1 : ArrowAlgebra.mk K n (MonoidAlgebra.single D c) = c • ArrowAlgebra.of K D := by
        unfold ArrowAlgebra.of
        rw [← map_smul, MonoidAlgebra.smul_single', mul_one]
      rw [h1]
      exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem D.degree
        (Submodule.subset_span ⟨D, rfl, rfl⟩))
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hall y

/-- The product of the parts of degrees `d` and `e` lies in the part of degree `d + e`. -/
theorem degreePart_mul_le (d e : ℕ) :
    ArrowAlgebra.degreePart K n d * ArrowAlgebra.degreePart K n e ≤
      ArrowAlgebra.degreePart K n (d + e) :=
  Submodule.mul_le.2 fun _ hx _ hy => SetLike.mul_mem_graded hx hy

end Grading

/-! ### Wheels on one strand -/

section OneStrand

variable (K : Type*) [Field K]

/-- The eight diagrams of the wheel with three spokes on one strand: the tree of the iterated
commutator `[x, [x, x]]`, whose heads take the four signed orders of its expansion, with its
heads immediately below the tail of the last arrow, minus the same tree with its heads
immediately above that tail. -/
theorem wheelTerms_three :
    wheelTerms ([0, 0, 0] : List (Fin 1)) =
      [(1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 2]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 2]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 0]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 2]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 2, Sum.inr 1, Sum.inr 0, Sum.inl 2]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 1, Sum.inr 0]])] := by
  decide

/-- On one strand the monomial `x^k` is read as the wheel with `k` spokes, with no further
factor: the term of degree `k` of the wheels of the class of a series in one letter is the
coefficient of `x^k` times the wheel with `k` spokes, expanded at a spoke. -/
theorem wheelSum_mk_one_strand [CharZero K] (x : KV.Ass K (Fin 1)) (k : ℕ) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 1) k
        (ArrowAlgebra.wheelsOfTr (KV.tr.mk x)) =
      KV.Ass.coeff (List.replicate k 0) x •
        (((wheelTerms (List.replicate k (0 : Fin 1))).map fun t =>
          (t.1 : K) • ArrowAlgebra.homogeneous K k t.2).sum : ArrowAlgebra K 1) := by
  rw [wheelSum_mk_component, Fintype.sum_unique]
  have hw : List.ofFn (default : Fin k → Fin 1) = List.replicate k 0 := by
    rw [List.eq_replicate_iff]
    exact ⟨List.length_ofFn, fun b _ => Subsingleton.elim _ _⟩
  rw [hw]
  simp only [List.rotate_replicate, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ht : wheelTerms (List.replicate 0 (0 : Fin 1)) = [] := rfl
    rw [ht, List.map_nil, List.sum_nil, Submodule.coe_zero, smul_zero, smul_zero]
  · have hk' : (k : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [inv_mul_cancel_left₀ hk']

end OneStrand

/-! ### Linear functionals from functions on diagrams -/

section Functional

variable (K : Type*) [Field K] {n : ℕ}

/-- An integer function on the diagrams that does not depend on the numbering of the arrows,
takes the same value on the two diagrams of every TC and of every RI relation and vanishes
on the signed sum of the four diagrams of every 4T relation gives a linear functional on the
algebra of arrow diagrams, with the same values on the classes of the diagrams. -/
theorem exists_indCoeff (ind : StrandDiagram n → ℤ)
    (hren : ∀ (D D' : StrandDiagram n) (σ : ℕ → ℕ), D'.1 = ArrowWord.rename σ D.1 →
      ind D = ind D')
    (htc : ∀ (W : StrandDiagram n) (a b : ℕ), a < W.degree → b < W.degree → a ≠ b →
      ind (W.reattach (Sum.inl a) (Sum.inl b) true) =
        ind (W.reattach (Sum.inl a) (Sum.inl b) false))
    (hri : ∀ (W : StrandDiagram n) (a : ℕ), a < W.degree →
      ind (W.reattach (Sum.inr a) (Sum.inl a) true) =
        ind (W.reattach (Sum.inr a) (Sum.inl a) false))
    (h4t : ∀ (W : StrandDiagram n) (a b : ℕ), a < W.degree → b < W.degree → a ≠ b →
      ind (W.reattach (Sum.inr a) (Sum.inl b) true) -
          ind (W.reattach (Sum.inr a) (Sum.inl b) false) +
          (ind (W.reattach (Sum.inr a) (Sum.inr b) true) -
            ind (W.reattach (Sum.inr a) (Sum.inr b) false)) = 0) :
    ∃ ψ : ArrowAlgebra K n →ₗ[K] K, ∀ D : StrandDiagram n,
      ψ (ArrowAlgebra.of K D) = ((ind D : ℤ) : K) := by
  have h : ArrowAlgebra.Respects K fun D : StrandDiagram n => ((ind D : ℤ) : K) := by
    refine ⟨fun D D' σ hσ => congrArg _ (hren D D' σ hσ), fun W a b ha hb hab => ?_,
      fun W a b ha hb hab => ?_, fun W a ha => ?_⟩
    · simp [ArrowAlgebra.sumTerms, tcTerms, htc W a b ha hb hab]
    · have h := congrArg (Int.cast : ℤ → K) (h4t W a b ha hb hab)
      push_cast at h
      simp only [ArrowAlgebra.sumTerms, fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, smul_eq_mul]
      push_cast
      linear_combination h
    · simp [ArrowAlgebra.sumTerms, riTerms, hri W a ha]
  exact ⟨ArrowAlgebra.lift _ h, ArrowAlgebra.lift_of _ h⟩

/-- A renumbering of the arrows of a diagram with two arrows that gives a diagram keeps the
numbers or exchanges them. -/
theorem rename_two {n : ℕ} {D D' : StrandDiagram n} {σ : ℕ → ℕ}
    (h : D'.1 = ArrowWord.rename σ D.1) (h2 : D.degree = 2) :
    D'.1 = D.1 ∨ D'.1 = ArrowWord.rename (fun k => 1 - k) D.1 := by
  have hd : D'.degree = 2 := by
    unfold StrandDiagram.degree
    rw [h, ArrowWord.degree_rename]
    exact h2
  have hp : (ArrowWord.ends D.1).Perm [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] := by
    have h1 := D.2
    unfold ArrowWord.IsValid at h1
    have h3 : ArrowWord.degree D.1 = 2 := h2
    rw [h3] at h1
    exact h1
  have hp' : (ArrowWord.ends D'.1).Perm [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] := by
    have h1 := D'.2
    unfold ArrowWord.IsValid at h1
    have h3 : ArrowWord.degree D'.1 = 2 := hd
    rw [h3] at h1
    exact h1
  have hE : ArrowWord.ends D'.1 = (ArrowWord.ends D.1).map (Sum.map σ σ) := by
    rw [h, StrandWeight.ends_rename]
  have hm0 : (Sum.inl (σ 0) : ℕ ⊕ ℕ) ∈ ArrowWord.ends D'.1 := by
    rw [hE]
    exact List.mem_map.2 ⟨Sum.inl 0, hp.mem_iff.2 (by simp), rfl⟩
  have hm1 : (Sum.inl (σ 1) : ℕ ⊕ ℕ) ∈ ArrowWord.ends D'.1 := by
    rw [hE]
    exact List.mem_map.2 ⟨Sum.inl 1, hp.mem_iff.2 (by simp), rfl⟩
  have hs0 : σ 0 = 0 ∨ σ 0 = 1 := by
    have := hp'.mem_iff.1 hm0
    simpa using this
  have hs1 : σ 1 = 0 ∨ σ 1 = 1 := by
    have := hp'.mem_iff.1 hm1
    simpa using this
  have hne : σ 0 ≠ σ 1 := by
    intro heq
    have hnd : (ArrowWord.ends D'.1).Nodup := hp'.nodup_iff.2 (by decide)
    rw [hE] at hnd
    have hinj := List.inj_on_of_nodup_map hnd (hp.mem_iff.2 (by simp : (Sum.inl 0 : ℕ ⊕ ℕ) ∈ _))
      (hp.mem_iff.2 (by simp : (Sum.inl 1 : ℕ ⊕ ℕ) ∈ _)) (by simp [heq])
    simp at hinj
  have hlt : ∀ (i : Fin n), ∀ e ∈ D.1 i, Sum.elim id id e = 0 ∨ Sum.elim id id e = 1 := by
    intro i e he
    have he' : e ∈ ArrowWord.ends D.1 :=
      List.mem_flatMap.2 ⟨i, List.mem_finRange i, he⟩
    have := hp.mem_iff.1 he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have hD' : ∀ i, D'.1 i = (D.1 i).map (Sum.map σ σ) := fun i => by
    rw [h]
    rfl
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left
    funext i
    rw [hD']
    conv_rhs => rw [← List.map_id (D.1 i)]
    refine List.map_congr_left fun e he => ?_
    rcases e with a | a <;> rcases hlt i _ he with ha | ha <;> simp at ha <;> subst ha <;>
      simp [h0, h1]
  · right
    funext i
    rw [hD']
    refine List.map_congr_left fun e he => ?_
    rcases e with a | a <;> rcases hlt i _ he with ha | ha <;> simp at ha <;> subst ha <;>
      simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

end Functional

/-! ### The two-wheel is not zero -/

section TwoWheel

variable (K : Type*) [Field K]

/-- The wheel with two spokes does not vanish: the wheels of the class of a series in one
letter in which `x²` has a non-zero coefficient have a non-zero term of degree two. -/
theorem wheelSum_component_two_ne_zero [CharZero K] (x : KV.Ass K (Fin 1))
    (hx : KV.Ass.coeff [0, 0] x ≠ 0) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 1) 2
      (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk x))) ≠ 0 := by
  intro h
  rw [ArrowAlgebra.wheelSum_mk, StrandWords.component_wheelSum] at h
  have h1 := ArrowAlgebra.sum_rotate_eq_zero_of_wheelMap_eq_zero le_rfl (KV.Ass.component_mem 2 x) h
    fun _ => 0
  have h00 : ∀ r, (List.ofFn fun _ : Fin 2 => (0 : Fin 1)).rotate r = [0, 0] := fun r =>
    List.rotate_replicate (0 : Fin 1) 2 r
  rw [KV.Ass.coeff_eq_repr_component] at hx
  simp only [h00, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  exact hx ((mul_eq_zero.1 h1).resolve_left (by norm_num))

end TwoWheel

/-! ### A head and a tail do not commute -/

section Chain

variable (K : Type*) [Field K]

/-- A number below two is zero or one. -/
theorem mem_zero_one {a : ℕ} (h : a < 2) : a ∈ [0, 1] := by
  have h' : a = 0 ∨ a = 1 := by omega
  rcases h' with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The letters of a family of words on three strands. -/
theorem ends_three (w : Fin 3 → List (ℕ ⊕ ℕ)) : ArrowWord.ends w = w 0 ++ (w 1 ++ w 2) := by
  have hfr : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  unfold ArrowWord.ends
  rw [hfr, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- The value on a family of three words of the function that separates the two products of
the arrow from the first to the second strand and the arrow from the second to the third
strand: `1` on the first arrow below the second; `-1` on the two arrows to the third strand
with the head of the arrow from the first strand below the other head, and on the arrow
from the second to the first strand below the arrow from the first to the third strand; `0`
on all other families. -/
def chainVal (w : Fin 3 → List (ℕ ⊕ ℕ)) : ℤ :=
  if (w 0 = [Sum.inl 0] ∧ w 1 = [Sum.inr 0, Sum.inl 1] ∧ w 2 = [Sum.inr 1]) ∨
      (w 0 = [Sum.inl 1] ∧ w 1 = [Sum.inr 1, Sum.inl 0] ∧ w 2 = [Sum.inr 0]) then 1
  else if (w 0 = [Sum.inl 0] ∧ w 1 = [Sum.inl 1] ∧ w 2 = [Sum.inr 0, Sum.inr 1]) ∨
      (w 0 = [Sum.inl 1] ∧ w 1 = [Sum.inl 0] ∧ w 2 = [Sum.inr 1, Sum.inr 0]) ∨
      (w 0 = [Sum.inr 0, Sum.inl 1] ∧ w 1 = [Sum.inl 0] ∧ w 2 = [Sum.inr 1]) ∨
      (w 0 = [Sum.inr 1, Sum.inl 0] ∧ w 1 = [Sum.inl 1] ∧ w 2 = [Sum.inr 0]) then -1
  else 0

/-- The value of the separating function on a diagram on three strands. -/
def chainInd (D : StrandDiagram 3) : ℤ :=
  chainVal D.1

/-- The diagrams with two arrows on three strands. -/
def twoArrowsThree : List (StrandDiagram 3) :=
  ([Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] : List (ℕ ⊕ ℕ)).permutations'.flatMap fun l =>
    (List.range 5).flatMap fun i => (List.range (5 - i)).map fun j =>
      ofWord ![l.take i, (l.drop i).take j, (l.drop i).drop j]

/-- Every diagram with two arrows on three strands is in the list. -/
theorem mem_twoArrowsThree (D : StrandDiagram 3) (h : D.degree = 2) : D ∈ twoArrowsThree := by
  have hp : (D.1 0 ++ (D.1 1 ++ D.1 2)).Perm [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1] := by
    have h1 := D.2
    unfold ArrowWord.IsValid at h1
    have h2 : ArrowWord.degree D.1 = 2 := h
    rw [h2, ends_three] at h1
    exact h1
  have hlen := hp.length_eq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  refine List.mem_flatMap.2 ⟨D.1 0 ++ (D.1 1 ++ D.1 2), List.mem_permutations'.2 hp, ?_⟩
  refine List.mem_flatMap.2 ⟨(D.1 0).length, List.mem_range.2 (by omega), ?_⟩
  refine List.mem_map.2 ⟨(D.1 1).length, List.mem_range.2 (by omega), ?_⟩
  apply Subtype.ext
  have hw : ![(D.1 0 ++ (D.1 1 ++ D.1 2)).take (D.1 0).length,
      ((D.1 0 ++ (D.1 1 ++ D.1 2)).drop (D.1 0).length).take (D.1 1).length,
      ((D.1 0 ++ (D.1 1 ++ D.1 2)).drop (D.1 0).length).drop (D.1 1).length] = D.1 := by
    funext i
    fin_cases i <;> simp
  rw [hw, ofWord_val D.2]

/-- The separating function vanishes on the diagrams whose number of arrows is not two. -/
theorem chainInd_eq_zero {D : StrandDiagram 3} (h : D.degree ≠ 2) : chainInd D = 0 := by
  have hdeg : ∀ a b c : List (ℕ ⊕ ℕ), D.1 0 = a → D.1 1 = b → D.1 2 = c →
      a.length + (b.length + c.length) = 4 → D.degree = 2 := by
    intro a b c ha hb hc hl
    unfold StrandDiagram.degree ArrowWord.degree
    rw [ends_three, ha, hb, hc, List.length_append, List.length_append, hl]
  unfold chainInd chainVal
  rw [if_neg, if_neg]
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact h (hdeg _ _ _ a b c rfl)
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact h (hdeg _ _ _ a b c rfl)

set_option maxRecDepth 100000 in
/-- The separating function does not depend on the numbering of the arrows. -/
theorem chainInd_rename (D D' : StrandDiagram 3) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : chainInd D = chainInd D' := by
  have hd : D'.degree = D.degree := by
    unfold StrandDiagram.degree
    rw [h, ArrowWord.degree_rename]
  by_cases h2 : D.degree = 2
  · have hdec : ∀ E ∈ twoArrowsThree,
        chainVal E.1 = chainVal (ArrowWord.rename (fun k => 1 - k) E.1) := by
      decide
    unfold chainInd
    rcases rename_two h h2 with h' | h'
    · rw [h']
    · rw [h']
      exact hdec D (mem_twoArrowsThree D h2)
  · rw [chainInd_eq_zero h2, chainInd_eq_zero (hd ▸ h2)]

/-- Moving an end of a diagram on three strands whose number of arrows is not two next to
another end gives a diagram on which the separating function vanishes. -/
theorem chainInd_reattach_eq_zero {W : StrandDiagram 3} (h : W.degree ≠ 2) {m m' : ℕ ⊕ ℕ}
    (hm : m ∈ ArrowWord.ends W.1) (hm' : m' ∈ ArrowWord.ends W.1) (hne : m ≠ m')
    (below : Bool) : chainInd (W.reattach m m' below) = 0 :=
  chainInd_eq_zero (by rw [degree_reattach_eq W hm hm' hne below]; exact h)

set_option maxRecDepth 100000 in
/-- The separating function takes the same value on the two diagrams of a TC relation. -/
theorem chainInd_tc (W : StrandDiagram 3) (a b : ℕ) (ha : a < W.degree) (hb : b < W.degree)
    (hab : a ≠ b) :
    chainInd (W.reattach (Sum.inl a) (Sum.inl b) true) =
      chainInd (W.reattach (Sum.inl a) (Sum.inl b) false) := by
  by_cases h2 : W.degree = 2
  · have hdec : ∀ E ∈ twoArrowsThree, ∀ a ∈ [0, 1], ∀ b ∈ [0, 1], a ≠ b →
        chainInd (E.reattach (Sum.inl a) (Sum.inl b) true) =
          chainInd (E.reattach (Sum.inl a) (Sum.inl b) false) := by
      decide
    exact hdec W (mem_twoArrowsThree W h2) a (mem_zero_one (h2 ▸ ha)) b (mem_zero_one (h2 ▸ hb))
      hab
  · have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl a)).2 ha
    have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl b)).2 hb
    have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
    rw [chainInd_reattach_eq_zero h2 hma hmb hne, chainInd_reattach_eq_zero h2 hma hmb hne]

set_option maxRecDepth 100000 in
/-- The separating function takes the same value on the two diagrams of an RI relation. -/
theorem chainInd_ri (W : StrandDiagram 3) (a : ℕ) (ha : a < W.degree) :
    chainInd (W.reattach (Sum.inr a) (Sum.inl a) true) =
      chainInd (W.reattach (Sum.inr a) (Sum.inl a) false) := by
  by_cases h2 : W.degree = 2
  · have hdec : ∀ E ∈ twoArrowsThree, ∀ a ∈ [0, 1],
        chainInd (E.reattach (Sum.inr a) (Sum.inl a) true) =
          chainInd (E.reattach (Sum.inr a) (Sum.inl a) false) := by
      decide
    exact hdec W (mem_twoArrowsThree W h2) a (mem_zero_one (h2 ▸ ha))
  · have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr a)).2 ha
    have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl a)).2 ha
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := Sum.inr_ne_inl
    rw [chainInd_reattach_eq_zero h2 hma hmb hne, chainInd_reattach_eq_zero h2 hma hmb hne]

set_option maxRecDepth 100000 in
/-- The separating function vanishes on the signed sum of the four diagrams of a 4T
relation. -/
theorem chainInd_fourT (W : StrandDiagram 3) (a b : ℕ) (ha : a < W.degree)
    (hb : b < W.degree) (hab : a ≠ b) :
    chainInd (W.reattach (Sum.inr a) (Sum.inl b) true) -
        chainInd (W.reattach (Sum.inr a) (Sum.inl b) false) +
        (chainInd (W.reattach (Sum.inr a) (Sum.inr b) true) -
          chainInd (W.reattach (Sum.inr a) (Sum.inr b) false)) = 0 := by
  by_cases h2 : W.degree = 2
  · have hdec : ∀ E ∈ twoArrowsThree, ∀ a ∈ [0, 1], ∀ b ∈ [0, 1], a ≠ b →
        chainInd (E.reattach (Sum.inr a) (Sum.inl b) true) -
          chainInd (E.reattach (Sum.inr a) (Sum.inl b) false) +
          (chainInd (E.reattach (Sum.inr a) (Sum.inr b) true) -
            chainInd (E.reattach (Sum.inr a) (Sum.inr b) false)) = 0 := by
      decide
    exact hdec W (mem_twoArrowsThree W h2) a (mem_zero_one (h2 ▸ ha)) b (mem_zero_one (h2 ▸ hb))
      hab
  · have hma := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr a)).2 ha
    have hmb := (ArrowWord.IsValid.mem_ends W.2 (Sum.inl b)).2 hb
    have hmb' := (ArrowWord.IsValid.mem_ends W.2 (Sum.inr b)).2 hb
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
    have hne' : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
    rw [chainInd_reattach_eq_zero h2 hma hmb hne, chainInd_reattach_eq_zero h2 hma hmb hne,
      chainInd_reattach_eq_zero h2 hma hmb' hne', chainInd_reattach_eq_zero h2 hma hmb' hne']
    rfl

/-- The algebra of arrow diagrams on three strands is not commutative: the arrow from the
first to the second strand and the arrow from the second to the third strand do not commute.
The head of the first arrow and the tail of the second stand on the same strand, and the two
products differ by the exchange of these two ends: a head and a tail of different arrows may
not be exchanged, only two tails (TC). -/
theorem of_arrow_mul_ne :
    ArrowAlgebra.of K (arrow (0 : Fin 3) 1) * ArrowAlgebra.of K (arrow 1 2) ≠
      ArrowAlgebra.of K (arrow 1 2) * ArrowAlgebra.of K (arrow 0 1) := by
  obtain ⟨ψ, hψ⟩ := exists_indCoeff K chainInd chainInd_rename chainInd_tc chainInd_ri
    chainInd_fourT
  intro h
  have h1 := congrArg ψ h
  rw [← ArrowAlgebra.of_mul, ← ArrowAlgebra.of_mul, hψ, hψ] at h1
  have e1 : chainInd (arrow (0 : Fin 3) 1 * arrow 1 2) = 1 := by decide
  have e2 : chainInd (arrow (1 : Fin 3) 2 * arrow 0 1) = 0 := by decide
  rw [e1, e2] at h1
  simp at h1

/-- The relation 4T is about the head of an arrow only: moving the tail of an arrow to the
third strand across the two ends of the arrow from the first to the second strand, the sum
of the two commutators is not zero. (With the head of an arrow from the third strand in
place of the tail this sum is a 4T relation.) -/
theorem tail_fourT_ne_zero :
    ArrowAlgebra.of K (arrow (0 : Fin 3) 2) * ArrowAlgebra.of K (arrow 0 1) -
          ArrowAlgebra.of K (arrow 0 1) * ArrowAlgebra.of K (arrow 0 2) +
        (ArrowAlgebra.of K (arrow (1 : Fin 3) 2) * ArrowAlgebra.of K (arrow 0 1) -
          ArrowAlgebra.of K (arrow 0 1) * ArrowAlgebra.of K (arrow 1 2)) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_indCoeff K chainInd chainInd_rename chainInd_tc chainInd_ri
    chainInd_fourT
  intro h
  have h1 := congrArg ψ h
  rw [← ArrowAlgebra.of_mul, ← ArrowAlgebra.of_mul, ← ArrowAlgebra.of_mul,
    ← ArrowAlgebra.of_mul, map_add, map_sub, map_sub, hψ, hψ, hψ, hψ, map_zero] at h1
  have e1 : chainInd (arrow (0 : Fin 3) 2 * arrow 0 1) = 0 := by decide
  have e2 : chainInd (arrow (0 : Fin 3) 1 * arrow 0 2) = 0 := by decide
  have e3 : chainInd (arrow (1 : Fin 3) 2 * arrow 0 1) = 0 := by decide
  have e4 : chainInd (arrow (0 : Fin 3) 1 * arrow 1 2) = 1 := by decide
  rw [e1, e2, e3, e4] at h1
  simp at h1

end Chain

/-! ### The Yang–Baxter equation -/

section YangBaxter

/-- The product of two homogeneous elements of degree one of a graded completion is the
homogeneous element of degree two given by the product of their terms. -/
theorem ofHomogeneous_one_mul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜] (a b : 𝒜 1) :
    ((GradedCompletion.ofHomogeneous 𝒜 1 a * GradedCompletion.ofHomogeneous 𝒜 1 b :
        GradedCompletion 𝒜) : PowerSeries A) = PowerSeries.monomial 2 ((a : A) * (b : A)) := by
  show PowerSeries.monomial 1 (a : A) * PowerSeries.monomial 1 (b : A) = _
  rw [PowerSeries.monomial_mul_monomial]

variable (K : Type*) [Field K] [CharZero K]

/-- The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for the exponentials `R_{ij}` of the
arrows from strand `i` to strand `j` in the completed algebra of arrow diagrams on three
strands; by TC and 4T both sides are the exponential of the sum of the three arrows. -/
theorem yang_baxter (a : Fin 3 → Fin 3 → GradedCompletion (ArrowAlgebra.degreePart K 3))
    (ha : ∀ i j, a i j = GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 3) 1
      (ArrowAlgebra.homogeneous K 1 (arrow i j))) :
    GradedCompletion.exp (a 0 1) * GradedCompletion.exp (a 0 2) * GradedCompletion.exp (a 1 2) =
        GradedCompletion.exp (a 1 2) * GradedCompletion.exp (a 0 2) *
          GradedCompletion.exp (a 0 1) ∧
      GradedCompletion.exp (a 0 1) * GradedCompletion.exp (a 0 2) *
          GradedCompletion.exp (a 1 2) = GradedCompletion.exp (a 0 1 + a 0 2 + a 1 2) := by
  have h0 : ∀ i j, GradedCompletion.component (ArrowAlgebra.degreePart K 3) 0 (a i j) = 0 := by
    intro i j
    rw [ha, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]
  have e01 := homogeneous_eq K (arrow (0 : Fin 3) 1) (d := 1) (by decide)
  have e02 := homogeneous_eq K (arrow (0 : Fin 3) 2) (d := 1) (by decide)
  have e12 := homogeneous_eq K (arrow (1 : Fin 3) 2) (d := 1) (by decide)
  have c1 : Commute (a 0 1) (a 0 2) := by
    refine Subtype.ext ?_
    rw [ha 0 1, ha 0 2, ofHomogeneous_one_mul, ofHomogeneous_one_mul, e01, e02, (tc_commute K).2]
  have c2 : Commute (a 0 1 + a 0 2) (a 1 2) := by
    refine Subtype.ext ?_
    have h4 := (fourT_example K).2
    rw [add_mul, mul_add]
    show ((a 0 1 * a 1 2 : GradedCompletion (ArrowAlgebra.degreePart K 3)) :
          PowerSeries (ArrowAlgebra K 3)) + ((a 0 2 * a 1 2 :
            GradedCompletion (ArrowAlgebra.degreePart K 3)) : PowerSeries (ArrowAlgebra K 3)) =
        ((a 1 2 * a 0 1 : GradedCompletion (ArrowAlgebra.degreePart K 3)) :
          PowerSeries (ArrowAlgebra K 3)) + ((a 1 2 * a 0 2 :
            GradedCompletion (ArrowAlgebra.degreePart K 3)) : PowerSeries (ArrowAlgebra K 3))
    rw [ha 0 1, ha 0 2, ha 1 2, ofHomogeneous_one_mul, ofHomogeneous_one_mul,
      ofHomogeneous_one_mul, ofHomogeneous_one_mul, e01, e02, e12, ← map_add, ← map_add]
    congr 1
    rw [← sub_eq_zero, ← h4]
    abel
  have c3 : Commute (a 1 2) (a 0 2 + a 0 1) := by
    rw [add_comm]
    exact c2.symm
  have h012 : GradedCompletion.component (ArrowAlgebra.degreePart K 3) 0 (a 0 1 + a 0 2) = 0 := by
    rw [map_add, h0, h0, add_zero]
  have h021 : GradedCompletion.component (ArrowAlgebra.degreePart K 3) 0 (a 0 2 + a 0 1) = 0 := by
    rw [map_add, h0, h0, add_zero]
  have hl : GradedCompletion.exp (a 0 1) * GradedCompletion.exp (a 0 2) *
      GradedCompletion.exp (a 1 2) = GradedCompletion.exp (a 0 1 + a 0 2 + a 1 2) := by
    rw [← GradedCompletion.exp_add (h0 0 1) (h0 0 2) c1,
      ← GradedCompletion.exp_add h012 (h0 1 2) c2]
  refine ⟨?_, hl⟩
  rw [hl, mul_assoc, ← GradedCompletion.exp_add (h0 0 2) (h0 0 1) c1.symm,
    ← GradedCompletion.exp_add (h0 1 2) h021 c3]
  congr 1
  abel

end YangBaxter

/-! ### Arrow diagrams on one strand and arrow diagrams on a long line -/

/-- The algebra `𝒜ˢʷ(↑₁)` of arrow diagrams on one strand, defined by the relations TC, 4T and
RI, and the space `𝒜ˢʷ(↑)` of arrow diagrams on a long line of `WKnot.ArrowSpace`, defined by
TC, 6T and RI, are the same: there is a linear bijection from the first to the second that
sends the class of a diagram to the class of the arrow diagram of the word read along the
strand, whose inverse sends the class of an arrow diagram to the class of the diagram on the
strand with the same word, and that carries products to juxtaposition products and the part
of degree `d` onto the part of degree `d`. -/
theorem exists_linearEquiv_arrowSpace :
    ∃ φ : ArrowAlgebra ℚ 1 ≃ₗ[ℚ] WKnot.ArrowSpace,
      (∀ D : StrandDiagram 1, φ (ArrowAlgebra.of ℚ D) =
        WKnot.ArrowSpace.of (WKnot.ArrowDiagram.ofWord (D.1 0))) ∧
      (∀ D : WKnot.ArrowDiagram, φ.symm (WKnot.ArrowSpace.of D) =
        ArrowAlgebra.of ℚ (StrandDiagram.ofWord fun _ => D.word)) ∧
      (∀ x y, φ (x * y) = WKnot.ArrowSpace.mul (φ x) (φ y)) ∧
      ∀ d x, x ∈ ArrowAlgebra.degreePart ℚ 1 d ↔ φ x ∈ WKnot.ArrowSpace.degreePart d :=
  ArrowAlgebra.exists_linearEquiv_arrowSpace

/-- On one strand the algebra of arrow diagrams is commutative: wheels, arrows and their
products may be stacked in any order. On three strands it is not (`of_arrow_mul_ne`). -/
theorem mul_comm_one_strand (x y : ArrowAlgebra ℚ 1) : x * y = y * x :=
  ArrowAlgebra.mul_comm_one x y

/-- Under this map the short arrow on one strand goes to the arrow diagram on the long line
with one arrow, whose tail comes before its head. -/
theorem toKnot_arrow :
    ArrowAlgebra.toKnot (ArrowAlgebra.of ℚ (arrow (0 : Fin 1) 0)) =
      WKnot.ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have h : (arrow (0 : Fin 1) 0).1 0 = [Sum.inl 0, Sum.inr 0] := by decide
  rw [ArrowAlgebra.toKnot_of, h]
  exact congrArg WKnot.ArrowSpace.of
    (WKnot.ArrowDiagram.ofWord_word ⟨[Sum.inl 0, Sum.inr 0], by decide⟩)

/-! ### The weight system of the Euclidean motions: the direction of a wheel -/

section Weight

variable (K : Type*) [Field K] {n : ℕ}

/-- The weight system of the Euclidean motions of three-space descends to the algebra of
arrow diagrams on strands: for every choice of a matrix entry on each strand there is a
linear functional whose value on the class of a diagram is the weight of the diagram. -/
theorem exists_weightCoeff (r c : Fin n → Fin 4) :
    ∃ ψ : ArrowAlgebra K n →ₗ[K] K, ∀ D : StrandDiagram n,
      ψ (ArrowAlgebra.of K D) = ((StrandWeight.weight r c D : ℤ) : K) :=
  exists_indCoeff K (StrandWeight.weight r c) (StrandWeight.weight_rename r c)
    (StrandWeight.weight_tc r c) (StrandWeight.weight_ri r c) (StrandWeight.weight_fourT r c)

/-- The value on a signed sum of classes of diagrams of a linear functional with integer
values on the classes. -/
theorem map_sum_of (ψ : ArrowAlgebra K n →ₗ[K] K) (wt : StrandDiagram n → ℤ)
    (hψ : ∀ D, ψ (ArrowAlgebra.of K D) = ((wt D : ℤ) : K)) (L : List (ℤ × StrandDiagram n)) :
    ψ ((L.map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum) =
      (((L.map fun t => t.1 * wt t.2).sum : ℤ) : K) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, map_add, map_smul, ih, hψ, List.map_cons, List.sum_cons]
    push_cast
    rfl

/-- The weights of the expansions of the wheels of three distinct letters at their three
spokes, for the entries that read the three coordinates off the vacuum on the three strands:
`-1` for each expansion of the wheel of `x₁ x₂ x₃`, `1` for each expansion of the wheel of
the reversed word. -/
theorem weight_wheelTerms_three :
    (∀ w ∈ [([0, 1, 2] : List (Fin 3)), [1, 2, 0], [2, 0, 1]],
        ((wheelTerms w).map fun t =>
          t.1 * StrandWeight.weight ![1, 2, 3] ![0, 0, 0] t.2).sum = -1) ∧
      ∀ w ∈ [([0, 2, 1] : List (Fin 3)), [2, 1, 0], [1, 0, 2]],
        ((wheelTerms w).map fun t =>
          t.1 * StrandWeight.weight ![1, 2, 3] ![0, 0, 0] t.2).sum = 1 := by
  have key : ∀ w : List (Fin 3), (∀ t ∈ wheelTerms w, t.2.degree = 3) →
      ((wheelTerms w).map fun t =>
        t.1 * StrandWeight.weight ![1, 2, 3] ![0, 0, 0] t.2).sum =
      ((wheelTerms w).map fun t => t.1 * ∑ x, ∑ y, ∑ z, StrandWeight.famWeight ![1, 2, 3]
        ![0, 0, 0] (StrandWeight.letterMat 3 ![x, y, z]) t.2.1).sum := by
    intro w hw
    rw [List.map_congr_left fun t ht => by
      rw [StrandWeight.weight_three _ _ t.2 (hw t ht)]]
  have hdeg1 : ∀ w ∈ [([0, 1, 2] : List (Fin 3)), [1, 2, 0], [2, 0, 1]],
      ∀ t ∈ wheelTerms w, t.2.degree = 3 := by decide +kernel
  have hdeg2 : ∀ w ∈ [([0, 2, 1] : List (Fin 3)), [2, 1, 0], [1, 0, 2]],
      ∀ t ∈ wheelTerms w, t.2.degree = 3 := by decide +kernel
  have hval1 : ∀ w ∈ [([0, 1, 2] : List (Fin 3)), [1, 2, 0], [2, 0, 1]],
      ((wheelTerms w).map fun t => t.1 * ∑ x, ∑ y, ∑ z, StrandWeight.famWeight ![1, 2, 3]
        ![0, 0, 0] (StrandWeight.letterMat 3 ![x, y, z]) t.2.1).sum = -1 := by
    decide +kernel
  have hval2 : ∀ w ∈ [([0, 2, 1] : List (Fin 3)), [2, 1, 0], [1, 0, 2]],
      ((wheelTerms w).map fun t => t.1 * ∑ x, ∑ y, ∑ z, StrandWeight.famWeight ![1, 2, 3]
        ![0, 0, 0] (StrandWeight.letterMat 3 ![x, y, z]) t.2.1).sum = 1 := by
    decide +kernel
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [key w (hdeg1 w hw)]
    exact hval1 w hw
  · rw [key w (hdeg2 w hw)]
    exact hval2 w hw

/-- **The direction of a wheel.** On three strands there is a linear functional on the
algebra of arrow diagrams, the weight system of the Euclidean motions that reads the three
coordinates off the vacuum, with the value `-1` on the wheel of the cyclic word `x₁ x₂ x₃`
(on its expansion at the spoke of `x₁`, and on the term of degree three of the wheels of the
word) and the value `1` on the wheel of the reversed word `x₁ x₃ x₂`: the word of a wheel is
read in one direction along its cycle, and the two directions give different elements. -/
theorem wheelSum_three_orientation [CharZero K] :
    ∃ ψ : ArrowAlgebra K 3 →ₗ[K] K,
      (∀ D : StrandDiagram 3, ψ (ArrowAlgebra.of K D) =
        ((StrandWeight.weight ![1, 2, 3] ![0, 0, 0] D : ℤ) : K)) ∧
      ψ (((wheelTerms ([1, 2, 0] : List (Fin 3))).map fun t =>
        (t.1 : K) • ArrowAlgebra.of K t.2).sum) = -1 ∧
      ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
        (ArrowAlgebra.wheelSum
          (Submodule.Quotient.mk (KV.tr.mk ((([0, 1, 2] : List (Fin 3)).map KV.Ass.gen).prod :
            KV.Ass K (Fin 3)))))) = -1 ∧
      ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
        (ArrowAlgebra.wheelSum
          (Submodule.Quotient.mk (KV.tr.mk ((([0, 2, 1] : List (Fin 3)).map KV.Ass.gen).prod :
            KV.Ass K (Fin 3)))))) = 1 := by
  simp only [ArrowAlgebra.wheelSum_mk]
  obtain ⟨ψ, hψ⟩ := exists_weightCoeff K (n := 3) ![1, 2, 3] ![0, 0, 0]
  have hv := weight_wheelTerms_three
  have h120 : ψ (((wheelTerms ([1, 2, 0] : List (Fin 3))).map fun t =>
      (t.1 : K) • ArrowAlgebra.of K t.2).sum) = -1 := by
    rw [map_sum_of K ψ _ hψ, hv.1 [1, 2, 0] (by simp)]
    norm_num
  refine ⟨ψ, hψ, h120, ?_, ?_⟩
  · rw [wheelSum_mk_three, h120]
  · rw [wheelSum_mk_component]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add, add_smul,
      Finset.sum_add_distrib, mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
    have s0 := sum_coeff_rotate K ([0, 2, 1] : List (Fin 3)) 0 ![0, 2, 1] (by decide)
      (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
        (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
    have s1 := sum_coeff_rotate K ([0, 2, 1] : List (Fin 3)) 1 ![1, 0, 2] (by decide)
      (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
        (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
    have s2 := sum_coeff_rotate K ([0, 2, 1] : List (Fin 3)) 2 ![2, 1, 0] (by decide)
      (by decide) (fun w => (((wheelTerms (List.ofFn w)).map fun t =>
        (t.1 : K) • ArrowAlgebra.homogeneous K 3 t.2).sum : ArrowAlgebra K 3))
    rw [s0, s1, s2]
    have l0 : List.ofFn (![0, 2, 1] : Fin 3 → Fin 3) = [0, 2, 1] := by decide
    have l1 : List.ofFn (![1, 0, 2] : Fin 3 → Fin 3) = [1, 0, 2] := by decide
    have l2 : List.ofFn (![2, 1, 0] : Fin 3 → Fin 3) = [2, 1, 0] := by decide
    rw [l0, l1, l2, coe_sum_homogeneous K _ (by decide), coe_sum_homogeneous K _ (by decide),
      coe_sum_homogeneous K _ (by decide), map_add, map_add, map_smul, map_smul, map_smul,
      map_sum_of K ψ _ hψ, map_sum_of K ψ _ hψ, map_sum_of K ψ _ hψ,
      hv.2 [0, 2, 1] (by simp), hv.2 [1, 0, 2] (by simp), hv.2 [2, 1, 0] (by simp)]
    have h0 : ((3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by decide)
    simp only [Int.cast_one, smul_eq_mul, mul_one]
    field_simp
    norm_num

/-- On three strands the wheels of the two cyclic orders of three distinct letters are
different elements of the algebra of arrow diagrams, and neither of them is zero. -/
theorem wheelSum_three_ne [CharZero K] :
    GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
          (ArrowAlgebra.wheelSum
            (Submodule.Quotient.mk (KV.tr.mk ((([0, 1, 2] : List (Fin 3)).map KV.Ass.gen).prod :
              KV.Ass K (Fin 3))))) ≠
        GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
          (ArrowAlgebra.wheelSum
            (Submodule.Quotient.mk (KV.tr.mk ((([0, 2, 1] : List (Fin 3)).map KV.Ass.gen).prod :
              KV.Ass K (Fin 3))))) ∧
      GradedCompletion.component (ArrowAlgebra.degreePart K 3) 3
          (ArrowAlgebra.wheelSum
            (Submodule.Quotient.mk (KV.tr.mk ((([0, 1, 2] : List (Fin 3)).map KV.Ass.gen).prod :
              KV.Ass K (Fin 3))))) ≠ 0 := by
  obtain ⟨ψ, -, -, h1, h2⟩ := wheelSum_three_orientation K
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, h2] at h1
    norm_num at h1
  · rw [h, map_zero] at h1
    norm_num at h1

end Weight

/-! ### The domain of the map `u`: tangential derivations and short arrows -/

section Domain

variable (K : Type*) [Field K] {n : ℕ}

/-- The map `u` is linear in the tangential derivation and the scalars. -/
theorem upper_add_smul (c : K) (D D' : KV.tder K n) (α α' : Fin n → K) :
    ArrowAlgebra.upper (c • D + D') (c • α + α') =
      c • ArrowAlgebra.upper D α + ArrowAlgebra.upper D' α' := by
  refine GradedCompletion.ext fun d => ?_
  unfold ArrowAlgebra.upper
  rw [map_add, map_smul, GradedCompletion.component_mk, GradedCompletion.component_mk,
    GradedCompletion.component_mk, ← Submodule.coe_smul, ← Submodule.coe_add]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, map_add,
    map_smul, smul_eq_mul]
  module

/-- The tree of a one-letter word with its head on the strand of its letter is the short
arrow on this strand, with its head above its tail. -/
theorem tree_self (k : Fin n) : tree k [k] = arrow k k := by
  unfold tree arrow
  congr 1
  funext m
  by_cases h : m = k
  · subst h
    simp
  · have h' : ¬ k = m := fun hk => h hk.symm
    simp [h, h']

/-- The words of the letter `x_j` in place `j` give the short arrow on strand `j`, in degree
one. -/
theorem sum_coeff_gen (j : Fin n) (d : ℕ) :
    ((∑ w : Fin d → Fin n, KV.Ass.coeff (List.ofFn w) (KV.Ass.gen j : KV.Ass K (Fin n)) •
        ArrowAlgebra.homogeneous K d (tree j (List.ofFn w)) : ArrowAlgebra.degreePart K n d) :
        ArrowAlgebra K n) =
      GradedCompletion.component (ArrowAlgebra.degreePart K n) d
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) 1
          (ArrowAlgebra.homogeneous K 1 (arrow j j))) := by
  rw [GradedCompletion.component_ofHomogeneous]
  by_cases hd : d = 1
  · subst hd
    rw [if_pos rfl, Finset.sum_eq_single fun _ => j]
    · rw [KV.Ass.coeff_gen, if_pos (by simp), one_smul]
      have h : List.ofFn (fun _ : Fin 1 => j) = [j] := by simp
      rw [h, tree_self]
    · intro w _ hw
      rw [KV.Ass.coeff_gen, if_neg, zero_smul]
      intro h
      apply hw
      funext i
      have h2 : List.ofFn w = [w 0] := by simp
      rw [h2] at h
      have h3 : w 0 = j := by simpa using h
      rw [← h3]
      congr 1
      exact Subsingleton.elim _ _
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hd]
    have h0 : ∀ w : Fin d → Fin n,
        KV.Ass.coeff (List.ofFn w) (KV.Ass.gen j : KV.Ass K (Fin n)) = 0 := by
      intro w
      rw [KV.Ass.coeff_gen, if_neg]
      intro h
      have h2 := congrArg List.length h
      rw [List.length_ofFn, List.length_singleton] at h2
      exact hd h2
    simp only [h0, zero_smul, Finset.sum_const_zero, Submodule.coe_zero]

/-- **The values of `u` on `tder_n ⊕ a_n`.** The value at a tangential derivation `D` and
scalars `α` is the sum of the trees of `D` and of the short arrows on the strands with the
coefficients `α`. -/
theorem upper_eq_add_short (D : KV.tder K n) (α : Fin n → K) :
    ArrowAlgebra.upper D α = ArrowAlgebra.upper D 0 +
      ∑ k, α k • GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) 1
        (ArrowAlgebra.homogeneous K 1 (arrow k k)) := by
  refine GradedCompletion.ext fun d => ?_
  have key : ∀ j : Fin n,
      (∑ w : Fin d → Fin n, KV.Ass.coeff (List.ofFn w)
          ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j) •
        ArrowAlgebra.homogeneous K d (tree j (List.ofFn w))) =
      (∑ w : Fin d → Fin n, KV.Ass.coeff (List.ofFn w) ((D : Fin n → KV.Ass K (Fin n)) j) •
        ArrowAlgebra.homogeneous K d (tree j (List.ofFn w))) +
      α j • ∑ w : Fin d → Fin n, KV.Ass.coeff (List.ofFn w)
          (KV.Ass.gen j : KV.Ass K (Fin n)) •
        ArrowAlgebra.homogeneous K d (tree j (List.ofFn w)) := by
    intro j
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_add, map_smul, add_smul, smul_eq_mul, mul_smul]
  rw [map_add, map_sum, upper_tder]
  unfold ArrowAlgebra.upper
  rw [GradedCompletion.component_mk, GradedCompletion.component_mk,
    Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Submodule.coe_add,
    AddSubmonoidClass.coe_finsetSum (s := Finset.univ) (f := fun j : Fin n => α j •
      ∑ w : Fin d → Fin n, KV.Ass.coeff (List.ofFn w) (KV.Ass.gen j : KV.Ass K (Fin n)) •
        ArrowAlgebra.homogeneous K d (tree j (List.ofFn w)))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul, sum_coeff_gen, map_smul]

/-- The zero derivation with the scalar `1` in place `k` of `a_n` goes to the short arrow on
strand `k`, with its head above its tail. -/
theorem upper_short (k : Fin n) :
    ArrowAlgebra.upper (0 : KV.tder K n) (Pi.single k 1) =
      GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) 1
        (ArrowAlgebra.homogeneous K 1 (arrow k k)) := by
  have hzero : ArrowAlgebra.upper (0 : KV.tder K n) 0 = 0 := by
    have h := upper_add_smul K 1 (0 : KV.tder K n) 0 0 0
    rw [one_smul, one_smul, one_smul, add_zero, add_zero] at h
    exact left_eq_add.1 h
  rw [upper_eq_add_short, hzero, zero_add, Finset.sum_eq_single k, Pi.single_eq_same,
    one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The short arrows on two strands are not zero, so the map `u` does not vanish on the
summand `a₂` of its domain. -/
theorem upper_short_ne_zero (k : Fin 2) :
    ArrowAlgebra.upper (0 : KV.tder K 2) (Pi.single k 1) ≠ 0 := by
  have hd : ∀ i : Fin 2, (arrow i i).degree = 1 := by decide
  have ht : ∀ i : Fin 2, tailCount i (arrow i i).1 = 1 := by decide
  intro h
  have h1 := congrArg (fun x => (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 x :
    ArrowAlgebra K 2)) h
  simp only [upper_short, GradedCompletion.component_ofHomogeneous, if_true,
    map_zero] at h1
  rw [homogeneous_eq K _ (hd k)] at h1
  obtain ⟨φ, hφ⟩ := exists_tailHom K k
  have h2 := hφ (arrow k k)
  rw [h1, map_zero, ht k, pow_one] at h2
  exact Polynomial.X_ne_zero h2.symm

attribute [local instance] LieRing.ofAssociativeRing in
/-- **The domain `tder_n ⊕ a_n` is the space of the tuples of Lie series**, as in the
source: every tuple `(a_j)` of Lie series is `(D_j + α_j x_j)` for exactly one tangential
derivation `D`, with its normalised tuple `(D_j)`, and one family of scalars `α`; and every
such tuple is a tuple of Lie series. -/
theorem exists_unique_tder_add_short (a : Fin n → KV.Ass K (Fin n)) :
    (∀ j, a j ∈ KV.lie K (Fin n)) ↔
      ∃! p : KV.tder K n × (Fin n → K),
        ∀ j, a j = (p.1 : Fin n → KV.Ass K (Fin n)) j + p.2 j • KV.Ass.gen j := by
  constructor
  · intro ha
    have hD : (fun k => a k - KV.Ass.coeff [k] (a k) • KV.Ass.gen k) ∈ KV.tder K n := by
      refine KV.mem_tder_iff.2 fun k => ⟨?_, ?_⟩
      · exact (KV.lie K (Fin n)).sub_mem (ha k)
          ((KV.lie K (Fin n)).smul_mem _ (KV.gen_mem_lie k))
      · rw [map_sub, map_smul, KV.Ass.coeff_gen, if_pos rfl, smul_eq_mul, mul_one, sub_self]
    refine ⟨(⟨_, hD⟩, fun k => KV.Ass.coeff [k] (a k)), fun j => (sub_add_cancel _ _).symm, ?_⟩
    rintro ⟨D, α⟩ h
    have hα : α = fun k => KV.Ass.coeff [k] (a k) := by
      funext k
      have h1 := congrArg (KV.Ass.coeff [k]) (h k)
      rw [map_add, map_smul, KV.Ass.coeff_gen, if_pos rfl, smul_eq_mul, mul_one,
        (KV.mem_tder_iff.1 D.2 k).2, zero_add] at h1
      exact h1.symm
    refine Prod.ext (Subtype.ext (funext fun k => ?_)) hα
    have h2 := h k
    rw [hα] at h2
    exact (sub_eq_of_eq_add h2).symm
  · rintro ⟨p, hp, -⟩ j
    rw [hp j]
    exact (KV.lie K (Fin n)).add_mem (KV.mem_tder_iff.1 p.1.2 j).1
      ((KV.lie K (Fin n)).smul_mem _ (KV.gen_mem_lie j))

/-- The indicator of the diagrams with exactly two arrow ends on strand `i`, one of them a
tail: among the diagrams with one arrow, these are the two short arrows on strand `i`. -/
def shortInd (i : Fin n) (D : StrandDiagram n) : ℤ :=
  if (D.1 i).length = 2 ∧ tailCount i D.1 = 1 then 1 else 0

/-- Families of words that agree strand by strand up to the order of the letters give
diagrams with the same number of arrow ends on every strand. -/
theorem length_ofWord_eq_of_perm (i : Fin n) {w w' : Fin n → List (ℕ ⊕ ℕ)}
    (h : ∀ k, (w k).Perm (w' k)) : ((ofWord w).1 i).length = ((ofWord w').1 i).length := by
  have hp : (ArrowWord.ends w).Perm (ArrowWord.ends w') :=
    List.Perm.flatMap_left _ fun k _ => h k
  by_cases hw : ArrowWord.IsValid w
  · have hw' := (ArrowWord.isValid_iff_of_perm hp).1 hw
    rw [ofWord_val hw, ofWord_val hw']
    exact (h i).length_eq
  · have hw' : ¬ArrowWord.IsValid w' := fun h' => hw ((ArrowWord.isValid_iff_of_perm hp).2 h')
    have h1 : ofWord w = empty n := dif_neg hw
    have h2 : ofWord w' = empty n := dif_neg hw'
    rw [h1, h2]

/-- Moving an arrow end to either side of another end does not change the indicator of the
short arrows. -/
theorem shortInd_reattach (i : Fin n) (D : StrandDiagram n) (m m' : ℕ ⊕ ℕ) :
    shortInd i (D.reattach m m' true) = shortInd i (D.reattach m m' false) := by
  have hl : ((D.reattach m m' true).1 i).length = ((D.reattach m m' false).1 i).length := by
    refine length_ofWord_eq_of_perm i fun k => List.Perm.flatMap_left _ fun e _ => ?_
    by_cases h1 : e = m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : e = m'
      · rw [if_pos h2, if_pos h2]
        exact List.Perm.swap _ _ _
      · rw [if_neg h2, if_neg h2]
  unfold shortInd
  rw [tailCount_reattach i D m m', hl]

/-- The indicator of the short arrows does not depend on the numbering of the arrows. -/
theorem shortInd_rename (i : Fin n) (D D' : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : shortInd i D = shortInd i D' := by
  have ht : tailCount i D'.1 = tailCount i D.1 := by
    rw [h]
    unfold tailCount ArrowWord.rename
    rw [List.filter_map, List.length_map]
    congr 2
    funext e
    cases e <;> rfl
  have hl : (D'.1 i).length = (D.1 i).length := by
    rw [h]
    unfold ArrowWord.rename
    rw [List.length_map]
  unfold shortInd
  rw [ht, hl]

/-- The indicator of the short arrows on a strand descends to the algebra of arrow diagrams:
there is a linear functional with the value `1` on the classes of the diagrams with two
arrow ends on strand `i`, one of them a tail, and `0` on the classes of the others. -/
theorem exists_shortCoeff (i : Fin n) :
    ∃ ψ : ArrowAlgebra K n →ₗ[K] K, ∀ D : StrandDiagram n,
      ψ (ArrowAlgebra.of K D) = ((shortInd i D : ℤ) : K) :=
  exists_indCoeff K (shortInd i) (shortInd_rename i)
    (fun W _ _ _ _ _ => shortInd_reattach i W _ _)
    (fun W _ _ => shortInd_reattach i W _ _)
    (fun W a b _ _ _ => by
      rw [shortInd_reattach i W, shortInd_reattach i W, sub_self, sub_self, add_zero])

/-- **The short arrows are a new summand.** On two strands the trees of a tangential
derivation are never the short arrow on a strand: a linear functional on the algebra of
arrow diagrams is `1` on the short arrow on strand `k` and `0` on the two arrows between the
strands, which span the terms of degree one of the trees of the tangential derivations. So
the values of `u` on `a₂` are not values of `u` on `tder₂`. -/
theorem upper_tder_ne_short (D : KV.tder K 2) (k : Fin 2) :
    ArrowAlgebra.upper D 0 ≠ ArrowAlgebra.upper (0 : KV.tder K 2) (Pi.single k 1) := by
  have hd : ∀ i : Fin 2, (arrow i i).degree = 1 := by decide
  have hv : ∀ i : Fin 2, shortInd i (arrow (1 : Fin 2) 0) = 0 ∧
      shortInd i (arrow (0 : Fin 2) 1) = 0 ∧ shortInd i (arrow i i) = 1 := by decide
  intro h
  obtain ⟨ψ, hψ⟩ := exists_shortCoeff K k
  have h1 := congrArg (fun x => ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 x :
    ArrowAlgebra K 2)) h
  simp only [upper_component_one, upper_short, GradedCompletion.component_ofHomogeneous,
    if_true] at h1
  rw [homogeneous_eq K _ (hd k), map_add, map_smul, map_smul, hψ, hψ, hψ, (hv k).1,
    (hv k).2.1, (hv k).2.2] at h1
  simp at h1

/-- **The map `u` is not the map `l`.** On two strands the weight system of the Euclidean
motions that reads the first coordinate off the vacuum on both strands vanishes on the term
of degree two of the trees of the tuple `([x₁, x₂], 0)` with their heads above their tails,
the value of `u`, and takes the value `2` on the same trees with their heads below their
tails, the value of the other splitting `l` of the source: the two differ by a wheel. -/
theorem upper_ne_lower :
    ∃ ψ : ArrowAlgebra K 2 →ₗ[K] K,
      (∀ D : StrandDiagram 2, ψ (ArrowAlgebra.of K D) =
        ((StrandWeight.weight ![1, 1] ![0, 0] D : ℤ) : K)) ∧
      (∀ D : KV.tder K 2,
        (D : Fin 2 → KV.Ass K (Fin 2)) 0 =
            KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0 →
          (D : Fin 2 → KV.Ass K (Fin 2)) 1 = 0 →
            ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
              (ArrowAlgebra.upper D 0)) = 0) ∧
      ψ (ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 0], [Sum.inl 1]]) -
        ArrowAlgebra.of K (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]])) = 2 := by
  obtain ⟨ψ, hψ⟩ := exists_weightCoeff K (n := 2) ![1, 1] ![0, 0]
  have hw : ∀ D : StrandDiagram 2, D.degree = 2 →
      StrandWeight.weight ![1, 1] ![0, 0] D =
        ∑ x, ∑ y, StrandWeight.famWeight ![1, 1] ![0, 0]
          (StrandWeight.letterMat 2 ![x, y]) D.1 := fun D hD => by
    rw [StrandWeight.weight_eq _ _ D hD, sum_fun_two]
  have u1 : StrandWeight.weight ![1, 1] ![0, 0]
      (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]] : StrandDiagram 2) = 0 := by
    rw [hw _ (by decide)]
    decide +kernel
  have u2 : StrandWeight.weight ![1, 1] ![0, 0]
      (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]] : StrandDiagram 2) = 0 := by
    rw [hw _ (by decide)]
    decide +kernel
  have l1 : StrandWeight.weight ![1, 1] ![0, 0]
      (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 0], [Sum.inl 1]] : StrandDiagram 2) = 2 := by
    rw [hw _ (by decide)]
    decide +kernel
  have l2 : StrandWeight.weight ![1, 1] ![0, 0]
      (ofWord ![[Sum.inr 0, Sum.inr 1, Sum.inl 1], [Sum.inl 0]] : StrandDiagram 2) = 0 := by
    rw [hw _ (by decide)]
    decide +kernel
  refine ⟨ψ, hψ, fun D h0 h1 => ?_, ?_⟩
  · rw [(upper_two_bracket K D h0 h1).2.2, map_sub, hψ, hψ, u1, u2]
    simp
  · rw [map_sub, hψ, hψ, l1, l2]
    norm_num

end Domain

/-! ### The wheels with one spoke, on any number of strands -/

section OneSpoke

variable (K : Type*) [Field K] {n : ℕ}

/-- The ends of a family of words with a single nonempty word. -/
theorem ends_single (k : Fin n) (l : List (ℕ ⊕ ℕ)) :
    ArrowWord.ends (fun m : Fin n => if m = k then l else []) = l := by
  unfold ArrowWord.ends
  have h : ∀ L : List (Fin n), L.Nodup →
      L.flatMap (fun m : Fin n => if m = k then l else []) = if k ∈ L then l else [] := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, ih hL.2]
      by_cases ha : a = k
      · subst ha
        simp [hL.1]
      · have ha' : ¬ k = a := fun h => ha h.symm
        simp [ha, ha']
  rw [h _ (List.nodup_finRange n), if_pos (List.mem_finRange k)]

/-- One arrow with both ends on strand `k`, in either order, is a diagram with one arrow. -/
theorem isValid_short (k : Fin n) (l : List (ℕ ⊕ ℕ))
    (hl : l = [Sum.inl 0, Sum.inr 0] ∨ l = [Sum.inr 0, Sum.inl 0]) :
    ArrowWord.IsValid (fun m : Fin n => if m = k then l else []) ∧
      ArrowWord.degree (fun m : Fin n => if m = k then l else []) = 1 := by
  unfold ArrowWord.IsValid ArrowWord.degree
  rw [ends_single]
  rcases hl with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- The wheel of a one-letter word `x_k`: the short arrow on strand `k` with its head below
its tail minus the one with its head above its tail, for any number of strands. -/
theorem wheelTerms_single (k : Fin n) :
    wheelTerms [k] =
      [(1, ofWord fun m => if m = k then [Sum.inr 0, Sum.inl 0] else []),
        (-1, ofWord fun m => if m = k then [Sum.inl 0, Sum.inr 0] else [])] := by
  unfold wheelTerms
  simp only [List.getLast?_singleton, List.length_singleton, Nat.sub_self]
  have hc : combOrders 0 = [(1, [0])] := by decide
  rw [hc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range_zero,
    List.filter_nil, List.map_nil, List.nil_append, List.map_cons, mul_one,
    List.cons_append]

/-- The wheel of a one-letter word is an RI relation, so its class vanishes: the wheels with
one spoke are zero in the algebra of arrow diagrams on any number of strands. -/
theorem wheel_single_eq_zero (k : Fin n) :
    ((wheelTerms [k]).map fun t => (t.1 : K) • ArrowAlgebra.of K t.2).sum = 0 := by
  have hv := isValid_short k [Sum.inl 0, Sum.inr 0] (Or.inl rfl)
  have hD : (ofWord (fun m : Fin n => if m = k then [Sum.inl 0, Sum.inr 0] else [])).1 =
      fun m : Fin n => if m = k then [Sum.inl 0, Sum.inr 0] else [] := ofWord_val hv.1
  have hdeg : (ofWord (fun m : Fin n => if m = k then [Sum.inl 0, Sum.inr 0] else [])).degree
      = 1 := by
    unfold StrandDiagram.degree
    rw [hD, hv.2]
  have hri : riTerms (ofWord (fun m : Fin n => if m = k then [Sum.inl 0, Sum.inr 0] else []))
      0 = wheelTerms [k] := by
    rw [wheelTerms_single]
    unfold riTerms reattach
    rw [hD]
    congr 2
    · congr 1
      funext m
      by_cases h : m = k
      · simp [h]
      · simp [h]
    · congr 2
      funext m
      by_cases h : m = k
      · simp [h]
      · simp [h]
  have h0 := mk_eq_zero K (x := formalSum K (riTerms
    (ofWord (fun m : Fin n => if m = k then [Sum.inl 0, Sum.inr 0] else [])) 0))
    (Or.inr ⟨_, 0, by rw [hdeg]; decide, rfl⟩)
  rwa [mk_formalSum, hri] at h0

/-- The wheels of a combination of cyclic words have no term of degree one, on any number of
strands: the wheels with one spoke vanish by RI. -/
theorem wheelSum_component_one_eq_zero [CharZero K] (b : KV.tr K (Fin n)) :
    GradedCompletion.component (ArrowAlgebra.degreePart K n) 1 (ArrowAlgebra.wheelsOfTr b) = 0 := by
  obtain ⟨x, rfl⟩ := KV.tr.mk_surjective b
  rw [wheelSum_mk_component]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hw : List.ofFn w = [w 0] := by simp
  have hdeg : ∀ t ∈ wheelTerms [w 0], t.2.degree = 1 := by
    intro t ht
    rw [wheelTerms_single] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · have hv := isValid_short (w 0) [Sum.inr 0, Sum.inl 0] (Or.inr rfl)
      change ArrowWord.degree (ofWord _).1 = 1
      rw [ofWord_val hv.1, hv.2]
    · have hv := isValid_short (w 0) [Sum.inl 0, Sum.inr 0] (Or.inl rfl)
      change ArrowWord.degree (ofWord _).1 = 1
      rw [ofWord_val hv.1, hv.2]
  rw [hw, coe_sum_homogeneous K _ hdeg, wheel_single_eq_zero, smul_zero]

/-- The sums of wheels send the cyclic words of one letter to zero, on any number of strands:
this is why `ι` is defined on the quotient `trˢ_n` of the cyclic words by their part of degree
one, as in Remark 3.20 of the source. -/
theorem wheelSum_mk_gen [CharZero K] (k : Fin n) :
    ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.Ass.gen k : KV.Ass K (Fin n))) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero]
  by_cases hd : d = 1
  · subst hd
    exact wheelSum_component_one_eq_zero K _
  · rw [wheelSum_mk_component]
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : ∀ r,
        KV.Ass.coeff ((List.ofFn w).rotate r) (KV.Ass.gen k : KV.Ass K (Fin n)) = 0 := by
      intro r
      rw [KV.Ass.coeff_gen, if_neg]
      intro h
      have h2 := congrArg List.length h
      rw [List.length_rotate, List.length_ofFn, List.length_singleton] at h2
      exact hd h2
    simp only [h0, Finset.sum_const_zero, mul_zero, zero_smul]

/-- The map `ι` is injective on `tr^s_n`, as in the exact sequence of Remark 3.20 of the
source: the wheels of a series of cyclic words vanish exactly when, for every word with at
least two letters, the coefficients of its rotations sum to zero, that is, when the class of
the series lies in the part of degree at most one. -/
theorem wheelSum_mk_eq_zero_iff_rotate [CharZero K] (f : KV.Ass K (Fin n)) :
    ArrowAlgebra.wheelsOfTr (KV.tr.mk f) = 0 ↔ ∀ w : List (Fin n), 2 ≤ w.length →
      ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f = 0 :=
  ArrowAlgebra.wheelSum_mk_eq_zero_iff f

/-- The map `ι` is injective, as the left arrow of the exact sequence of Remark 3.20 of the
source: a class of `trˢ_n` with no wheels is zero. -/
theorem wheelSum_injective [CharZero K] :
    Function.Injective (ArrowAlgebra.wheelSum (K := K) (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  rw [ArrowAlgebra.wheelSum_mk, wheelSum_mk_eq_zero_iff_rotate] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  have h0 : KV.tr.mk (f - ∑ k : Fin n, KV.Ass.coeff [k] f • KV.Ass.gen k) = 0 := by
    rw [KV.tr.mk_eq_zero_iff]
    refine KV.mem_trKer_of_sum_coeff_rotate_eq_zero fun w hw => ?_
    rcases w with _ | ⟨a, _ | ⟨b, v⟩⟩
    · exact absurd rfl hw
    · simp [KV.Ass.coeff_gen]
    · have h1 : ∀ r k, KV.Ass.coeff ((a :: b :: v).rotate r)
          (KV.Ass.gen k : KV.Ass K (Fin n)) = 0 := by
        intro r k
        rw [KV.Ass.coeff_gen, if_neg]
        intro h
        have h2 := congrArg List.length h
        simp at h2
      simp only [map_sub, map_sum, map_smul, h1, smul_zero, Finset.sum_const_zero, sub_zero]
      exact hq _ (by simp)
  rw [map_sub, sub_eq_zero, map_sum] at h0
  rw [h0]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[k], rfl, ?_⟩)
  simp

end OneSpoke

/-! ### The map `u` splits the exact sequence, before and after the relation RI -/

section Splitting

open scoped TensorProduct

variable {K : Type*} [Field K] {n : ℕ}

/-- The short arrows are central: the values of `u` on `a_n` commute with every element. -/
theorem commute_upper_short (α : Fin n → K) (y : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    Commute (ArrowAlgebra.upper (0 : KV.tder K n) α) y := by
  have h := ArrowAlgebra.commute_sum_smul_arrow_self K α y
  rwa [upper_eq_add_short, StrandWords.upper_zero, zero_add]

attribute [local instance] LieRing.ofAssociativeRing in
/-- **The map `u` is a map of Lie algebras**: the commutator of the values at `(D, α)` and
`(D', α')` is the value at the commutator of the derivations `D` and `D'`. -/
theorem lie_upper (D D' : KV.tder K n) (α α' : Fin n → K) :
    ∃ E : KV.tder K n,
      KV.tupleDer (E : Fin n → KV.Ass K (Fin n)) =
          KV.tupleDer (D : Fin n → KV.Ass K (Fin n)) * KV.tupleDer (D' : Fin n → KV.Ass K (Fin n)) -
            KV.tupleDer (D' : Fin n → KV.Ass K (Fin n)) *
              KV.tupleDer (D : Fin n → KV.Ass K (Fin n)) ∧
        ⁅ArrowAlgebra.upper D α, ArrowAlgebra.upper D' α'⁆ = ArrowAlgebra.upper E 0 := by
  have hs : ∀ (F : KV.tder K n) (β : Fin n → K), ArrowAlgebra.upper F β =
      StrandWords.treeSeries (F : Fin n → KV.Ass K (Fin n)) + ArrowAlgebra.upper 0 β := by
    intro F β
    have h := upper_add_smul K 1 F 0 0 β
    rwa [one_smul, one_smul, one_smul, add_zero, zero_add, ← StrandWords.treeSeries_coe] at h
  refine ⟨⟨_, KV.bracket_mem_tder D.2 D'.2⟩, (KV.tupleDer_mul_sub_mul _ _).symm, ?_⟩
  rw [hs D, hs D', add_lie, lie_add, (commute_upper_short α _).lie_eq,
    (commute_upper_short α' _).symm.lie_eq, add_zero, add_zero,
    StrandWords.lie_treeSeries (fun k => (KV.mem_tder_iff.1 D.2 k).1)
      fun k => (KV.mem_tder_iff.1 D'.2 k).1, ← StrandWords.treeSeries_coe]

/-- **The map `u` splits the exact sequence of Remark 3.20 of the source**: a tree and a sum of
wheels with `u(D, α) + ι(b) = u(D', α') + ι(b')` have the same derivation and the same scalars,
so `(D, α)` can be read off `u(D, α)` modulo wheels. -/
theorem upper_add_wheelSum_injective [CharZero K] (D D' : KV.tder K n) (α α' : Fin n → K)
    (b b' : KV.tr K (Fin n) ⧸ KV.tr.degreePart K (Fin n) 1)
    (h : ArrowAlgebra.upper D α + ArrowAlgebra.wheelSum b =
      ArrowAlgebra.upper D' α' + ArrowAlgebra.wheelSum b') : D = D' ∧ α = α' ∧ b = b' := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective x
  obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ b'
  obtain ⟨f', rfl⟩ := KV.tr.mk_surjective x'
  obtain ⟨hD, hα, -⟩ := ArrowAlgebra.eq_of_upper_add_wheelSum_eq h
  subst hD hα
  exact ⟨rfl, rfl, wheelSum_injective K (add_left_cancel h)⟩

/-- **The wheels are primitive**: the terms of `ι(b)` have the coproduct `x ⊗ 1 + 1 ⊗ x`, so `ι` has
its values in `𝒫ˢʷ`. -/
theorem comul_wheelSum [CharZero K] (b : KV.tr K (Fin n) ⧸ KV.tr.degreePart K (Fin n) 1) (d : ℕ)
    {x : ArrowAlgebra K n}
    (hx : x = GradedCompletion.component (ArrowAlgebra.degreePart K n) d
      (ArrowAlgebra.wheelSum b)) :
    StrandWords.comul K n x = x ⊗ₜ 1 + 1 ⊗ₜ x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have h := StrandWords.component_upper_add_wheelSum_mem_connected (0 : KV.tder K n) 0 f d
  rw [StrandWords.upper_zero, zero_add] at h
  rw [hx]
  exact StrandWords.comul_of_mem_connected h

/-- **The exact sequence of Remark 3.20 of the source**: the series with primitive terms, which form
the completion of `𝒫ˢʷ`, are the sums `u(D, α) + ι(b)`, each for one `(D, α)` in `tder_n ⊕ a_n` and
one `b` in `trˢ_n`. -/
theorem primitive_iff_existsUnique [CharZero K]
    (ℓ : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    (∀ d, ∀ x : ArrowAlgebra K n, x = GradedCompletion.component (ArrowAlgebra.degreePart K n) d ℓ →
      StrandWords.comul K n x = x ⊗ₜ 1 + 1 ⊗ₜ x) ↔
    ∃! p : (KV.tder K n × (Fin n → K)) × (KV.tr K (Fin n) ⧸ KV.tr.degreePart K (Fin n) 1),
      ℓ = ArrowAlgebra.upper p.1.1 p.1.2 + ArrowAlgebra.wheelSum p.2 := by
  constructor
  · intro h
    obtain ⟨D, α, b, hℓ⟩ := StrandWords.exists_upper_add_wheelSum fun d =>
      StrandWords.mem_connected_iff_comul.2 ⟨GradedCompletion.component_mem d ℓ, h d _ rfl⟩
    refine ⟨((D, α), Submodule.Quotient.mk b), hℓ, ?_⟩
    rintro ⟨⟨D', α'⟩, b'⟩ h'
    obtain ⟨rfl, rfl, rfl⟩ := upper_add_wheelSum_injective D' D α' α b' (Submodule.Quotient.mk b)
      (h'.symm.trans hℓ)
    rfl
  · rintro ⟨⟨⟨D, α⟩, b⟩, rfl, -⟩ d x rfl
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact StrandWords.comul_of_mem_connected
      (StrandWords.component_upper_add_wheelSum_mem_connected D α f d)

/-- **The divergence**: the trees of a tangential derivation `D` with their heads below all their
tails, minus the trees with their heads above, are the wheels of the divergence of `D`. -/
theorem lowerSeries_sub_upper [CharZero K] (D : KV.tder K n) :
    StrandWords.lowerSeries (D : Fin n → KV.Ass K (Fin n)) - ArrowAlgebra.upper D 0 =
      ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.div (D : Fin n → KV.Ass K (Fin n)))) := by
  rw [StrandWords.lowerSeries_eq fun k => (KV.mem_tder_iff.1 D.2 k).1, StrandWords.treeSeries_coe,
    add_sub_cancel_left, ArrowAlgebra.wheelSum_mk]

/-- **The map `u` before the relation RI.** In Section 3.2 of the source `u` has its values in the
algebra `𝒜ʷ(↑ₙ)`, in which RI is not imposed. `ArrowAlgebra.upper` is that map followed by the
quotient map onto `𝒜ˢʷ(↑ₙ)`, as in Section 4.5 of the source. -/
theorem upper_eq_map_upper (D : KV.tder K n) (α : Fin n → K) :
    ArrowAlgebra.upper D α =
      GradedCompletion.map (FurtherNotions.FramedArrowAlgebra.modRI K n)
        (fun _ _ => FurtherNotions.FramedArrowAlgebra.modRI_mem_degreePart K)
        (FurtherNotions.FramedArrowAlgebra.upper D α) :=
  (FurtherNotions.FramedArrowAlgebra.map_upper D α).symm

/-- **Nothing is lost modulo RI**: the quotient map from `𝒜ʷ(↑ₙ)` onto `𝒜ˢʷ(↑ₙ)` is injective on
the values of `u`. It is not injective: on every strand it identifies the short arrow with its
reverse, which differ in `𝒜ʷ(↑ₙ)`. -/
theorem modRI_injOn_upper [CharZero K] :
    Set.InjOn
        (GradedCompletion.map (𝒜 := FurtherNotions.FramedArrowAlgebra.degreePart K n)
          (FurtherNotions.FramedArrowAlgebra.modRI K n)
          fun _ _ => FurtherNotions.FramedArrowAlgebra.modRI_mem_degreePart K)
        {x | ∃ (D : KV.tder K n) (α : Fin n → K), FurtherNotions.FramedArrowAlgebra.upper D α = x} ∧
      ∀ k : Fin n,
        FurtherNotions.FramedArrowAlgebra.mk K n (formalSum K ((arrow k k).riTerms 0)) ≠ 0 ∧
          FurtherNotions.FramedArrowAlgebra.modRI K n
            (FurtherNotions.FramedArrowAlgebra.mk K n (formalSum K ((arrow k k).riTerms 0))) = 0 := by
  refine ⟨?_, fun k => ⟨FurtherNotions.FramedArrowAlgebra.mk_riTerms_ne_zero k,
    mk_eq_zero K (Or.inr ⟨_, 0, ?_, rfl⟩)⟩⟩
  · rintro _ ⟨D, α, rfl⟩ _ ⟨D', α', rfl⟩ h
    rw [← upper_eq_map_upper, ← upper_eq_map_upper] at h
    obtain ⟨hD, hα, -⟩ := upper_add_wheelSum_injective D D' α α' 0 0 (by rw [h])
    rw [hD, hα]
  · rw [ArrowAlgebra.degree_arrow_self]
    decide

/-- **The map `ι` before the relation RI.** In the exact sequence of Section 3.2 of the source `ι`
is defined on all of `tr_n` and has its values in `𝒜ʷ(↑ₙ)`, in which RI is not imposed. Followed
by the quotient map onto `𝒜ˢʷ(↑ₙ)` it is `ArrowAlgebra.wheelSum`. -/
theorem wheelSum_eq_map_wheels [CharZero K] (b : KV.tr K (Fin n)) :
    ArrowAlgebra.wheelSum (Submodule.Quotient.mk b) =
      GradedCompletion.map (FurtherNotions.FramedArrowAlgebra.modRI K n)
        (fun _ _ => FurtherNotions.FramedArrowAlgebra.modRI_mem_degreePart K)
        (FurtherNotions.FramedArrowAlgebra.wheels b) :=
  (FurtherNotions.FramedArrowAlgebra.map_wheels b).symm

/-- **RI removes the one-wheels and nothing else**: before RI the wheels of a nonzero series of
cyclic words do not vanish. -/
theorem framed_wheels_injective [CharZero K] :
    Function.Injective (FurtherNotions.FramedArrowAlgebra.wheels (K := K) (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  have h2 := wheelSum_eq_map_wheels (KV.tr.mk f)
  rw [hb, map_zero, ArrowAlgebra.wheelSum_mk, wheelSum_mk_eq_zero_iff_rotate] at h2
  rw [KV.tr.mk_eq_zero_iff]
  refine KV.mem_trKer_of_sum_coeff_rotate_eq_zero fun w hw => ?_
  rcases w with _ | ⟨k, _ | ⟨l, v⟩⟩
  · exact absurd rfl hw
  · have h1 := congrArg (FurtherNotions.FramedArrowAlgebra.shortMap K k)
      (FurtherNotions.FramedArrowAlgebra.component_wheels (KV.tr.mk f) 1)
    have ht : ∀ w : Fin 1 → Fin n, FurtherNotions.FramedArrowAlgebra.shortMap K k
        (((wheelTerms (List.ofFn w)).map fun t =>
          (t.1 : K) • FurtherNotions.FramedArrowAlgebra.homogeneous K 1 t.2).sum :
            FurtherNotions.FramedArrowAlgebra K n) = if w = ![k] then -DualNumber.eps else 0 := by
      intro w
      have hd : ∀ l : List (ℕ ⊕ ℕ), l.Perm [Sum.inl 0, Sum.inr 0] →
          (FurtherNotions.FramedArrowAlgebra.homogeneous K 1
            (ofWord fun m => if m = w 0 then l else []) : FurtherNotions.FramedArrowAlgebra K n) =
          FurtherNotions.FramedArrowAlgebra.of K (ofWord fun m => if m = w 0 then l else []) := by
        intro l hl
        have hv := FurtherNotions.FramedArrowAlgebra.isValid_short (w 0) hl
        unfold FurtherNotions.FramedArrowAlgebra.homogeneous
        rw [dif_pos (by unfold StrandDiagram.degree; rw [ofWord_val hv.2, hv.1])]
      rw [show List.ofFn w = [w 0] by simp, wheelTerms_single]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
        one_smul, Int.cast_neg, neg_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_neg,
        hd _ (List.Perm.refl _), hd _ (List.Perm.swap _ _ _),
        FurtherNotions.FramedArrowAlgebra.shortMap_of, FurtherNotions.FramedArrowAlgebra.shortHom_up,
        FurtherNotions.FramedArrowAlgebra.shortHom_down, zero_add]
      have hw : k = w 0 ↔ w = ![k] :=
        ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, h]; rfl, fun h => by rw [h]; rfl⟩
      simp only [hw]
      split_ifs <;> simp
    rw [hb, map_zero, map_zero, map_sum] at h1
    simp only [map_smul, ht, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      FurtherNotions.FramedArrowAlgebra.rotateCoeff_mk] at h1
    have h3 := congrArg TrivSqZeroExt.snd h1
    simpa using h3
  · exact h2 _ (by simp)

end Splitting

end ArrowAlgebraSanity

end WFoamB
