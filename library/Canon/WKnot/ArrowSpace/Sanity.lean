import Canon.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.ArrowDiagram
import Canon.Lemmas.WKnot.DegreeTwo
import Canon.Lemmas.WFoam.ArrowKnotEquiv
import Canon.Lemmas.WKnot.CompletionGraded
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for the space of arrow diagrams

Instances of the TC, RI and 6T relations, the relations that they give among the diagrams
with at most two arrows, and functionals on the space of arrow diagrams: the augmentation,
which shows that no diagram vanishes, the counts of diagrams of a given degree, which show
that the parts of different degrees are independent, and the coefficient of the diagram with
two crossed arrows (`WKnot.ArrowSpace.crossCoeff`, from `Canon.Lemmas.WKnot.DegreeTwo`), which
shows that the part of degree two has dimension two: heads do not commute. The graded
completion is uncountable: it holds all infinite sums, and the space lies in it as the finite
sums, so that the completion is strictly larger. The parts of different degrees are
independent, every sequence of terms belongs to exactly one element of the completion, and
the terms of one element in different degrees are linearly independent when they are not
zero. The algebra of arrow diagrams on one vertical strand, `WFoamB.ArrowAlgebra ℚ 1`, defined by
the relations TC, 4T and RI, is the same as the space, by a linear bijection that matches the
diagrams with the same word, the degrees and the products. The juxtaposition product makes
the space a graded algebra, and its graded completion in the sense of `GradedCompletion` is
the graded completion defined here, with the same terms and the same products.
-/

namespace WKnot.ArrowSpace.Sanity

open List

/-- The diagram without arrows. -/
def empty : ArrowDiagram := ⟨[], by decide⟩

/-- The diagram with one arrow whose tail comes before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- The diagram with one arrow whose head comes before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-- Two parallel arrows: the two tails, then the two heads in the same order. -/
def parallel : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩

/-- Two nested arrows: the two tails, then the two heads in the opposite order. -/
def nested : ArrowDiagram := ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩

/-- Two isolated arrows one after the other. -/
def twoRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩

/-- Two arrows whose heads are consecutive and whose tails are not. -/
def headPair : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩

/-- The diagram `headPair` with its two heads exchanged. -/
def headPairSwapped : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩

/-- Three arrows forming a triangle: the arrows `0` and `1` start together, the arrow `0`
ends where the arrow `2` starts, and the arrows `1` and `2` end together. -/
def triangle : ArrowDiagram :=
  ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1, Sum.inr 2], by decide⟩

/-- The functional on formal combinations of diagrams that counts the diagrams with `m`
arrows. -/
noncomputable def count (m : ℕ) : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D : ArrowDiagram => if D.degree = m then (1 : ℚ) else 0

/-- The functional on formal combinations of diagrams that counts all diagrams. -/
noncomputable def total : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ : ArrowDiagram => (1 : ℚ)

/-- The quotient map from formal combinations of diagrams to the space of arrow diagrams. -/
noncomputable def proj : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ArrowSpace :=
  (Submodule.span ℚ arrowRelations).mkQ

theorem proj_single (D : ArrowDiagram) (c : ℚ) : proj (Finsupp.single D c) = c • of D := by
  have h : Finsupp.single D c = c • Finsupp.single D (1 : ℚ) := by simp
  rw [h, map_smul]
  rfl

theorem proj_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) : proj r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)

theorem proj_surjective : Function.Surjective proj :=
  Submodule.mkQ_surjective _

/-! ### The relations -/

/-- Two consecutive tails commute. -/
theorem tcPair_parallel : TCPair parallel nested := by decide

/-- Two consecutive heads do not commute by a TC relation. -/
theorem not_tcPair_headPair : ¬ TCPair headPair headPairSwapped := by decide

/-- An isolated arrow may be reversed. -/
theorem riPair_arrowRight : RIPair arrowRight arrowLeft := by decide

/-- The inner one of two nested arrows is isolated and may be reversed. -/
theorem riPair_nested :
    RIPair nested ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide

/-- An arrow whose tail and head are separated by another arrow end may not be reversed. -/
theorem not_riPair_parallel :
    ¬ RIPair parallel ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ := by decide

theorem isTriangle_triangle : IsTriangle triangle.word 0 1 2 := by decide

/-- In a triangle the first arrow ends where the third one starts. -/
theorem not_isTriangle_triangle : ¬ IsTriangle triangle.word 1 0 2 := by decide

/-- The six terms of the 6T relation of `triangle`: the three ways of removing one arrow,
and the same after the two arrow ends at each of the three places have been exchanged. -/
theorem sixTerms_triangle :
    sixTerms triangle.word 0 1 2 =
      [(1, parallel), (1, twoRight), (1, parallel), (-1, nested), (-1, parallel),
        (-1, nested)] := by
  decide

/-- A TC relation holds in the space of arrow diagrams. -/
theorem of_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') : of D = of D' := by
  have key := proj_eq_zero_of_mem (Or.inl ⟨D, D', Or.inl h, rfl⟩)
  rwa [map_sub, proj_single, proj_single, one_smul, one_smul, sub_eq_zero] at key

/-- An RI relation holds in the space of arrow diagrams. -/
theorem of_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') : of D = of D' := by
  have key := proj_eq_zero_of_mem (Or.inl ⟨D, D', Or.inr h, rfl⟩)
  rwa [map_sub, proj_single, proj_single, one_smul, one_smul, sub_eq_zero] at key

/-- A 6T relation holds in the space of arrow diagrams. -/
theorem sum_sixTerms_eq_zero {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    ((sixTerms D.word a b c).map fun p => (p.1 : ℚ) • of p.2).sum = 0 := by
  have key := proj_eq_zero_of_mem (Or.inr ⟨D, a, b, c, h, rfl⟩)
  rw [map_list_sum, map_map] at key
  rw [← key]
  congr 1
  exact map_congr_left fun p _ => (proj_single p.2 p.1).symm

/-- The two diagrams with one arrow are equal in the space of arrow diagrams. -/
theorem of_arrowRight : of arrowRight = of arrowLeft :=
  of_eq_of_riPair riPair_arrowRight

theorem of_parallel : of parallel = of nested :=
  of_eq_of_tcPair tcPair_parallel

/-- The 6T relation of `triangle` with TC: two parallel arrows are the product of two
isolated arrows. -/
theorem of_twoRight : of twoRight = of parallel := by
  have h := sum_sixTerms_eq_zero isTriangle_triangle
  rw [sixTerms_triangle] at h
  simp only [map_cons, map_nil, sum_cons, sum_nil, ← of_parallel, Int.cast_one, Int.cast_neg,
    one_smul, neg_smul, add_zero] at h
  rw [← sub_eq_zero, ← h]
  abel

/-! ### The space -/

/-- The classes of the diagrams span the space of arrow diagrams. -/
theorem span_range_of : Submodule.span ℚ (Set.range of) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := proj_surjective x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single D c =>
    rw [proj_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

theorem total_single (D : ArrowDiagram) (c : ℚ) : total (Finsupp.single D c) = c := by
  simp [total, Finsupp.linearCombination_single]

theorem count_single (m : ℕ) (D : ArrowDiagram) (c : ℚ) :
    count m (Finsupp.single D c) = if D.degree = m then c else 0 := by
  simp [count, Finsupp.linearCombination_single]

theorem degree_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') : D'.degree = D.degree := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h
  exact ArrowDiagram.degree_ofWord_swapLetters D (mem_tails.1 ha) (mem_tails.1 hb)

theorem degree_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') : D'.degree = D.degree := by
  obtain ⟨a, ha, -, rfl⟩ := h
  exact ArrowDiagram.degree_ofWord_swapLetters D (mem_tails.1 ha)
    (D.valid_word.inr_mem_iff.2 (mem_tails.1 ha))

/-- The six terms of a 6T relation all have one arrow less than the diagram of the triangle. -/
theorem degree_sixTerms {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    ∀ p ∈ sixTerms D.word a b c, p.2.degree + 1 = D.degree := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have hv := D.valid_word
  have ha : a ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have hb : b ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have hc : c ∈ tails D.word := mem_tails.2 (h2.subset (by simp))
  have hv' := hv.triangleSwap ha hb hc
  have ht : tails (triangleSwap a b c D.word) ~ tails D.word :=
    Perm.tails (triangleSwap_perm hv ha hb hc)
  intro p hp
  simp only [sixTerms, mem_cons, not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv hc
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv hb
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv ha
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 hc), ht.length_eq]; rfl
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 hb), ht.length_eq]; rfl
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 ha), ht.length_eq]; rfl

/-- The relations are homogeneous: the count of the diagrams with `m` arrows vanishes on
them. -/
theorem count_eq_zero_of_mem (m : ℕ) {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    count m r = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · have hd : D'.degree = D.degree := h.elim degree_eq_of_tcPair degree_eq_of_riPair
    rw [map_sub, count_single, count_single, hd, sub_self]
  · have hd := degree_sixTerms h
    simp only [sixTerms, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    simp only [sixTerms, map_cons, map_nil, sum_cons, sum_nil, map_add, map_zero, count_single]
    have e : ∀ E : ArrowDiagram, E.degree + 1 = D.degree → (E.degree = m ↔ D.degree = m + 1) :=
      fun E hE => by omega
    simp only [e _ d1, e _ d2, e _ d3, e _ d4, e _ d5, e _ d6]
    split_ifs <;> norm_num

/-- The sum of the coefficients vanishes on the relations. -/
theorem total_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    total r = 0 := by
  rcases hr with ⟨D, D', -, rfl⟩ | ⟨D, a, b, c, -, rfl⟩
  · rw [map_sub, total_single, total_single, sub_self]
  · simp only [sixTerms, map_cons, map_nil, sum_cons, sum_nil, map_add, map_zero, total_single]
    norm_num

/-- The augmentation of the space of arrow diagrams: every diagram is sent to `1`. -/
noncomputable def augmentation : ArrowSpace →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ total
    (Submodule.span_le.2 fun _ hr => total_eq_zero_of_mem hr)

/-- The coefficient of degree `m` on the space of arrow diagrams: a diagram is sent to `1`
if it has `m` arrows and to `0` otherwise. -/
noncomputable def degreeCount (m : ℕ) : ArrowSpace →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ (count m)
    (Submodule.span_le.2 fun _ hr => count_eq_zero_of_mem m hr)

theorem augmentation_of (D : ArrowDiagram) : augmentation (of D) = 1 :=
  total_single D 1

theorem degreeCount_of (m : ℕ) (D : ArrowDiagram) :
    degreeCount m (of D) = if D.degree = m then 1 else 0 :=
  count_single m D 1

/-- No diagram vanishes in the space of arrow diagrams. -/
theorem of_ne_zero (D : ArrowDiagram) : of D ≠ 0 := by
  intro h
  have := augmentation_of D
  rw [h, map_zero] at this
  exact zero_ne_one this

/-! ### The parts of given degree -/

theorem of_mem_degreePart (D : ArrowDiagram) : of D ∈ degreePart D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The coefficient of degree `n` vanishes on the part of degree `m ≠ n`. -/
theorem degreeCount_eq_zero_of_mem {m n : ℕ} (h : m ≠ n) {x : ArrowSpace}
    (hx : x ∈ degreePart m) : degreeCount n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degreeCount_of, if_neg (by omega)]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- A diagram lies in the part of its own degree only. -/
theorem of_mem_degreePart_iff (D : ArrowDiagram) (m : ℕ) :
    of D ∈ degreePart m ↔ D.degree = m := by
  refine ⟨fun h => ?_, fun h => h ▸ of_mem_degreePart D⟩
  by_contra hne
  have := degreeCount_eq_zero_of_mem (n := D.degree) (fun e => hne e.symm) h
  rw [degreeCount_of, if_pos rfl] at this
  exact one_ne_zero this

/-- The empty diagram does not lie in the part of degree one. -/
theorem of_empty_notMem_degreePart_one : of empty ∉ degreePart 1 := by
  rw [of_mem_degreePart_iff]
  decide

/-- The parts of all degrees together span the space of arrow diagrams. -/
theorem iSup_degreePart : ⨆ m, degreePart m = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart D)

/-- The part of degree zero is spanned by the empty diagram. -/
theorem degreePart_zero : degreePart 0 = Submodule.span ℚ {of empty} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    have : D = empty := ArrowDiagram.ext_word (ArrowDiagram.word_eq_nil_of_degree_eq_zero hD)
    exact Submodule.subset_span (by rw [this]; rfl)
  · rintro _ rfl
    exact of_mem_degreePart empty

/-- The part of degree one is spanned by the class of the one diagram with a single arrow,
which is not zero: it has dimension one. -/
theorem degreePart_one : degreePart 1 = Submodule.span ℚ {of arrowRight} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rcases ArrowDiagram.word_of_degree_eq_one hD with h | h
    · have : D = arrowRight := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [this]; rfl)
    · have : D = arrowLeft := ArrowDiagram.ext_word h
      exact Submodule.subset_span (by rw [this, ← of_arrowRight]; rfl)
  · rintro _ rfl
    exact of_mem_degreePart arrowRight

/-! ### The part of degree two -/

/-- Every diagram with two arrows is equal, in the space of arrow diagrams, to two arrows
side by side or to two crossed arrows whose heads lie between their tails. -/
theorem of_eq_of_degree_eq_two {D : ArrowDiagram} (h : D.degree = 2) :
    of D = of twoRight ∨ of D = of headPairSwapped := by
  have h1 : of parallel = of twoRight := of_parallel_eq
  have h2 : of nested = of twoRight := of_parallel.symm.trans h1
  have h4 : of ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ = of twoRight :=
    of_eq_sq_of_mem_wheelTwo.2.2
  have h5 : of headPair = of twoRight := (of_eq_of_riPair (D := twoRight) (by decide)).symm
  have h7 : of ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩ = of twoRight :=
    (of_eq_of_riPair (D := twoRight) (by decide)).symm
  have h8 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ = of twoRight :=
    of_eq_sq_of_mem_wheelTwo.2.1
  have h9 : of ⟨[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1], by decide⟩ = of twoRight :=
    (of_eq_of_riPair (D := ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩)
      (by decide)).symm.trans h7
  have h10 : of ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩ = of twoRight :=
    of_eq_sq_of_mem_wheelTwo.1
  have h12 : of ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩ = of twoRight :=
    (of_eq_of_riPair (D := ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩)
      (by decide)).symm.trans h10
  have h11 : of ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩ = of twoRight :=
    (of_eq_of_tcPair (D := ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩)
      (by decide)).symm.trans h12
  have hp := ArrowDiagram.word_perm D
  rw [h] at hp
  have key : ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (ℕ ⊕ ℕ)).permutations',
      IsArrowWord w → ArrowDiagram.ofWord w ∈ ([parallel, nested, twoRight,
        ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩, headPair, headPairSwapped,
        ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩,
        ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩,
        ⟨[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1], by decide⟩,
        ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩,
        ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩,
        ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩] : List ArrowDiagram) := by
    decide
  have hD := key D.word (mem_permutations'.2 hp) D.isArrowWord
  rw [ArrowDiagram.ofWord_word] at hD
  simp only [mem_cons, not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inl rfl
  · exact Or.inl h4
  · exact Or.inl h5
  · exact Or.inr rfl
  · exact Or.inl h7
  · exact Or.inl h8
  · exact Or.inl h9
  · exact Or.inl h10
  · exact Or.inl h11
  · exact Or.inl h12

/-- The part of degree two is spanned by two classes: two arrows side by side, and two
crossed arrows whose heads lie between their tails. -/
theorem degreePart_two :
    degreePart 2 = Submodule.span ℚ {of twoRight, of headPairSwapped} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rcases of_eq_of_degree_eq_two hD with h | h <;> rw [h] <;>
      exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl)
    · exact of_mem_degreePart twoRight
    · exact of_mem_degreePart headPairSwapped

/-- The two classes that span the part of degree two are linearly independent. -/
theorem linearIndependent_degreeTwo :
    LinearIndependent ℚ ![of twoRight, of headPairSwapped] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg crossCoeff h
  have h2 := congrArg augmentation h
  rw [map_add, map_smul, map_smul, crossCoeff_of, crossCoeff_of, if_neg (by decide),
    if_pos (by decide), map_zero] at h1
  rw [map_add, map_smul, map_smul, augmentation_of, augmentation_of, map_zero] at h2
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h1 h2
  exact ⟨by rw [h1, add_zero] at h2; exact h2, h1⟩

/-- The part of degree two has dimension two. -/
theorem finrank_degreePart_two : Module.finrank ℚ (degreePart 2) = 2 := by
  have h : ({of twoRight, of headPairSwapped} : Set ArrowSpace) =
      Set.range ![of twoRight, of headPairSwapped] := by
    simp [Set.pair_comm]
  rw [degreePart_two, h, finrank_span_eq_card linearIndependent_degreeTwo, Fintype.card_fin]

/-- Heads do not commute: exchanging two consecutive heads changes the class of a diagram. -/
theorem of_headPair_ne_of_headPairSwapped : of headPair ≠ of headPairSwapped := by
  intro h
  have := congrArg crossCoeff h
  rw [crossCoeff_of, crossCoeff_of, if_neg (by decide), if_pos (by decide)] at this
  exact zero_ne_one this

/-! ### The graded completion -/

/-- An element of the graded completion is determined by its terms. -/
theorem completion_ext {x y : Completion} (h : ∀ m, x m = y m) : x = y :=
  funext h

/-- Every sequence of terms, one in each degree, is the sequence of terms of an element of
the graded completion; no finiteness is asked for. -/
theorem exists_completion_eq (t : (m : ℕ) → degreePart m) :
    ∃ x : Completion, ∀ m, (x m : ArrowSpace) = t m :=
  ⟨t, fun _ => rfl⟩

/-- The terms of a sum are the sums of the terms. -/
theorem completion_add_apply (x y : Completion) (m : ℕ) :
    ((x + y) m : ArrowSpace) = (x m : ArrowSpace) + (y m : ArrowSpace) :=
  rfl

/-- The term of degree `m` of an element of the graded completion has degree `m`. -/
theorem completion_apply_mem (x : Completion) (m : ℕ) : (x m : ArrowSpace) ∈ degreePart m :=
  (x m).2

/-- An element of the graded completion whose terms in degrees `0` and `2` differ: the empty
diagram in degree `0` and zero in every other degree. -/
theorem exists_completion_two_ne_zero :
    ∃ x : Completion, (x 2 : ArrowSpace) ≠ (x 0 : ArrowSpace) := by
  refine ⟨fun m => if h : m = 0 then ⟨of empty, h ▸ of_mem_degreePart empty⟩ else 0, ?_⟩
  simp only [OfNat.ofNat_ne_zero, dite_false, dite_true, ZeroMemClass.coe_zero]
  exact (of_ne_zero empty).symm

/-- The diagram with `m` arrows side by side. -/
def kinks (m : ℕ) : ArrowDiagram :=
  ArrowDiagram.ofWord ((List.range m).flatMap fun i => [Sum.inl i, Sum.inr i])

theorem degree_kinks (m : ℕ) : (kinks m).degree = m := by
  have ht : tails ((List.range m).flatMap fun i => [(Sum.inl i : ℕ ⊕ ℕ), Sum.inr i]) =
      List.range m := by
    rw [tails_flatMap]
    exact List.flatMap_singleton' _
  have hh : heads ((List.range m).flatMap fun i => [(Sum.inl i : ℕ ⊕ ℕ), Sum.inr i]) =
      List.range m := by
    rw [heads_flatMap]
    exact List.flatMap_singleton' _
  rw [kinks, ArrowDiagram.degree_ofWord ⟨by rw [ht]; exact List.nodup_range, by rw [ht, hh]⟩,
    ht, List.length_range]

/-- The graded completion is uncountable, whereas the space of arrow diagrams is spanned by
countably many diagrams: the completion holds all infinite sums, one term in each degree. -/
theorem uncountable_completion : Uncountable Completion := by
  have hk : ∀ m, of (kinks m) ∈ degreePart m := fun m => by
    have h := of_mem_degreePart (kinks m)
    rwa [degree_kinks] at h
  let g : (ℕ → Bool) → Completion := fun f m => if f m then ⟨of (kinks m), hk m⟩ else 0
  have hg : Function.Injective g := by
    intro f f' h
    funext m
    have hm : (g f m : ArrowSpace) = (g f' m : ArrowSpace) := by rw [h]
    simp only [g] at hm
    rcases hf : f m <;> rcases hf' : f' m <;> simp only [hf, hf'] at hm ⊢
    · exact absurd hm.symm (of_ne_zero _)
    · exact absurd hm (of_ne_zero _)
  refine ⟨fun hc => ?_⟩
  have : Countable (ℕ → Bool) := hg.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he fun m => !e m m
  have := congrFun hn n
  simp at this

/-- The exponential of the arrow is an element of the graded completion: its term of degree
`m` is the diagram `kinks m` of `m` arrows side by side, the `m`-th power of the arrow,
divided by `m!`, and no term vanishes. -/
theorem exists_completion_exp_arrow :
    ∃ x : Completion, ∀ m : ℕ,
      (x m : ArrowSpace) = (m.factorial : ℚ)⁻¹ • of (kinks m) ∧ (x m : ArrowSpace) ≠ 0 := by
  have hk : ∀ m, of (kinks m) ∈ degreePart m := fun m => by
    have h := of_mem_degreePart (kinks m)
    rwa [degree_kinks] at h
  refine ⟨fun m => ⟨(m.factorial : ℚ)⁻¹ • of (kinks m), Submodule.smul_mem _ _ (hk m)⟩,
    fun m => ⟨rfl, ?_⟩⟩
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))) (of_ne_zero _)

/-- The part of degree `m` of a formal combination of diagrams, in the space of arrow
diagrams: the diagrams with `m` arrows are kept, the others are dropped. -/
noncomputable def part (m : ℕ) : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ArrowSpace :=
  Finsupp.linearCombination ℚ fun D : ArrowDiagram => if D.degree = m then of D else 0

theorem part_single (m : ℕ) (D : ArrowDiagram) (c : ℚ) :
    part m (Finsupp.single D c) = if D.degree = m then c • of D else 0 := by
  simp [part, Finsupp.linearCombination_single]

/-- The relations are homogeneous: the part of degree `m` of a relation vanishes in the space
of arrow diagrams. -/
theorem part_eq_zero_of_mem (m : ℕ) {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    part m r = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · have hd : D'.degree = D.degree := h.elim degree_eq_of_tcPair degree_eq_of_riPair
    have he : of D = of D' := h.elim of_eq_of_tcPair of_eq_of_riPair
    rw [map_sub, part_single, part_single, hd, he, sub_self]
  · have hd := degree_sixTerms h
    have hs := sum_sixTerms_eq_zero h
    simp only [sixTerms, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    simp only [sixTerms, map_cons, map_nil, sum_cons, sum_nil, map_add, map_zero,
      part_single] at hs ⊢
    have e : ∀ E : ArrowDiagram, E.degree + 1 = D.degree → (E.degree = m ↔ D.degree = m + 1) :=
      fun E hE => by omega
    simp only [e _ d1, e _ d2, e _ d3, e _ d4, e _ d5, e _ d6]
    split_ifs
    · exact hs
    · simp

/-- The part of degree `m` of an element of the space of arrow diagrams. -/
noncomputable def degreeTerm (m : ℕ) : ArrowSpace →ₗ[ℚ] ArrowSpace :=
  (Submodule.span ℚ arrowRelations).liftQ (part m)
    (Submodule.span_le.2 fun _ hr => part_eq_zero_of_mem m hr)

theorem degreeTerm_of (m : ℕ) (D : ArrowDiagram) :
    degreeTerm m (of D) = if D.degree = m then of D else 0 := by
  have h := part_single m D 1
  rw [one_smul] at h
  exact h

theorem degreeTerm_mem (m : ℕ) (x : ArrowSpace) : degreeTerm m x ∈ degreePart m := by
  have hx : x ∈ Submodule.span ℚ (Set.range of) := span_range_of ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [degreeTerm_of]
    split_ifs with h
    · exact h ▸ of_mem_degreePart D
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- An element of the space of arrow diagrams is the sum of its parts, of which only
finitely many are not zero. -/
theorem exists_sum_degreeTerm (x : ArrowSpace) :
    ∃ N, ∀ M, N ≤ M → ∑ m ∈ Finset.range M, degreeTerm m x = x := by
  have hx : x ∈ Submodule.span ℚ (Set.range of) := span_range_of ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    refine ⟨D.degree + 1, fun M hM => ?_⟩
    simp only [degreeTerm_of]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
  | zero => exact ⟨0, fun M _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun M hM => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hN M (le_trans (le_max_left _ _) hM), hN' M (le_trans (le_max_right _ _) hM)]
  | smul c x _ hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun M hM => ?_⟩
    simp only [map_smul, ← Finset.smul_sum]
    rw [hN M hM]

/-- The space of arrow diagrams lies in its graded completion: there is an injective linear
map from the space to the completion that sends a diagram with `m` arrows to the element
whose term of degree `m` is the diagram and whose other terms vanish. -/
theorem exists_injective_linearMap_completion :
    ∃ ι : ArrowSpace →ₗ[ℚ] Completion, Function.Injective ι ∧
      ∀ (D : ArrowDiagram) (m : ℕ),
        (ι (of D) m : ArrowSpace) = if D.degree = m then of D else 0 := by
  let ι : ArrowSpace →ₗ[ℚ] Completion :=
    { toFun := fun x m => ⟨degreeTerm m x, degreeTerm_mem m x⟩
      map_add' := fun x y => funext fun m => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => funext fun m => Subtype.ext (map_smul _ c x) }
  refine ⟨ι, (injective_iff_map_eq_zero ι).2 fun x hx => ?_, fun D m => degreeTerm_of m D⟩
  obtain ⟨N, hN⟩ := exists_sum_degreeTerm x
  rw [← hN N le_rfl]
  refine Finset.sum_eq_zero fun m _ => ?_
  exact congrArg (fun y : Completion => (y m : ArrowSpace)) hx

/-- The graded completion is strictly larger than the space of arrow diagrams: a linear map
from the space to the completion that sends every diagram to itself, placed in its degree,
is not surjective. An element of the space has only finitely many non-zero parts, while the
sum of the diagrams `kinks m` over all `m` has a non-zero term in each degree. -/
theorem not_surjective_linearMap_completion (ι : ArrowSpace →ₗ[ℚ] Completion)
    (h : ∀ (D : ArrowDiagram) (m : ℕ),
      (ι (of D) m : ArrowSpace) = if D.degree = m then of D else 0) :
    ¬ Function.Surjective ι := by
  have hk : ∀ m, of (kinks m) ∈ degreePart m := fun m => by
    have h := of_mem_degreePart (kinks m)
    rwa [degree_kinks] at h
  have hfin : ∀ x : ArrowSpace, ∃ N, ∀ M, N ≤ M → (ι x M : ArrowSpace) = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range of) := span_range_of ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, rfl⟩ := hx
      exact ⟨D.degree + 1, fun M hM => by rw [h, if_neg (by omega)]⟩
    | zero => exact ⟨0, fun M _ => by rw [map_zero]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hy
      refine ⟨max N N', fun M hM => ?_⟩
      rw [map_add, completion_add_apply, hN M (le_trans (le_max_left _ _) hM),
        hN' M (le_trans (le_max_right _ _) hM), add_zero]
    | smul c x _ hx =>
      obtain ⟨N, hN⟩ := hx
      refine ⟨N, fun M hM => ?_⟩
      rw [map_smul]
      change c • (ι x M : ArrowSpace) = 0
      rw [hN M hM, smul_zero]
  intro hs
  obtain ⟨x, hx⟩ := hs fun m => ⟨of (kinks m), hk m⟩
  obtain ⟨N, hN⟩ := hfin x
  have := hN N le_rfl
  rw [hx] at this
  exact of_ne_zero _ this

/-- On the part of degree `m` the projection to degree `n` is the identity for `n = m` and
zero otherwise. -/
theorem degreeTerm_of_mem {m : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart m) (n : ℕ) :
    degreeTerm n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degreeTerm_of, hD]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs <;> simp
  | smul c x _ hx =>
    rw [map_smul, hx]
    split_ifs <;> simp

/-- The parts of different degrees are independent: the space of arrow diagrams is the direct
sum of its parts, so the terms of an element of the graded completion in different degrees
do not interfere. -/
theorem iSupIndep_degreePart : iSupIndep degreePart := by
  intro m
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : degreeTerm m x = x := by rw [degreeTerm_of_mem hx, if_pos rfl]
  have hle : (⨆ j, ⨆ (_ : j ≠ m), degreePart j) ≤ LinearMap.ker (degreeTerm m) :=
    iSup_le fun j => iSup_le fun hj z hz => by
      rw [LinearMap.mem_ker, degreeTerm_of_mem hz, if_neg hj]
  have h2 : degreeTerm m x = 0 := LinearMap.mem_ker.1 (hle hx')
  rw [← h1, h2]

/-- An element of the graded completion is the same thing as the sequence of its terms: every
sequence of terms, one in each degree, belongs to exactly one element. -/
theorem existsUnique_completion (t : (m : ℕ) → degreePart m) :
    ∃! x : Completion, ∀ m, (x m : ArrowSpace) = t m :=
  ⟨t, fun _ => rfl, fun _ hx => funext fun m => Subtype.ext (hx m)⟩

/-- The terms of an element of the graded completion in two different degrees are linearly
independent in the space of arrow diagrams as soon as they are not zero; so are, for example,
the arrow and half the diagram of two arrows side by side, the terms of degrees `1` and `2`
of the exponential of the arrow. -/
theorem linearIndependent_completion_apply (x : Completion) {m n : ℕ} (h : m ≠ n)
    (hm : (x m : ArrowSpace) ≠ 0) (hn : (x n : ArrowSpace) ≠ 0) :
    LinearIndependent ℚ ![(x m : ArrowSpace), (x n : ArrowSpace)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (degreeTerm m) hab
  have h2 := congrArg (degreeTerm n) hab
  rw [map_add, map_smul, map_smul, degreeTerm_of_mem (x m).2, degreeTerm_of_mem (x n).2,
    if_pos rfl, if_neg (Ne.symm h), smul_zero, add_zero, map_zero] at h1
  rw [map_add, map_smul, map_smul, degreeTerm_of_mem (x m).2, degreeTerm_of_mem (x n).2,
    if_neg h, if_pos rfl, smul_zero, zero_add, map_zero] at h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right hm, (smul_eq_zero.1 h2).resolve_right hn⟩

/-- The algebra `𝒜ˢʷ(↑₁)` of arrow diagrams on one vertical strand, `WFoamB.ArrowAlgebra ℚ 1`
(formal combinations of diagrams modulo TC, 4T and RI), and the space of arrow diagrams on a
long line (modulo TC, 6T and RI) are the same: there is a linear bijection from the first to
the second that sends the class of a diagram on the strand to the class of the arrow diagram
of the word read along the strand, whose inverse sends the class of an arrow diagram to the
class of the diagram on the strand with the same word, and that carries products to
juxtaposition products and the part of degree `d` onto the part of degree `d`. -/
theorem exists_linearEquiv_arrowAlgebra_one :
    ∃ φ : WFoamB.ArrowAlgebra ℚ 1 ≃ₗ[ℚ] ArrowSpace,
      (∀ D : WFoamB.StrandDiagram 1, φ (WFoamB.ArrowAlgebra.of ℚ D) =
        of (ArrowDiagram.ofWord (D.1 0))) ∧
      (∀ D : ArrowDiagram, φ.symm (of D) =
        WFoamB.ArrowAlgebra.of ℚ (WFoamB.StrandDiagram.ofWord fun _ => D.word)) ∧
      (∀ x y, φ (x * y) = mul (φ x) (φ y)) ∧
      ∀ d x, x ∈ WFoamB.ArrowAlgebra.degreePart ℚ 1 d ↔ φ x ∈ degreePart d :=
  WFoamB.ArrowAlgebra.exists_linearEquiv_arrowSpace

/-! ### The graded algebra of arrow diagrams and `GradedCompletion` -/

/-- The juxtaposition product makes the space of arrow diagrams a graded algebra: the product
of elements of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_degreePart {i j : ℕ} {x y : ArrowSpace} (hx : x ∈ degreePart i)
    (hy : y ∈ degreePart j) : mul x y ∈ degreePart (i + j) :=
  ArrowSpace.mul_mem_degreePart hx hy

/-- The empty diagram is a two-sided unit for the juxtaposition product, which is
associative. -/
theorem mul_of_empty (x y z : ArrowSpace) :
    mul (of empty) x = x ∧ mul x (of empty) = x ∧ mul (mul x y) z = mul x (mul y z) :=
  ⟨one_mul x, mul_one x, mul_assoc x y z⟩

/-- The graded completion of the space of arrow diagrams is the graded completion
`GradedCompletion` of the algebra of arrow diagrams under the juxtaposition product, graded
by the number of arrows: a linear bijection between the two keeps the term of every degree
and carries the product of power series to the sum, over `i + j = m`, of the juxtaposition
products of the terms of degrees `i` and `j`. -/
theorem exists_linearEquiv_gradedCompletion :
    ∃ e : GradedCompletion degreePart ≃ₗ[ℚ] Completion,
      (∀ (x : GradedCompletion degreePart) (m : ℕ),
        (e x m : ArrowSpace) = GradedCompletion.component degreePart m x) ∧
      ∀ (x y : GradedCompletion degreePart) (m : ℕ),
        (e (x * y) m : ArrowSpace) =
          ∑ p ∈ Finset.antidiagonal m, mul (e x p.1 : ArrowSpace) (e y p.2 : ArrowSpace) :=
  ⟨Completion.gradedEquiv, Completion.coe_gradedEquiv_apply,
    Completion.coe_gradedEquiv_mul_apply⟩

end WKnot.ArrowSpace.Sanity
