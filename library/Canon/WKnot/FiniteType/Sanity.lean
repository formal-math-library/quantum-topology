import Canon.WKnot.FiniteType
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.DegreeTwo
import Canon.Lemmas.WKnot.Expansion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Tests for finite type invariants of long w-knots

Resolutions of diagrams with semi-virtual kinks, the arrow diagrams under singular diagrams,
the first steps of the Vassiliev filtration (the first is the kernel of the augmentation) and
consequences of the universality condition for expansions: the value on a diagram starts with
the empty arrow diagram, the terms of degree at most `m` vanish on the step `m + 1` of the
filtration, and every weight system is integrated.  An expansion is built: the exponential
expansion, which replaces every arrow of a Gauss diagram by the exponential of its sign times
the arrow; its first terms on the unknot and on the two kinks are computed.
-/

namespace WKnot.SingularDiagram.Sanity

open Finset

/-- The diagram without crossings. -/
def unknot : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink. -/
def posKink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A negative kink. -/
def negKink : LongGaussDiagram := ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩

/-- Two positive kinks, one after the other. -/
def twoKinks : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, 1), Sum.inr (1, 1)], by decide⟩

/-- The long trefoil: three positive crossings, met alternately over and under. -/
def trefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
    Sum.inr (1, 1)], by decide⟩

/-- A diagram without semi-virtual crossings. -/
def ofDiagram (G : LongGaussDiagram) : SingularDiagram := ⟨G, ∅, empty_subset _⟩

/-- The positive kink, made semi-virtual. -/
def posSemiKink : SingularDiagram := ⟨posKink, {0}, by decide⟩

/-- The negative kink, made semi-virtual. -/
def negSemiKink : SingularDiagram := ⟨negKink, {0}, by decide⟩

/-- Two positive kinks, both semi-virtual. -/
def twoSemiKinks : SingularDiagram := ⟨twoKinks, {0, 1}, by decide⟩

/-- The trefoil with its middle crossing semi-virtual and the two others real. -/
def trefoilOne : SingularDiagram := ⟨trefoil, {1}, by decide⟩

/-- The trefoil with its first and last crossings semi-virtual and the middle one real. -/
def trefoilTwo : SingularDiagram := ⟨trefoil, {0, 2}, by decide⟩

/-- The trefoil with its three crossings semi-virtual. -/
def trefoilThree : SingularDiagram := ⟨trefoil, {0, 1, 2}, by decide⟩

/-- Two positive semi-virtual crossings whose under passages both lie between the two over
passages, each strand passing over the other. -/
def crossedPair : SingularDiagram :=
  ⟨⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩, {0, 1},
    by decide⟩

/-- The augmentation of the formal span of long w-knots: the sum of the coefficients. -/
noncomputable def total : (LongWKnot →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ : LongWKnot => (1 : ℚ)

theorem total_single (K : LongWKnot) (c : ℚ) : total (Finsupp.single K c) = c := by
  simp [total, Finsupp.linearCombination_single]

/-! ### Singular diagrams -/

/-- A singular diagram has at most as many semi-virtual crossings as crossings. -/
theorem card_semivirtual_le (K : SingularDiagram) :
    K.semivirtual.card ≤ K.diagram.crossings := by
  simpa using card_le_card K.subset

/-- A kink has one crossing, so it cannot have two semi-virtual crossings. -/
theorem semivirtual_posKink (K : SingularDiagram) (h : K.diagram = posKink) :
    K.semivirtual = ∅ ∨ K.semivirtual = {0} := by
  have hs := K.subset
  rw [h] at hs
  have : K.semivirtual ⊆ {0} := hs
  rcases subset_singleton_iff.1 this with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

/-! ### Resolutions -/

/-- A diagram without semi-virtual crossings is its own resolution. -/
theorem resolution_ofDiagram (G : LongGaussDiagram) :
    (ofDiagram G).resolution = Finsupp.single (LongWKnot.mk G) 1 := by
  simp [resolution, ofDiagram, LongGaussDiagram.erase_empty]

/-- One semi-virtual crossing: the diagram minus the diagram with that crossing made
virtual, times the sign of the crossing. -/
theorem resolution_singleton (G : LongGaussDiagram) (i : ℕ) (h : {i} ⊆ range G.crossings) :
    (⟨G, {i}, h⟩ : SingularDiagram).resolution =
      (G.sign i : ℚ) • (Finsupp.single (LongWKnot.mk G) 1 -
        Finsupp.single (LongWKnot.mk (G.erase {i})) 1) := by
  have hi : ({i} : Finset ℕ) = insert i ∅ := rfl
  simp only [resolution]
  rw [hi, sum_powerset_insert (notMem_empty i)]
  simp only [powerset_empty, sum_singleton, prod_empty, sdiff_empty, insert_empty_eq,
    prod_singleton, one_mul, mul_one, sdiff_self, bot_eq_empty, LongGaussDiagram.erase_empty]
  rw [smul_sub, neg_smul]
  abel

/-- A positive semi-virtual crossing is the positive crossing minus the virtual crossing. -/
theorem resolution_posSemiKink :
    posSemiKink.resolution =
      Finsupp.single (LongWKnot.mk posKink) 1 - Finsupp.single (LongWKnot.mk unknot) 1 := by
  have h1 : posKink.sign 0 = 1 := by decide
  have h2 : posKink.erase {0} = unknot := by decide
  rw [posSemiKink, resolution_singleton, h1, h2]
  simp

/-- A negative semi-virtual crossing is the virtual crossing minus the negative crossing. -/
theorem resolution_negSemiKink :
    negSemiKink.resolution =
      Finsupp.single (LongWKnot.mk unknot) 1 - Finsupp.single (LongWKnot.mk negKink) 1 := by
  have h1 : negKink.sign 0 = -1 := by decide
  have h2 : negKink.erase {0} = unknot := by decide
  rw [negSemiKink, resolution_singleton, h1, h2]
  simp

/-- A real crossing next to a semi-virtual one stays in both terms of the resolution. -/
theorem resolution_trefoilOne :
    trefoilOne.resolution =
      Finsupp.single (LongWKnot.mk trefoil) 1 -
        Finsupp.single (LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1),
          Sum.inl (1, 1)], by decide⟩) 1 := by
  have h1 : trefoil.sign 1 = 1 := by decide
  have h2 : trefoil.erase {1} =
      ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩ := by
    decide
  rw [trefoilOne, resolution_singleton, h1, h2]
  simp

/-- Two semi-virtual crossings give an alternating sum of four diagrams. -/
theorem resolution_twoSemiKinks :
    twoSemiKinks.resolution =
      Finsupp.single (LongWKnot.mk twoKinks) 1 - (2 : ℚ) • Finsupp.single (LongWKnot.mk posKink) 1 +
        Finsupp.single (LongWKnot.mk unknot) 1 := by
  have h0 : twoKinks.sign 0 = 1 := by decide
  have h1 : twoKinks.sign 1 = 1 := by decide
  have e0 : twoKinks.erase {0} = posKink := by decide
  have e1 : twoKinks.erase {1} = posKink := by decide
  have e01 : twoKinks.erase {0, 1} = unknot := by decide
  have hp : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have d1 : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
  have d2 : ({0, 1} : Finset ℕ) \ {1} = {0} := by decide
  simp only [resolution, twoSemiKinks]
  rw [hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [prod_empty, sdiff_empty, d1, d2, sdiff_self, bot_eq_empty, prod_singleton,
    prod_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), h0, h1, e0, e1, e01,
    LongGaussDiagram.erase_empty]
  rw [two_smul]
  simp only [Int.cast_one, mul_one, mul_neg, neg_neg, one_smul, neg_smul]
  abel

/-- The coefficients of the resolution of a diagram with a semi-virtual crossing add up to
zero. -/
theorem total_resolution (K : SingularDiagram) :
    total K.resolution = if K.semivirtual = ∅ then 1 else 0 := by
  unfold resolution
  rw [map_sum]
  simp only [map_smul, total_single, smul_eq_mul, mul_one]
  rw [← prod_add]
  simp only [add_neg_cancel, prod_const, zero_pow_eq, card_eq_zero]

/-! ### Underlying arrow diagrams -/

/-- Without semi-virtual crossings the underlying arrow diagram is empty. -/
theorem arrowDiagram_ofDiagram (G : LongGaussDiagram) :
    (ofDiagram G).arrowDiagram = ⟨[], by decide⟩ := by
  simp [arrowDiagram, ofDiagram]
  decide

/-- A positive semi-virtual kink has the single arrow, tail first, under it. -/
theorem arrowDiagram_posSemiKink :
    posSemiKink.arrowDiagram = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide

/-- The sign of a semi-virtual crossing is forgotten. -/
theorem arrowDiagram_negSemiKink :
    negSemiKink.arrowDiagram = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide

/-- The real crossings are forgotten and the remaining arrows renumbered. -/
theorem arrowDiagram_trefoilOne :
    trefoilOne.arrowDiagram = ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide

/-- The arrows run from the over passage to the under passage, in the order of the
skeleton. -/
theorem arrowDiagram_trefoilTwo :
    trefoilTwo.arrowDiagram = ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩ := by
  decide

/-- Turning every arrow round gives another diagram. -/
theorem arrowDiagram_trefoilTwo_ne :
    trefoilTwo.arrowDiagram ≠ ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩ := by
  decide

/-- Three semi-virtual crossings: the underlying arrow diagram is the Gauss diagram of the
trefoil with the signs forgotten, three arrows from the over passages to the under
passages. -/
theorem arrowDiagram_trefoilThree :
    trefoilThree.arrowDiagram =
      ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ := by
  decide

/-- The underlying arrow diagram has one arrow for each semi-virtual crossing. -/
theorem degree_arrowDiagram (K : SingularDiagram) :
    K.arrowDiagram.degree = K.semivirtual.card := by
  have h : K.arrowDiagram = ArrowDiagram.ofWord
      ((K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual)).map
        (Sum.map Prod.fst Prod.fst)) := rfl
  rw [h, ArrowDiagram.degree_ofWord (K.diagram.valid_filter_map_fst K.semivirtual),
    K.diagram.length_tails_filter_map_fst K.subset]

theorem symbol_ofDiagram (G : LongGaussDiagram) :
    (ofDiagram G).symbol = ArrowSpace.of ⟨[], by decide⟩ := by
  rw [symbol, arrowDiagram_ofDiagram]

theorem symbol_posSemiKink :
    posSemiKink.symbol = ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  rw [symbol, arrowDiagram_posSemiKink]

theorem symbol_negSemiKink : negSemiKink.symbol = posSemiKink.symbol := by
  rw [symbol, symbol, arrowDiagram_posSemiKink, arrowDiagram_negSemiKink]

/-- Both crossings semi-virtual: the two arrows run from the over passages to the under
passages. -/
theorem symbol_crossedPair :
    crossedPair.symbol =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩ :=
  congrArg ArrowSpace.of (by decide)

/-- The direction of the arrows matters: the class of the diagram in which both arrows are
turned round, running from the under passages to the over passages, is another element of the
space of arrow diagrams. The coefficient of the crossed diagram tells them apart. -/
theorem symbol_crossedPair_ne :
    crossedPair.symbol ≠
      ArrowSpace.of ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩ := by
  intro h
  have h1 := congrArg ArrowSpace.crossCoeff h
  rw [symbol_crossedPair, ArrowSpace.crossCoeff_of, ArrowSpace.crossCoeff_of, if_pos (by decide),
    if_neg (by decide)] at h1
  exact one_ne_zero h1

/-- The underlying arrow diagram of a diagram with `m` semi-virtual crossings has degree
`m`. -/
theorem symbol_mem_degreePart (K : SingularDiagram) :
    K.symbol ∈ ArrowSpace.degreePart K.semivirtual.card := by
  rw [symbol, ArrowSpace.of_mem_degreePart_iff, degree_arrowDiagram]

/-- The arrow diagram under the trefoil with three semi-virtual crossings, in the space of
arrow diagrams: it has degree three. -/
theorem symbol_trefoilThree :
    trefoilThree.symbol =
        ArrowSpace.of
          ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ ∧
      trefoilThree.symbol ∈ ArrowSpace.degreePart 3 :=
  ⟨congrArg ArrowSpace.of arrowDiagram_trefoilThree, symbol_mem_degreePart trefoilThree⟩

theorem symbol_ne_zero (K : SingularDiagram) : K.symbol ≠ 0 :=
  ArrowSpace.of_ne_zero _

/-! ### The Vassiliev filtration -/

theorem resolution_mem_vassilievFiltration (K : SingularDiagram) :
    K.resolution ∈ vassilievFiltration K.semivirtual.card :=
  Submodule.subset_span ⟨K, le_rfl, rfl⟩

/-- A linear functional vanishes on the step `m + 1` of the filtration exactly when it
vanishes on the resolutions of all singular diagrams with more than `m` semi-virtual
crossings: these functionals are the invariants of type `m`. -/
theorem forall_mem_vassilievFiltration_succ_iff (m : ℕ) (V : (LongWKnot →₀ ℚ) →ₗ[ℚ] ℚ) :
    (∀ x ∈ vassilievFiltration (m + 1), V x = 0) ↔
      ∀ K : SingularDiagram, m < K.semivirtual.card → V K.resolution = 0 := by
  refine ⟨fun h K hK => h _ (Submodule.subset_span ⟨K, hK, rfl⟩), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, hK, rfl⟩ := hx
    exact h K hK
  | zero => exact map_zero V
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The filtration is decreasing. -/
theorem vassilievFiltration_antitone : Antitone vassilievFiltration := fun _ _ h =>
  Submodule.span_mono fun _ ⟨K, hK, hx⟩ => ⟨K, h.trans hK, hx⟩

/-- The filtration starts with the whole formal span of long w-knots. -/
theorem vassilievFiltration_zero : vassilievFiltration 0 = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single K c =>
    obtain ⟨G, rfl⟩ := K.exists_mk_eq
    have h : Finsupp.single (LongWKnot.mk G) c = c • (ofDiagram G).resolution := by
      rw [resolution_ofDiagram]; simp
    rw [h]
    exact Submodule.smul_mem _ _ (resolution_mem_vassilievFiltration (ofDiagram G))

/-- The augmentation vanishes on the first step of the filtration. -/
theorem vassilievFiltration_one_le_ker : vassilievFiltration 1 ≤ LinearMap.ker total := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨K, hK, rfl⟩
  have hne : K.semivirtual ≠ ∅ := by
    rintro h
    rw [h] at hK
    simp at hK
  simp [total_resolution, hne]

/-- The unknot does not lie in the first step of the filtration: the filtration is not
constant. -/
theorem single_unknot_notMem_vassilievFiltration_one :
    Finsupp.single (LongWKnot.mk unknot) (1 : ℚ) ∉ vassilievFiltration 1 := by
  intro h
  have := vassilievFiltration_one_le_ker h
  rw [LinearMap.mem_ker, total_single] at this
  exact one_ne_zero this

/-- The difference of the positive kink and the unknot lies in the first step. -/
theorem sub_mem_vassilievFiltration_one :
    Finsupp.single (LongWKnot.mk posKink) (1 : ℚ) - Finsupp.single (LongWKnot.mk unknot) 1 ∈
      vassilievFiltration 1 := by
  rw [← resolution_posSemiKink]
  exact resolution_mem_vassilievFiltration posSemiKink

/-- Making a crossing virtual lowers the number of crossings. -/
theorem crossings_erase_lt (G : LongGaussDiagram) {i : ℕ} (hi : i < G.crossings) :
    (G.erase {i}).crossings < G.crossings := by
  have hv := G.valid_word.filter fun a => decide (a.1 ∉ ({i} : Finset ℕ))
  rw [LongGaussDiagram.erase, LongGaussDiagram.crossings, LongGaussDiagram.word_ofWord_eq_map hv,
    tails_map, List.length_map,
    tails_filter_arrowOf fun a : ℕ × ℤˣ => decide (a.1 ∉ ({i} : Finset ℕ))]
  exact List.length_filter_lt_length_iff_exists.2 ⟨G.arrowAt i, G.arrowAt_mem hi, by
    simp [LongGaussDiagram.arrowAt]⟩

/-- The difference of a long w-knot and the unknot lies in the first step of the filtration:
every long w-knot is unknotted by making its crossings virtual one after the other. -/
theorem single_sub_unknot_mem (G : LongGaussDiagram) :
    Finsupp.single (LongWKnot.mk G) (1 : ℚ) - Finsupp.single (LongWKnot.mk unknot) 1 ∈
      vassilievFiltration 1 := by
  induction hn : G.crossings using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst hn
    rcases Nat.eq_zero_or_pos G.crossings with h0 | h0
    · have ht : tails G.word = [] := List.length_eq_zero_iff.1 h0
      have hh : heads G.word = [] := (ht ▸ G.isGaussWord.2 : (heads G.word).Perm []).eq_nil
      have hw := perm_tails_heads G.word
      rw [ht, hh] at hw
      rw [show G = unknot from LongGaussDiagram.ext_word hw.eq_nil, sub_self]
      exact Submodule.zero_mem _
    · have h1 := resolution_mem_vassilievFiltration ⟨G, {0}, by simpa using h0⟩
      rw [resolution_singleton, card_singleton] at h1
      have hs : (G.sign 0 : ℚ) ≠ 0 :=
        Int.cast_ne_zero.2 ((G.sign_fst (G.arrowAt_mem h0)).trans_ne (Units.ne_zero _))
      have h2 := Submodule.add_mem _ ((Submodule.smul_mem_iff _ hs).1 h1)
        (ih _ (crossings_erase_lt G h0) _ rfl)
      rwa [sub_add_sub_cancel] at h2

/-- The first step of the filtration is the augmentation ideal: a combination of long w-knots
lies in it exactly when its coefficients add up to zero. -/
theorem vassilievFiltration_one : vassilievFiltration 1 = LinearMap.ker total := by
  refine le_antisymm vassilievFiltration_one_le_ker fun x hx => ?_
  have h : ∀ y : LongWKnot →₀ ℚ, y - total y • Finsupp.single (LongWKnot.mk unknot) 1 ∈
      vassilievFiltration 1 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact Submodule.add_mem _ hf hg
    | single K c =>
      obtain ⟨G, rfl⟩ := K.exists_mk_eq
      rw [total_single, ← Finsupp.smul_single_one, ← smul_sub]
      exact Submodule.smul_mem _ c (single_sub_unknot_mem G)
  simpa [LinearMap.mem_ker.1 hx] using h x

/-- The step `m` of the filtration is spanned by the resolutions of the diagrams with exactly `m`
semi-virtual crossings. -/
theorem vassilievFiltration_eq_span_card_eq (m : ℕ) : vassilievFiltration m =
    Submodule.span ℚ {x | ∃ K : SingularDiagram, K.semivirtual.card = m ∧ x = K.resolution} := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono fun _ ⟨K, hK, hx⟩ => ⟨K, hK.ge, hx⟩)
  have key (M : Finset (ℕ × ℤˣ)) : ∀ x, Valid x → (∀ a ∈ M, a ∈ tails x) → m ≤ M.card →
      resW x M ∈ Submodule.span ℚ
        {x | ∃ K : SingularDiagram, K.semivirtual.card = m ∧ x = K.resolution} := by
    induction M using Finset.induction_on with
    | empty =>
      intro x hv hM hm
      obtain ⟨hsub, hcard, he⟩ := resW_eq_sum hv hM
      exact Submodule.subset_span ⟨⟨_, _, hsub⟩, hcard.trans (Nat.le_zero.1 hm).symm, he⟩
    | insert a M ha ih =>
      intro x hv hM hm
      rcases hm.lt_or_eq with hlt | rfl
      · rw [card_insert_of_notMem ha, Nat.lt_succ_iff] at hlt
        have hM' : ∀ b ∈ M, b ∈ tails x := fun b hb => hM b (mem_insert_of_mem hb)
        rw [resW_insert ha]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (ih x hv hM' hlt)
          (ih _ (hv.deleteArrow a) (fun b hb => ?_) hlt))
        rw [tails_deleteArrow]
        exact List.mem_filter.2 ⟨hM' b hb, by simpa using fun e : b = a => ha (e ▸ hb)⟩
      · obtain ⟨hsub, hcard, he⟩ := resW_eq_sum hv hM
        exact Submodule.subset_span ⟨⟨_, _, hsub⟩, hcard, he⟩
  rintro _ ⟨K, hK, rfl⟩
  rw [resolution, ← K.diagram.resW_arrowSet K.subset]
  refine key _ _ K.diagram.valid_word (fun a ha => (LongGaussDiagram.mem_arrowSet.1 ha).1) ?_
  rwa [K.diagram.arrowSet_eq_image K.subset,
    card_image_of_injective _ K.diagram.arrowAt_injective]

/-! ### Expansions -/

/-- An expansion sends every diagram to the empty arrow diagram plus terms of positive
degree. -/
theorem apply_single_zero_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) (G : LongGaussDiagram) :
    (Z (Finsupp.single (LongWKnot.mk G) 1) 0 : ArrowSpace) = ArrowSpace.of ⟨[], by decide⟩ := by
  have := (h (ofDiagram G)).2
  rwa [resolution_ofDiagram, symbol_ofDiagram] at this

/-- The zero map is not an expansion. -/
theorem not_isExpansion_zero : ¬ IsExpansion 0 := by
  intro h
  have := apply_single_zero_of_isExpansion h unknot
  exact ArrowSpace.of_ne_zero _ this.symm

/-- An expansion maps the step `m` of the filtration into degrees at least `m`. -/
theorem apply_eq_zero_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) {m k : ℕ} (hk : k < m) {x : LongWKnot →₀ ℚ}
    (hx : x ∈ vassilievFiltration m) : Z x k = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, hK, rfl⟩ := hx
    exact (h K).1 k (mem_range.2 (hk.trans_le hK))
  | zero => rw [map_zero]; rfl
  | add x y _ _ hx hy => rw [map_add, ArrowSpace.Completion.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, ArrowSpace.Completion.smul_apply, hx, smul_zero]

/-- The term of degree one of an expansion on a positive kink exceeds its term on the
unknot by the single arrow. -/
theorem apply_posKink_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) :
    (Z (Finsupp.single (LongWKnot.mk posKink) 1) 1 : ArrowSpace) -
        Z (Finsupp.single (LongWKnot.mk unknot) 1) 1 =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have := (h posSemiKink).2
  rw [resolution_posSemiKink, symbol_posSemiKink, map_sub] at this
  exact this

/-- Every weight system is integrated by an expansion: a functional `W` on the space of
arrow diagrams, applied to the term of degree `m` of an expansion, vanishes on diagrams with
more than `m` semi-virtual crossings and takes the value of `W` on the underlying arrow
diagram of a diagram with exactly `m` of them. -/
theorem weight_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) (W : ArrowSpace →ₗ[ℚ] ℚ) (m : ℕ) :
    (∀ x ∈ vassilievFiltration (m + 1), W (Z x m) = 0) ∧
      ∀ K : SingularDiagram, K.semivirtual.card = m → W (Z K.resolution m) = W K.symbol := by
  refine ⟨fun x hx => ?_, fun K hK => ?_⟩
  · rw [apply_eq_zero_of_isExpansion h (Nat.lt_succ_self m) hx]
    simp
  · subst hK
    rw [(h K).2]

/-! ### An expansion -/

/-- Expansions exist: the exponential expansion is one.  It replaces every arrow of sign `s` of
a Gauss diagram by the exponential of `s` times the arrow, a `k`-th power of an arrow being `k`
parallel arrows with the coefficient `1 / k!`; it does not change under the moves of long w-knot
diagrams, so it is defined on long w-knots, with values in the arrow diagrams modulo 6T, TC and
RI, and it satisfies the universality condition. -/
theorem expansionMap_isExpansion : IsExpansion expansionMap := by
  intro K
  have hv := K.diagram.valid_word
  have hres : K.resolution = resW K.diagram.word (K.diagram.arrowSet K.semivirtual) :=
    (K.diagram.resW_arrowSet K.subset).symm
  have hcard : (K.diagram.arrowSet K.semivirtual).card = K.semivirtual.card := by
    rw [K.diagram.arrowSet_eq_image K.subset,
      card_image_of_injective _ K.diagram.arrowAt_injective]
  have hM : ∀ a ∈ K.diagram.arrowSet K.semivirtual, a ∈ tails K.diagram.word :=
    fun a ha => (LongGaussDiagram.mem_arrowSet.1 ha).1
  have hsym : K.symbol = ArrowSpace.ofWord (K.diagram.word.filter fun l =>
      decide (arrowOf l ∈ K.diagram.arrowSet K.semivirtual)) := by
    have hf : (K.diagram.word.filter fun l =>
        decide (arrowOf l ∈ K.diagram.arrowSet K.semivirtual)) =
        K.diagram.word.filter fun l => decide ((arrowOf l).1 ∈ K.semivirtual) := by
      refine List.filter_congr fun l hl => ?_
      have : arrowOf l ∈ tails K.diagram.word := hv.mem_arrows_iff.1 (arrowOf_mem_arrows hl)
      simp [LongGaussDiagram.mem_arrowSet, this]
    have he : (Sum.elim (fun a => Sum.inl a.1) (fun a => Sum.inr a.1) :
        (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → ℕ ⊕ ℕ) = Sum.map Prod.fst Prod.fst := by
      funext l
      cases l <;> rfl
    rw [hf]
    unfold SingularDiagram.symbol SingularDiagram.arrowDiagram
    rw [he]
    refine ArrowSpace.ofWord_map Prod.fst
      (K.diagram.word.filter fun l => decide ((arrowOf l).1 ∈ K.semivirtual)) ?_
    intro a ha b hb hab
    have ha' := hv.mem_arrows_iff.1 (arrows_filter_subset _ _ ha)
    have hb' := hv.mem_arrows_iff.1 (arrows_filter_subset _ _ hb)
    exact K.diagram.fst_injOn_tails_word a ha' b hb' hab
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hres]
    exact expansionMap_resW_of_lt hv hM (by rw [hcard]; exact mem_range.1 hk)
  · rw [hres, ← hcard, expansionMap_resW_card hv hM, hsym]

/-- The resolution of a diagram with exactly `m` semi-virtual crossings is not in the step `m + 1`
of the filtration. -/
theorem resolution_notMem_vassilievFiltration_succ (K : SingularDiagram) :
    K.resolution ∉ vassilievFiltration (K.semivirtual.card + 1) := fun h =>
  symbol_ne_zero K ((expansionMap_isExpansion K).2.symm.trans
    (congrArg Subtype.val (apply_eq_zero_of_isExpansion expansionMap_isExpansion
      (Nat.lt_succ_self _) h)))

/-- The exponential expansion of the unknot is the empty arrow diagram: it has no terms of
positive degree. -/
theorem expansionMap_unknot (n : ℕ) :
    (expansionMap (Finsupp.single (LongWKnot.mk unknot) 1) n : ArrowSpace) =
      if n = 0 then ArrowSpace.of ⟨[], by decide⟩ else 0 := by
  rw [expansionMap_single_mk]
  unfold expansionTerm
  have h : (tails unknot.word).toFinset = ∅ := by decide
  rw [h, expSum_empty]
  split_ifs <;> rfl

/-- The term of degree one of the exponential expansion of the positive kink is the single
arrow. -/
theorem expansionMap_posKink_one :
    (expansionMap (Finsupp.single (LongWKnot.mk posKink) 1) 1 : ArrowSpace) =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  rw [expansionMap_single_mk]
  unfold expansionTerm
  have h : (tails posKink.word).toFinset = {((0 : ℕ), (1 : ℤˣ))} := by decide
  rw [h, expSum_singleton]
  have hw : posKink.word.flatMap
      (cableBlock fun x => if x = ((0 : ℕ), (1 : ℤˣ)) then 1 else 0) =
      [Sum.inl (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (1 : ℤˣ)), 0)] := by decide
  have hd : ArrowDiagram.ofWord
      [Sum.inl (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (1 : ℤˣ)), 0)] =
      ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide
  rw [hw, ArrowSpace.ofWord, hd]
  simp [sgn]

/-- The term of degree two of the exponential expansion of the positive kink is one half of the
diagram of two parallel arrows: the square of the arrow, divided by `2!`. -/
theorem expansionMap_posKink_two :
    (expansionMap (Finsupp.single (LongWKnot.mk posKink) 1) 2 : ArrowSpace) =
      (1 / 2 : ℚ) •
        ArrowSpace.of ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by
  rw [expansionMap_single_mk]
  unfold expansionTerm
  have h : (tails posKink.word).toFinset = {((0 : ℕ), (1 : ℤˣ))} := by decide
  rw [h, expSum_singleton]
  have hw : posKink.word.flatMap
      (cableBlock fun x => if x = ((0 : ℕ), (1 : ℤˣ)) then 2 else 0) =
      [Sum.inl (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inl (((0 : ℕ), (1 : ℤˣ)), 1),
        Sum.inr (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (1 : ℤˣ)), 1)] := by decide
  have hd : ArrowDiagram.ofWord
      [Sum.inl (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inl (((0 : ℕ), (1 : ℤˣ)), 1),
        Sum.inr (((0 : ℕ), (1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (1 : ℤˣ)), 1)] =
      ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩ := by decide
  rw [hw, ArrowSpace.ofWord, hd]
  simp [sgn]

/-- The term of degree one of the exponential expansion of the negative kink is minus the
single arrow: the sign of the crossing is the coefficient of its arrow. -/
theorem expansionMap_negKink_one :
    (expansionMap (Finsupp.single (LongWKnot.mk negKink) 1) 1 : ArrowSpace) =
      -ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  rw [expansionMap_single_mk]
  unfold expansionTerm
  have h : (tails negKink.word).toFinset = {((0 : ℕ), (-1 : ℤˣ))} := by decide
  rw [h, expSum_singleton]
  have hw : negKink.word.flatMap
      (cableBlock fun x => if x = ((0 : ℕ), (-1 : ℤˣ)) then 1 else 0) =
      [Sum.inl (((0 : ℕ), (-1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (-1 : ℤˣ)), 0)] := by decide
  have hd : ArrowDiagram.ofWord
      [Sum.inl (((0 : ℕ), (-1 : ℤˣ)), 0), Sum.inr (((0 : ℕ), (-1 : ℤˣ)), 0)] =
      ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by decide
  rw [hw, ArrowSpace.ofWord, hd]
  simp [sgn]

/-- The computed terms agree with the universality condition on the kink with a semi-virtual
crossing, the difference of the positive kink and the unknot: the term of degree one of the
exponential expansion there is the single arrow, its underlying arrow diagram. -/
theorem expansionMap_resolution_posSemiKink :
    (expansionMap posSemiKink.resolution 1 : ArrowSpace) = posSemiKink.symbol := by
  rw [resolution_posSemiKink, symbol_posSemiKink, map_sub]
  change (expansionMap (Finsupp.single (LongWKnot.mk posKink) 1) 1 : ArrowSpace) -
    (expansionMap (Finsupp.single (LongWKnot.mk unknot) 1) 1 : ArrowSpace) = _
  rw [expansionMap_posKink_one, expansionMap_unknot, if_neg one_ne_zero, sub_zero]

/-- The map on the graded completion that doubles every arrow: it multiplies the term of degree
`n` by `2 ^ n`. -/
noncomputable def doubleArrows : ArrowSpace.Completion →ₗ[ℚ] ArrowSpace.Completion where
  toFun y := fun n => (2 : ℚ) ^ n • y n
  map_add' y z := ArrowSpace.Completion.ext fun n => by
    rw [ArrowSpace.Completion.add_apply]
    change (2 : ℚ) ^ n • (y + z) n = (2 : ℚ) ^ n • y n + (2 : ℚ) ^ n • z n
    rw [ArrowSpace.Completion.add_apply, smul_add]
  map_smul' c y := ArrowSpace.Completion.ext fun n => by
    rw [RingHom.id_apply, ArrowSpace.Completion.smul_apply]
    change (2 : ℚ) ^ n • (c • y) n = c • (2 : ℚ) ^ n • y n
    rw [ArrowSpace.Completion.smul_apply, smul_comm]

/-- Doubling every arrow of the exponential expansion keeps the first half of the universality
condition, no terms below the number of semi-virtual crossings, but not the second: the lowest
term on the semi-virtual kink becomes twice the arrow.  So the rescaled map is not an
expansion. -/
theorem not_isExpansion_doubleArrows :
    (∀ K : SingularDiagram, ∀ k ∈ range K.semivirtual.card,
        (doubleArrows ∘ₗ expansionMap) K.resolution k = 0) ∧
      ¬ IsExpansion (doubleArrows ∘ₗ expansionMap) := by
  refine ⟨fun K k hk => ?_, fun h => ?_⟩
  · change (2 : ℚ) ^ k • expansionMap K.resolution k = 0
    rw [(expansionMap_isExpansion K).1 k hk, smul_zero]
  · have h1 := (h posSemiKink).2
    have h2 := (expansionMap_isExpansion posSemiKink).2
    have hc : posSemiKink.semivirtual.card = 1 := by decide
    rw [hc] at h1 h2
    have h3 : ((doubleArrows ∘ₗ expansionMap) posSemiKink.resolution 1 : ArrowSpace) =
        (2 : ℚ) ^ 1 • (expansionMap posSemiKink.resolution 1 : ArrowSpace) := rfl
    rw [h3, h2, symbol_posSemiKink] at h1
    have h4 : ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ = 0 := by
      have : (2 : ℚ) ^ 1 • ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ -
          ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ = 0 := sub_eq_zero.2 h1
      rwa [pow_one, two_smul, add_sub_cancel_right] at this
    exact ArrowSpace.of_ne_zero _ h4

/-! ### Consequences of the universality condition -/

/-- Two expansions have the same leading term on every step of the filtration: on the step `m`
their terms of degree `m` agree.  So the map that an expansion induces from the step `m` modulo
the step `m + 1` to the arrow diagrams of degree `m` does not depend on the expansion. -/
theorem apply_eq_apply_of_isExpansion {Z Z' : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) (h' : IsExpansion Z') {m : ℕ} {x : LongWKnot →₀ ℚ}
    (hx : x ∈ vassilievFiltration m) : Z x m = Z' x m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, hK, rfl⟩ := hx
    rcases hK.lt_or_eq with hlt | rfl
    · rw [(h K).1 m (mem_range.2 hlt), (h' K).1 m (mem_range.2 hlt)]
    · exact Subtype.ext ((h K).2.trans (h' K).2.symm)
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, ArrowSpace.Completion.add_apply, ArrowSpace.Completion.add_apply, hx, hy]
  | smul c x _ hx =>
    rw [map_smul, map_smul, ArrowSpace.Completion.smul_apply, ArrowSpace.Completion.smul_apply, hx]

/-- Expansions are normalised: twice an expansion is not an expansion, since its value on the
unknot would start with twice the empty arrow diagram. -/
theorem not_isExpansion_two_smul {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) : ¬ IsExpansion ((2 : ℚ) • Z) := by
  intro h2
  have h1 := apply_single_zero_of_isExpansion h unknot
  have h3 := apply_single_zero_of_isExpansion h2 unknot
  have h4 : (((2 : ℚ) • Z) (Finsupp.single (LongWKnot.mk unknot) 1) 0 : ArrowSpace) =
      (2 : ℚ) • (Z (Finsupp.single (LongWKnot.mk unknot) 1) 0 : ArrowSpace) := rfl
  rw [h4, h1, two_smul] at h3
  exact ArrowSpace.of_ne_zero _ (add_eq_left.1 h3)

/-- An expansion tells the positive kink from the unknot: their values differ, in degree one by
the single arrow. -/
theorem apply_posKink_ne_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) :
    Z (Finsupp.single (LongWKnot.mk posKink) 1) ≠ Z (Finsupp.single (LongWKnot.mk unknot) 1) := by
  intro he
  have h1 := apply_posKink_of_isExpansion h
  rw [he, sub_self] at h1
  exact ArrowSpace.of_ne_zero _ h1.symm

/-- The term of degree one of an expansion on a negative kink is its term on the unknot minus
the single arrow: a negative semi-virtual crossing is the virtual crossing minus the negative
one. -/
theorem apply_negKink_of_isExpansion {Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion}
    (h : IsExpansion Z) :
    (Z (Finsupp.single (LongWKnot.mk unknot) 1) 1 : ArrowSpace) -
        Z (Finsupp.single (LongWKnot.mk negKink) 1) 1 =
      ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩ := by
  have := (h negSemiKink).2
  rw [resolution_negSemiKink, symbol_negSemiKink, symbol_posSemiKink, map_sub] at this
  exact this

/-! ### Equivalent forms -/

/-- A resolution with at least `m` semi-virtual crossings is a combination of resolutions with
exactly `m`: a semi-virtual crossing is, up to sign, the real crossing minus the virtual one. -/
theorem resolution_mem_span {m : ℕ} (K : SingularDiagram) (h : m ≤ K.semivirtual.card) :
    K.resolution ∈ Submodule.span ℚ
      {x | ∃ L : SingularDiagram, L.semivirtual.card = m ∧ x = L.resolution} := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  induction n generalizing K with
  | zero => exact Submodule.subset_span ⟨K, hn, rfl⟩
  | succ n ih =>
    have hc : (K.diagram.arrowSet K.semivirtual).card = m + n + 1 := by
      rw [K.diagram.arrowSet_eq_image K.subset,
        card_image_of_injective _ K.diagram.arrowAt_injective, hn, add_assoc]
    obtain ⟨a, N, haN, hN, hNc⟩ := card_eq_succ.1 hc
    have hmem : ∀ b ∈ N, b ∈ tails K.diagram.word := fun b hb =>
      (LongGaussDiagram.mem_arrowSet.1 (hN ▸ mem_insert_of_mem hb)).1
    have step {x : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} (hx : Valid x) (hNx : ∀ b ∈ N, b ∈ tails x) :
        resW x N ∈ Submodule.span ℚ
          {x | ∃ L : SingularDiagram, L.semivirtual.card = m ∧ x = L.resolution} := by
      obtain ⟨hsub, hcard, he⟩ := resW_eq_sum hx hNx
      rw [he]
      exact ih ⟨LongGaussDiagram.ofWord x, _, hsub⟩ (by simp [hcard, hNc]) (hcard.trans hNc)
    have hres : K.resolution = resW K.diagram.word (insert a N) :=
      (K.diagram.resW_arrowSet K.subset).symm.trans (by rw [hN])
    rw [hres, resW_insert haN]
    refine Submodule.smul_mem _ _ (sub_mem (step K.diagram.valid_word hmem)
      (step (K.diagram.valid_word.deleteArrow a) fun b hb => ?_))
    rw [tails_deleteArrow, List.mem_filter]
    exact ⟨hmem b hb, decide_eq_true fun e => haN (e ▸ hb)⟩

/-- The step `m` of the filtration is spanned by the resolutions with exactly `m` semi-virtual
crossings. -/
theorem vassilievFiltration_eq_span (m : ℕ) : vassilievFiltration m =
    Submodule.span ℚ {x | ∃ K : SingularDiagram, K.semivirtual.card = m ∧ x = K.resolution} :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨K, hK, hx⟩ => hx ▸ resolution_mem_span K hK)
    (Submodule.span_mono fun _ ⟨K, hK, hx⟩ => ⟨K, hK.ge, hx⟩)

/-- The leading terms suffice for an expansion: if the term of degree `m` on every diagram with `m`
semi-virtual crossings is the underlying arrow diagram, there are no terms of smaller degree. -/
theorem isExpansion_iff_leading (Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion) :
    IsExpansion Z ↔ ∀ K : SingularDiagram,
      (Z K.resolution K.semivirtual.card : ArrowSpace) = K.symbol := by
  refine ⟨fun h K => (h K).2, fun h K => ⟨fun k hk => ?_, h K⟩⟩
  have hE := expansionMap_isExpansion
  suffices ∀ x ∈ Submodule.span ℚ
      {x | ∃ L : SingularDiagram, L.semivirtual.card = k ∧ x = L.resolution},
      Z x k = expansionMap x k from
    (this _ (resolution_mem_span K (mem_range.1 hk).le)).trans ((hE K).1 k hk)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, rfl, rfl⟩ := hx
    exact Subtype.ext ((h L).trans (hE L).2.symm)
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, ArrowSpace.Completion.add_apply, ArrowSpace.Completion.add_apply, hx, hy]
  | smul c x _ hx =>
    rw [map_smul, map_smul, ArrowSpace.Completion.smul_apply, ArrowSpace.Completion.smul_apply, hx]

end WKnot.SingularDiagram.Sanity
