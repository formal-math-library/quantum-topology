import Canon.Topology.Knot.FiniteType.Discriminant.ChordDiagram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

namespace DegenerateChordDiagram

/-- The diagram with the chords `(0, 1), (1, 2)` (a triple point). -/
def path3 : DegenerateChordDiagram :=
  ⟨{(0, 1), (1, 2)}, by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num⟩

/-- The diagram with the chords `(0, 1), (1, 2), (0, 2)`. -/
def triangle : DegenerateChordDiagram :=
  ⟨{(0, 1), (1, 2), (0, 2)}, by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num⟩

/-- The chord diagram with the disjoint chords `(0, 1), (2, 3)`, of degree two. -/
def twoChords : DegenerateChordDiagram :=
  ⟨{(0, 1), (2, 3)}, by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num⟩

/-- A singular point at `0` on the chord `(0, 1)`. -/
def cuspOnChord : DegenerateChordDiagram :=
  ⟨{(0, 0), (0, 1)}, by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num⟩

/-- The chord `(0, 1)` and a singular point at `2`, a degenerate chord diagram with both a
self-intersection chord and a singular point (CDM §15.3.2).
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def chordAndCusp : DegenerateChordDiagram :=
  ⟨{(0, 1), (2, 2)}, by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num⟩

/-- The diagram with the single chord `(x, y)`. -/
def single (x y : ℝ) (h : x ≤ y) : DegenerateChordDiagram := ⟨{(x, y)}, by simpa using h⟩

/-- The empty diagram. -/
def empty : DegenerateChordDiagram := ⟨∅, by simp⟩

theorem selfIntersectionVertices_of_lt {D : DegenerateChordDiagram}
    (h : ∀ c ∈ D.chords, c.1 < c.2) :
    D.selfIntersectionVertices = D.chords.biUnion fun c => {c.1, c.2} := by
  unfold selfIntersectionVertices; rw [Finset.filter_true_of_mem h]

theorem singularityVertices_of_lt {D : DegenerateChordDiagram}
    (h : ∀ c ∈ D.chords, c.1 < c.2) : D.singularityVertices = ∅ := by
  unfold singularityVertices
  rw [Finset.filter_false_of_mem fun c hc => (h c hc).ne, Finset.image_empty]

theorem adj_of_mem {D : DegenerateChordDiagram} {u v : D.selfIntersectionVertices}
    (h : (u.1, v.1) ∈ D.chords) (hne : u.1 ≠ v.1) : D.internalGraph.Adj u v := by
  unfold internalGraph
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hne (congrArg Subtype.val e), Or.inl h⟩

theorem reachable_of_val_eq {D : DegenerateChordDiagram} {u v : D.selfIntersectionVertices}
    (h : u.1 = v.1) : D.internalGraph.Reachable u v := by
  obtain rfl := Subtype.ext h; exact .refl _

/-- A property constant along chords is constant on groups. -/
theorem iff_of_reachable {D : DegenerateChordDiagram} (P : ℝ → Prop)
    (hP : ∀ x y, (x, y) ∈ D.chords → (P x ↔ P y)) {u v : D.selfIntersectionVertices}
    (h : D.internalGraph.Reachable u v) : P u.1 ↔ P v.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih =>
    rw [ih]
    unfold internalGraph at hbc
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hbc).2 with h | h
    · exact hP _ _ h
    · exact (hP _ _ h).symm

theorem preconnected_of_pair {D : DegenerateChordDiagram} {x y : ℝ}
    (hV : D.selfIntersectionVertices = {x, y}) (hxy : (x, y) ∈ D.chords) (hne : x ≠ y) :
    D.internalGraph.Preconnected := by
  have hx : x ∈ D.selfIntersectionVertices := by rw [hV]; simp
  have hy : y ∈ D.selfIntersectionVertices := by rw [hV]; simp
  have key : ∀ u : D.selfIntersectionVertices, D.internalGraph.Reachable ⟨x, hx⟩ u := by
    rintro ⟨u, hu⟩
    have hu' := hu
    rw [hV, Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with h | h
    · exact reachable_of_val_eq h.symm
    · exact (adj_of_mem (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy hne).reachable.trans
        (reachable_of_val_eq h.symm)
  exact fun u v => (key u).symm.trans (key v)

theorem preconnected_of_triple {D : DegenerateChordDiagram} {x y z : ℝ}
    (hV : D.selfIntersectionVertices = {x, y, z}) (h₁ : (x, y) ∈ D.chords)
    (h₂ : (y, z) ∈ D.chords) (hxy : x ≠ y) (hyz : y ≠ z) : D.internalGraph.Preconnected := by
  have hx : x ∈ D.selfIntersectionVertices := by rw [hV]; simp
  have hy : y ∈ D.selfIntersectionVertices := by rw [hV]; simp
  have hz : z ∈ D.selfIntersectionVertices := by rw [hV]; simp
  have a₁ := (adj_of_mem (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) h₁ hxy).reachable
  have a₂ := (adj_of_mem (u := ⟨y, hy⟩) (v := ⟨z, hz⟩) h₂ hyz).reachable
  have key : ∀ u : D.selfIntersectionVertices, D.internalGraph.Reachable ⟨x, hx⟩ u := by
    rintro ⟨u, hu⟩
    have hu' := hu
    rw [hV, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with h | h | h
    · exact reachable_of_val_eq h.symm
    · exact a₁.trans (reachable_of_val_eq h.symm)
    · exact (a₁.trans a₂).trans (reachable_of_val_eq h.symm)
  exact fun u v => (key u).symm.trans (key v)

theorem natCard_of_preconnected {D : DegenerateChordDiagram} (h : D.internalGraph.Preconnected)
    (x : ℝ) (hx : x ∈ D.selfIntersectionVertices) :
    Nat.card D.internalGraph.ConnectedComponent = 1 := by
  have : Nonempty D.selfIntersectionVertices := ⟨⟨x, hx⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨h.subsingleton_connectedComponent, inferInstance⟩

theorem sameGroup_of_preconnected {D : DegenerateChordDiagram}
    (h : D.internalGraph.Preconnected) :
    D.SameGroup = fun x y => x ∈ D.selfIntersectionVertices ∧ y ∈ D.selfIntersectionVertices := by
  funext x y
  exact propext ⟨fun ⟨hx, hy, _⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hx, hy, h _ _⟩⟩

theorem CombinatoriallyEquivalent.card_eq {D₁ D₂ : DegenerateChordDiagram}
    (h : CombinatoriallyEquivalent D₁ D₂) : D₁.chords.card = D₂.chords.card := by
  obtain ⟨φ, hφ⟩ := h
  refine Finset.card_bij (fun p _ => (φ p.1, φ p.2)) (fun p hp => (hφ p.1 p.2).1 hp) ?_ ?_
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (φ.injective e.1) (φ.injective e.2)
  · intro q hq
    exact ⟨(φ.symm q.1, φ.symm q.2), (hφ _ _).2 (by simpa using hq), by simp⟩

theorem path3_lt : ∀ c ∈ path3.chords, c.1 < c.2 := by
  simp only [path3, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num

theorem triangle_lt : ∀ c ∈ triangle.chords, c.1 < c.2 := by
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  norm_num

theorem twoChords_lt : ∀ c ∈ twoChords.chords, c.1 < c.2 := by
  simp only [twoChords, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  norm_num

theorem path3_siv : path3.selfIntersectionVertices = {0, 1, 2} := by
  rw [selfIntersectionVertices_of_lt path3_lt]
  ext x
  simp only [path3, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  tauto

theorem triangle_siv : triangle.selfIntersectionVertices = {0, 1, 2} := by
  rw [selfIntersectionVertices_of_lt triangle_lt]
  ext x
  simp only [triangle, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  tauto

theorem twoChords_siv : twoChords.selfIntersectionVertices = {0, 1, 2, 3} := by
  rw [selfIntersectionVertices_of_lt twoChords_lt]
  ext x
  simp only [twoChords, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  tauto

theorem card_three : ({0, 1, 2} : Finset ℝ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]

theorem path3_preconnected : path3.internalGraph.Preconnected :=
  preconnected_of_triple path3_siv (by simp [path3]) (by simp [path3]) (by norm_num) (by norm_num)

theorem triangle_preconnected : triangle.internalGraph.Preconnected :=
  preconnected_of_triple triangle_siv (by simp [triangle]) (by simp [triangle]) (by norm_num)
    (by norm_num)

/-- Test, degree one: a diagram with a single chord `(x, y)`, `x < y`, has complexity
`2 - 1 = 1`.
Catalogue: qt-def-complexity-of-a-degenerate-chord-diagram. -/
theorem complexity_of_single_chord {D : DegenerateChordDiagram} {x y : ℝ} (hxy : x < y)
    (h : D.chords = {(x, y)}) : D.complexity = 1 := by
  have hlt : ∀ c ∈ D.chords, c.1 < c.2 := by rw [h]; simpa using hxy
  have hV : D.selfIntersectionVertices = {x, y} := by
    rw [selfIntersectionVertices_of_lt hlt, h, Finset.singleton_biUnion]
  have hx : x ∈ D.selfIntersectionVertices := by rw [hV]; simp
  unfold complexity
  rw [singularityVertices_of_lt hlt, natCard_of_preconnected
    (preconnected_of_pair hV (by rw [h]; simp) hxy.ne) x hx, hV, Finset.card_pair hxy.ne]
  rfl

theorem complexity_of_single_cusp {D : DegenerateChordDiagram} {x : ℝ}
    (h : D.chords = {(x, x)}) :
    D.selfIntersectionVertices = ∅ ∧ D.singularityVertices = {x} ∧ D.complexity = 1 := by
  have hV : D.selfIntersectionVertices = ∅ := by
    unfold selfIntersectionVertices; rw [h]; simp [Finset.filter_singleton]
  have hS : D.singularityVertices = {x} := by
    unfold singularityVertices; rw [h]; simp [Finset.filter_singleton]
  have : IsEmpty D.selfIntersectionVertices := ⟨fun ⟨y, hy⟩ => by rw [hV] at hy; simp at hy⟩
  refine ⟨hV, hS, ?_⟩
  unfold complexity
  rw [hS, show D.selfIntersectionVertices.card = 0 by simp [hV], Nat.card_of_isEmpty,
    Finset.card_singleton]

/-- Two chords sharing an endpoint glue into one group: `0` and `2` lie in the same group of
`{(0, 1), (1, 2)}` although no chord joins them.
Catalogue: qt-def-degenerate-chord-diagram. -/
theorem path3_sameGroup : path3.SameGroup 0 2 := by
  have h0 : (0 : ℝ) ∈ path3.selfIntersectionVertices := by rw [path3_siv]; simp
  have h2 : (2 : ℝ) ∈ path3.selfIntersectionVertices := by rw [path3_siv]; simp
  exact ⟨h0, h2, path3_preconnected _ _⟩

/-- Disjoint chords lie in different groups: `0` and `2` are not in the same group of
`{(0, 1), (2, 3)}`.
Catalogue: qt-def-degenerate-chord-diagram. -/
theorem twoChords_not_sameGroup : ¬ twoChords.SameGroup 0 2 := by
  rintro ⟨hx, hy, h⟩
  have := iff_of_reachable (fun z => z = 0 ∨ z = 1) (fun a b hab => by
    simp only [twoChords, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) h
  norm_num at this

/-- A singular point is a singularity vertex and not a self-intersection vertex: the diagram
`{(x, x)}` has no self-intersection vertices and the single singularity vertex `x`.
Catalogue: qt-def-degenerate-chord-diagram. -/
theorem single_cusp_vertices (x : ℝ) :
    (single x x le_rfl).selfIntersectionVertices = ∅ ∧
      (single x x le_rfl).singularityVertices = {x} := by
  unfold selfIntersectionVertices singularityVertices
  simp [single, Finset.filter_singleton]

/-- Test, degree two: the chord diagram `{(0, 1), (2, 3)}` has complexity `4 - 2 = 2`.
Catalogue: qt-def-complexity-of-a-degenerate-chord-diagram. -/
theorem twoChords_complexity : twoChords.complexity = 2 := by
  have h0 : (0 : ℝ) ∈ twoChords.selfIntersectionVertices := by rw [twoChords_siv]; simp
  have h1 : (1 : ℝ) ∈ twoChords.selfIntersectionVertices := by rw [twoChords_siv]; simp
  have h2 : (2 : ℝ) ∈ twoChords.selfIntersectionVertices := by rw [twoChords_siv]; simp
  have h3 : (3 : ℝ) ∈ twoChords.selfIntersectionVertices := by rw [twoChords_siv]; simp
  have a₁ := (adj_of_mem (u := ⟨0, h0⟩) (v := ⟨1, h1⟩) (by simp [twoChords]) (by norm_num))
  have a₂ := (adj_of_mem (u := ⟨2, h2⟩) (v := ⟨3, h3⟩) (by simp [twoChords]) (by norm_num))
  have hcc : Nat.card twoChords.internalGraph.ConnectedComponent = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨twoChords.internalGraph.connectedComponentMk ⟨0, h0⟩,
      twoChords.internalGraph.connectedComponentMk ⟨2, h2⟩, fun e => ?_, ?_⟩
    · exact twoChords_not_sameGroup ⟨h0, h2, SimpleGraph.ConnectedComponent.eq.1 e⟩
    · refine Set.eq_univ_of_forall fun c => c.ind fun ⟨u, hu⟩ => ?_
      have hu' := hu
      rw [twoChords_siv] at hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SimpleGraph.ConnectedComponent.eq]
      rcases hu' with h | h | h | h
      · exact Or.inl (reachable_of_val_eq h)
      · exact Or.inl ((reachable_of_val_eq h).trans a₁.reachable.symm)
      · exact Or.inr (reachable_of_val_eq h)
      · exact Or.inr ((reachable_of_val_eq h).trans a₂.reachable.symm)
  unfold complexity
  rw [singularityVertices_of_lt twoChords_lt, hcc, twoChords_siv,
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_pair (by norm_num)]
  rfl

/-- Complexity ignores the number of chords: `{(0, 1), (1, 2)}` (two chords) and the triangle
(three chords) both have complexity `3 - 1 = 2`.
Catalogue: qt-def-complexity-of-a-degenerate-chord-diagram. -/
theorem path3_triangle_complexity : path3.complexity = 2 ∧ triangle.complexity = 2 := by
  constructor
  · unfold complexity
    rw [singularityVertices_of_lt path3_lt, natCard_of_preconnected path3_preconnected 0
      (by rw [path3_siv]; simp), path3_siv, card_three]
    rfl
  · unfold complexity
    rw [singularityVertices_of_lt triangle_lt, natCard_of_preconnected triangle_preconnected 0
      (by rw [triangle_siv]; simp), triangle_siv, card_three]
    rfl

/-- Singular points count: a lone singular point has complexity `1`, and a singular point at the
end of a chord, counted both as a singularity and as a self-intersection vertex, gives complexity
`1 + 2 - 1 = 2`.
Catalogue: qt-def-complexity-of-a-degenerate-chord-diagram. -/
theorem cusp_complexity :
    (single 0 0 le_rfl).complexity = 1 ∧ cuspOnChord.complexity = 2 := by
  refine ⟨(complexity_of_single_cusp rfl).2.2, ?_⟩
  have hS : cuspOnChord.singularityVertices = {0} := by
    unfold singularityVertices; simp [cuspOnChord, Finset.filter_insert, Finset.filter_singleton]
  have hV : cuspOnChord.selfIntersectionVertices = {0, 1} := by
    unfold selfIntersectionVertices
    simp [cuspOnChord, Finset.filter_insert, Finset.filter_singleton]
  unfold complexity
  rw [hS, natCard_of_preconnected (preconnected_of_pair hV (by simp [cuspOnChord]) (by norm_num))
    0 (by rw [hV]; simp), hV, Finset.card_pair (by norm_num)]
  rfl

/-- `{(0, 1), (1, 2)}` and the triangle are equivalent (same groups) but not
combinatorially equivalent (they have two and three chords).
Catalogue: qt-def-equivalence-of-degenerate-chord-diagrams-a-b-configuration. -/
theorem path3_equivalent_triangle :
    Equivalent path3 triangle ∧ ¬ CombinatoriallyEquivalent path3 triangle := by
  refine ⟨⟨path3, ⟨OrderIso.refl ℝ, fun x y => Iff.rfl⟩, ?_, ?_⟩, fun h => ?_⟩
  · rw [singularityVertices_of_lt path3_lt, singularityVertices_of_lt triangle_lt]
  · rw [sameGroup_of_preconnected path3_preconnected,
      sameGroup_of_preconnected triangle_preconnected, path3_siv, triangle_siv]
  · have e := h.card_eq
    have h2 : path3.chords.card = 2 := Finset.card_pair (by norm_num)
    have h3 : triangle.chords.card = 3 := by
      rw [show triangle.chords = insert (0, 1) {(1, 2), (0, 2)} from rfl,
        Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
    omega

/-- Singularity vertices are part of the configuration: a chord with a separate singular point
is not equivalent to the chord alone, although their groups agree.
Catalogue: qt-def-equivalence-of-degenerate-chord-diagrams-a-b-configuration. -/
theorem chordAndCusp_not_equivalent : ¬ Equivalent chordAndCusp (single 0 1 zero_le_one) := by
  rintro ⟨D, ⟨φ, hφ⟩, hs, -⟩
  have h1 : (φ 2, φ 2) ∈ D.chords := (hφ 2 2).1 (by simp [chordAndCusp])
  have : φ 2 ∈ D.singularityVertices := by
    unfold singularityVertices
    exact Finset.mem_image.2 ⟨(φ 2, φ 2), Finset.mem_filter.2 ⟨h1, rfl⟩, rfl⟩
  rw [hs, singularityVertices_of_lt (by simp [single])] at this
  simp at this

end DegenerateChordDiagram

namespace LongCurve

open DegenerateChordDiagram

theorem chordDiagram_deriv_diagonal (t : ℝ) : deriv (⇑LongCurve.diagonal) t = (1, 1, 1) := by
  have e : (⇑LongCurve.diagonal) = fun s => (s, s, s) := funext LongCurve.diagonal_apply
  rw [e]
  exact ((hasDerivAt_id t).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_id t))).deriv

/-- The trivial long knot has no incidence pairs: its degenerate chord diagram is empty.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
theorem diagonal_incidencePairs : LongCurve.diagonal.incidencePairs = ∅ := by
  ext ⟨x, y⟩
  simp only [incidencePairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, ⟨hne, he⟩ | ⟨-, hd⟩⟩
  · exact hne (by simpa [LongCurve.diagonal_apply] using he)
  · rw [chordDiagram_deriv_diagonal] at hd; simp at hd

/-- A singular knot respects its own degenerate chord diagram.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
theorem respects_chordDiagram (f : LongCurve) (hf : f.incidencePairs.Finite) :
    f.Respects (f.chordDiagram hf) := by
  have hmem : ∀ x y, (x, y) ∈ (f.chordDiagram hf).chords ↔ (x, y) ∈ f.incidencePairs :=
    fun x y => hf.mem_toFinset
  refine ⟨fun x y ⟨hx, hy, h⟩ => ?_, fun x hx => ?_⟩
  · have := iff_of_reachable (fun z => f z = f x) (fun a b hab => ?_) h
    · exact (this.1 rfl).symm
    · rcases ((hmem a b).1 hab).2 with ⟨-, e⟩ | ⟨e, -⟩
      · exact Iff.of_eq (congrArg (· = f x) e)
      · exact Iff.of_eq (congrArg (fun z => f z = f x) e)
  · unfold singularityVertices at hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hc, hce⟩ := Finset.mem_filter.1 hc
    rcases ((hmem c.1 c.2).1 hc).2 with ⟨hne, -⟩ | ⟨-, hd⟩
    · exact absurd hce hne
    · exact hd

/-- The embedded diagonal does not respect a singular point: its tangent vector never vanishes.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
theorem diagonal_not_respects_cusp : ¬ LongCurve.diagonal.Respects (single 0 0 le_rfl) := by
  rintro ⟨-, h⟩
  have := h 0 (by rw [(complexity_of_single_cusp rfl).2.1]; simp)
  rw [chordDiagram_deriv_diagonal] at this; simp at this

/-- The embedded diagonal does not respect a chord: it does not glue `0` to `1`.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
theorem diagonal_not_respects_chord : ¬ LongCurve.diagonal.Respects (single 0 1 zero_le_one) := by
  rintro ⟨h, -⟩
  have hV : (single 0 1 zero_le_one).selfIntersectionVertices = {0, 1} := by
    rw [selfIntersectionVertices_of_lt (by simp [single]), show (single 0 1 zero_le_one).chords
      = {(0, 1)} from rfl, Finset.singleton_biUnion]
  have := h 0 1 ⟨by rw [hV]; simp, by rw [hV]; simp,
    preconnected_of_pair hV (by simp [single]) (by norm_num) _ _⟩
  simp [LongCurve.diagonal_apply] at this

theorem single_mem_resolution {U : Set LongCurve} {f : LongCurve} {x y : ℝ}
    (hp : (f, (x, y)) ∈ incidenceSpace U) :
    (f, Finsupp.single (x, y) (1 : ℝ)) ∈ discriminantResolution U := by
  unfold discriminantResolution simplicialResolution
  exact subset_convexHull ℝ _ ⟨⟨(f, (x, y)), hp⟩, rfl, rfl⟩

/-- For an incidence pair `p` whose one-chord diagrams have complexity one, the vertex
`(f, δ_p)` of `σ` lies in `σ_i` exactly when `1 ≤ i`.
Catalogue: qt-con-the-filtration-of-by-complexity. -/
theorem filtration_single_iff {U : Set LongCurve} {f : LongCurve} {x y : ℝ}
    (hp : (f, (x, y)) ∈ incidenceSpace U) (hc : ∀ D : DegenerateChordDiagram,
      D.chords = {(x, y)} → D.complexity = 1) (i : ℕ) :
    (f, Finsupp.single (x, y) (1 : ℝ)) ∈ discriminantResolutionFiltration U i ↔ 1 ≤ i := by
  constructor
  · rintro ⟨-, D, hD, hi⟩
    rw [Finsupp.support_single _ one_ne_zero] at hD
    rwa [hc D hD] at hi
  · intro hi
    refine ⟨single_mem_resolution hp, ⟨{(x, y)}, by simpa using hp.2.1⟩, ?_, ?_⟩
    · exact (Finsupp.support_single _ one_ne_zero).symm
    · rw [hc _ rfl]; exact hi

/-- A double point `f x = f y`, `x < y`, of `f ∈ U` gives the point `(f, δ_{(x,y)})` of `σ`,
which lies in `σ_1` and not in `σ_0`.
Catalogue: qt-con-the-filtration-of-by-complexity. -/
theorem doublePoint_mem_filtration {U : Set LongCurve} {f : LongCurve} (hf : f ∈ U) {x y : ℝ}
    (hxy : x < y) (he : f x = f y) :
    (f, Finsupp.single (x, y) (1 : ℝ)) ∈ discriminantResolutionFiltration U 1 ∧
      (f, Finsupp.single (x, y) (1 : ℝ)) ∉ discriminantResolutionFiltration U 0 := by
  have hp : (f, (x, y)) ∈ incidenceSpace U := ⟨hf, hxy.le, Or.inl ⟨hxy.ne, he⟩⟩
  have hc := fun (D : DegenerateChordDiagram) (h : D.chords = {(x, y)}) =>
    complexity_of_single_chord hxy h
  exact ⟨(filtration_single_iff hp hc 1).2 le_rfl, fun h => by
    have := (filtration_single_iff hp hc 0).1 h; omega⟩

/-- A singular point `f' x = 0` of `f ∈ U` gives the point `(f, δ_{(x,x)})` of `σ`, which lies in
`σ_1` and not in `σ_0`.
Catalogue: qt-con-the-filtration-of-by-complexity. -/
theorem cusp_mem_filtration {U : Set LongCurve} {f : LongCurve} (hf : f ∈ U) {x : ℝ}
    (hd : deriv f x = 0) :
    (f, Finsupp.single (x, x) (1 : ℝ)) ∈ discriminantResolutionFiltration U 1 ∧
      (f, Finsupp.single (x, x) (1 : ℝ)) ∉ discriminantResolutionFiltration U 0 := by
  have hp : (f, (x, x)) ∈ incidenceSpace U := ⟨hf, le_rfl, Or.inr ⟨rfl, hd⟩⟩
  have hc := fun (D : DegenerateChordDiagram) (h : D.chords = {(x, x)}) =>
    (complexity_of_single_cusp h).2.2
  exact ⟨(filtration_single_iff hp hc 1).2 le_rfl, fun h => by
    have := (filtration_single_iff hp hc 0).1 h; omega⟩

end LongCurve

namespace DegenerateChordDiagram

theorem groupLabels_of_preconnected {D : DegenerateChordDiagram}
    (h : D.internalGraph.Preconnected) (hn : 0 < D.selfIntersectionVertices.card) :
    D.groupLabels = {Finset.univ} := by
  unfold groupLabels
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h _ _
  · rintro rfl
    refine ⟨⟨0, hn⟩, ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h _ _

/-- The iterated bracket is left-normed: of `x₁, x₂, x₃` it is `[[x₁, x₂], x₃]`.
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
theorem iteratedBracket_finRange_three (R : Type) [CommRing R] (n : ℕ) (hn : n = 3) :
    FreeLieAlgebra.iteratedBracket R (List.finRange n) =
      ⁅⁅FreeLieAlgebra.of R (⟨0, by omega⟩ : Fin n), FreeLieAlgebra.of R (⟨1, by omega⟩ : Fin n)⁆,
        FreeLieAlgebra.of R (⟨2, by omega⟩ : Fin n)⁆ := by
  subst hn; rfl

/-- A single group `{1, 2, 3}` (the triple point `{(0, 1), (1, 2)}`) gives the single
left-normed bracket `[[x₁, x₂], x₃]`.
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
theorem path3_poissonMonomial (R : Type) [CommRing R] (h : path3.singularityVertices = ∅) :
    path3.poissonMonomial R h = SymmetricAlgebra.ι R _
      ⁅⁅FreeLieAlgebra.of R (⟨0, by rw [path3_siv, card_three]; norm_num⟩ :
          Fin path3.selfIntersectionVertices.card),
        FreeLieAlgebra.of R (⟨1, by rw [path3_siv, card_three]; norm_num⟩ :
          Fin path3.selfIntersectionVertices.card)⁆,
        FreeLieAlgebra.of R (⟨2, by rw [path3_siv, card_three]; norm_num⟩ :
          Fin path3.selfIntersectionVertices.card)⁆ := by
  have hc : path3.selfIntersectionVertices.card = 3 := by rw [path3_siv, card_three]
  unfold poissonMonomial
  rw [groupLabels_of_preconnected path3_preconnected (by omega), Finset.prod_singleton,
    Fin.sort_univ, iteratedBracket_finRange_three R _ hc]

/-- The empty diagram (no vertices, no groups) has Poisson monomial `1`, the empty product.
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
theorem empty_poissonMonomial (R : Type) [CommRing R] (h : empty.singularityVertices = ∅) :
    empty.poissonMonomial R h = 1 := by
  have hc : empty.selfIntersectionVertices.card = 0 := by
    simp [selfIntersectionVertices, empty]
  have : empty.groupLabels = ∅ := by
    unfold groupLabels
    rw [Finset.image_eq_empty, Finset.univ_eq_empty_iff]
    exact ⟨fun i => by have := i.2; omega⟩
  unfold poissonMonomial
  rw [this, Finset.prod_empty]

end DegenerateChordDiagram

