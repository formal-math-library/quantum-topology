import Canon.Topology.Knot.Clasper.AFiltration
import Canon.Lemmas.Topology.Knot.Clasper.ConnectedSurface
import Canon.Lemmas.Topology.Knot.Clasper.TwoLevelClasper

/-!
# Tests for labelled uni-trivalent graphs: admissibility, A-degree and S-degree

For a uni-trivalent graph `D` on `α` write `t` for the number of its trivalent vertices, `u_α` for
the number of its univalent vertices on `α` and `u_H` for the number of its univalent vertices off
`α` (the free legs, which are the vertices that carry labels). The tests prove

* the three counts in the language of vertices: the half-edges at trivalent vertices are `3 t` in
  number, every vertex on `α` is univalent, and `t + u_α + u_H` is even (each edge has two ends);
* hence the S-degree is exactly half of `t + u_α - u_H`, with no rounding, and it is the degree
  (half the number of vertices) of a strict graph;
* admissibility is strictness without the demand that every univalent vertex lie on `α`;
* the values on graphs on the real line: chords, tripods with zero, one or three legs on the line,
  the lollipop, the theta graph and unions of these;
* a labelling is the same thing as a choice of one label for each free leg: labellings of a fixed
  graph are determined by their values on the free legs, and every such choice occurs.

The last tests compute the A-degree of graph claspers in `ℂ × ℝ`: the I-shaped claspers of
`PlaneClasper` (two disk-leaves joined by a band; two leaves joined by a band, a basic clasper) and
the clasper made of one of each on two levels, whose A-degree is the smaller of the two.
-/

namespace UniTrivalentGraph

namespace AFiltrationSanity

section Defs

/-- A single chord on the real line: one edge, whose two ends are univalent vertices at the
points `0` and `1`. -/
abbrev chord : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => some (if h then 1 else 0)
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a
    cases h <;> cases h' <;> simp <;> rintro rfl <;> simp

/-- An edge on the real line with one end at the point `0` and the other end free: a univalent
vertex which is given no point of the line. The half-edge `true` is the end on the line. -/
abbrev freeChord : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun h => if h then some 0 else none
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by
    intro h h' a
    cases h <;> cases h' <;> simp

/-- The tripod on the real line: a trivalent vertex joined by three edges to univalent vertices
at the points `0`, `1` and `2`. The half-edge `(i, false)` is the end of the `i`-th edge at the
trivalent vertex, and `(i, true)` is its end at the point `i`. -/
abbrev tripod : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.2 then some ((p.1 : ℕ) : ℝ) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl h
    exact (Fin.ext (by exact_mod_cast h)).symm

/-- The lollipop on the real line: a trivalent vertex with a loop edge, joined by one more edge
to a univalent vertex at the point `0`. The half-edges `0`, `1`, `2` are at the trivalent vertex,
`0` and `1` are the two ends of the loop, and `3` is the end at the point `0`. -/
abbrev lollipop : UniTrivalentGraph ℝ where
  HalfEdge := Fin 4
  pair := ![1, 0, 3, 2]
  pair_pair := by decide
  pair_ne := by decide
  rot := ![1, 2, 0, 3]
  rot_rot_rot := by decide
  foot := ![none, none, none, some 0]
  rot_eq_of_foot := by
    intro h a
    fin_cases h <;> simp
  foot_injective := by
    intro h h' a
    fin_cases h <;> fin_cases h' <;> simp

/-- The theta graph on the real line: two trivalent vertices joined by three edges, with no
univalent vertex. The half-edge `(i, b)` is the end of the `i`-th edge at the vertex `b`. -/
abbrev theta : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun _ => none
  rot_eq_of_foot := by simp
  foot_injective := by simp

/-- The disjoint union of a chord with ends at the points `0` and `1` of the real line and a theta
graph. The half-edges `(3, b)` are the two ends of the chord, and the half-edges `(i, b)` with
`i < 3` form the theta graph. -/
abbrev chordTheta : UniTrivalentGraph ℝ where
  HalfEdge := Fin 4 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => (![1, 2, 0, 3] p.1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.1 = 3 then some (if p.2 then 1 else 0) else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a
    fin_cases i <;> simp
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp <;> rintro rfl <;> simp

/-- The graph with no half-edges, hence no vertices and no edges. -/
abbrev empty (α : Type*) : UniTrivalentGraph α where
  HalfEdge := PEmpty
  pair := id
  pair_pair := fun h => h.elim
  pair_ne := fun h => h.elim
  rot := id
  rot_rot_rot := fun h => h.elim
  foot := fun h => h.elim
  rot_eq_of_foot := fun h => h.elim
  foot_injective := fun h => h.elim

/-- An edge on the real line with both ends free: two univalent vertices, neither of which is
given a point of the line. -/
abbrev freeEdge : UniTrivalentGraph ℝ where
  HalfEdge := Bool
  pair := not
  pair_pair := by decide
  pair_ne := by decide
  rot := id
  rot_rot_rot := fun _ => rfl
  foot := fun _ => none
  rot_eq_of_foot := fun _ _ _ => rfl
  foot_injective := by simp

/-- The tripod with one leg at the point `0` of the real line and two free legs. The half-edge
`(i, false)` is the end of the `i`-th edge at the trivalent vertex and `(i, true)` is its other
end; only `(0, true)` is given a point of the line. -/
abbrev tripodOneFoot : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun p => if p.2 = true ∧ p.1 = 0 then some 0 else none
  rot_eq_of_foot := by
    rintro ⟨i, b⟩ a h
    cases b <;> simp_all
  foot_injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ a
    cases b <;> cases c <;> simp
    rintro rfl - rfl -
    rfl

/-- The tripod with three free legs: no vertex is given a point of the line. -/
abbrev tripodFree : UniTrivalentGraph ℝ where
  HalfEdge := Fin 3 × Bool
  pair := fun p => (p.1, !p.2)
  pair_pair := by decide
  pair_ne := by decide
  rot := fun p => if p.2 then p else (p.1 + 1, p.2)
  rot_rot_rot := by decide
  foot := fun _ => none
  rot_eq_of_foot := by simp
  foot_injective := by simp

/-- Two half-edges are adjacent when the second is the other half of the edge of the first, or
the next half-edge at the vertex of the first. The connected components of the graph are the
classes of half-edges joined by chains of adjacent half-edges. -/
def Adj {α : Type*} (D : UniTrivalentGraph α) (h h' : D.HalfEdge) : Prop :=
  h' = D.pair h ∨ h' = D.rot h

/-- The number of half-edges at trivalent vertices. -/
def trivalentEnds {α : Type*} (D : UniTrivalentGraph α) : ℕ :=
  (Finset.univ.filter fun h => D.rot h ≠ h).card

/-- The number of univalent vertices on `α`. -/
def footCount {α : Type*} (D : UniTrivalentGraph α) : ℕ :=
  (Finset.univ.filter fun h => D.foot h ≠ none).card

/-- The number of free legs: the univalent vertices that are given no point of `α`. -/
def freeCount {α : Type*} (D : UniTrivalentGraph α) : ℕ :=
  (Finset.univ.filter fun h => D.rot h = h ∧ D.foot h = none).card

/-- The labelling of the graph `D` that gives the free leg `h` the label `ℓ h` (and `0` to every
half-edge that is not a free leg). -/
def labelling {α Λ : Type*} [Zero Λ] (D : UniTrivalentGraph α) (ℓ : D.HalfEdge → Λ) :
    LabeledUniTrivalentGraph α Λ where
  graph := D
  label := fun h => if D.rot h = h ∧ D.foot h = none then ℓ h else 0
  label_eq_zero := fun h hh => by
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hh with hh | hh
    · exact hh h1
    · simp [h2] at hh

/-- The tripod with one leg on the line, its free legs `(1, true)` and `(2, true)` labelled by the
integers `5` and `-3`. -/
def tripodLabelled : LabeledUniTrivalentGraph ℝ ℤ :=
  labelling tripodOneFoot fun p => if p.1 = 1 then 5 else -3

end Defs

section General

variable {α : Type*} (D : UniTrivalentGraph α)

/-! ### The three counts -/

/-- The half-edges at trivalent vertices come in threes, one three for each trivalent vertex. -/
theorem three_dvd_trivalentEnds : 3 ∣ trivalentEnds D := by
  have h := Equiv.Perm.card_fixedPoints_modEq (α := D.HalfEdge) (f := D.rot) (p := 3) (n := 1)
    (funext fun h => D.rot_rot_rot h)
  have hsplit : Fintype.card D.HalfEdge =
      (Finset.univ.filter fun h => D.rot h = h).card + trivalentEnds D := by
    rw [trivalentEnds, ← Finset.card_univ]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun h => D.rot h = h)).symm
  have hfix : Fintype.card (Function.fixedPoints D.rot) =
      (Finset.univ.filter fun h => D.rot h = h).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hsplit, hfix] at h
  unfold Nat.ModEq at h
  omega

/-- A half-edge that is given a point of `α` is a univalent vertex, so the univalent vertices are
the vertices on `α` together with the free legs. -/
theorem card_univalent :
    (Finset.univ.filter fun h => D.rot h = h).card = footCount D + freeCount D := by
  rw [footCount, freeCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hr
      by_cases hf : D.foot h = none
      · exact Or.inr ⟨hr, hf⟩
      · exact Or.inl hf
    · rintro (hf | hf)
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hf
        exact D.rot_eq_of_foot h a ha
      · exact hf.1
  · rw [Finset.disjoint_filter]
    intro h _ hf hh
    exact hf hh.2

/-- The A-degree is the number of trivalent vertices plus the number of univalent vertices on
`α`. -/
theorem aDegree_eq : D.aDegree = trivalentEnds D / 3 + footCount D := by
  rw [aDegree, trivalentEnds, footCount]
  congr 2
  ext h
  simp [Option.isSome_iff_ne_none]

/-- The number of vertices is even: there are as many ends of edges as twice the number of edges,
and this is the number of univalent vertices plus three times the number of trivalent ones. -/
theorem even_vertices : Even (trivalentEnds D / 3 + footCount D + freeCount D) := by
  obtain ⟨t, ht⟩ := three_dvd_trivalentEnds D
  have hsplit : Fintype.card D.HalfEdge =
      (Finset.univ.filter fun h => D.rot h = h).card + trivalentEnds D := by
    rw [trivalentEnds, ← Finset.card_univ]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun h => D.rot h = h)).symm
  have he : Even (Fintype.card D.HalfEdge) := by
    have h2 := Equiv.Perm.card_fixedPoints_modEq (α := D.HalfEdge) (f := D.pair) (p := 2) (n := 1)
      (funext fun h => D.pair_pair h)
    have h0 : Fintype.card (Function.fixedPoints D.pair) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun x => D.pair_ne x.1 x.2⟩
    rw [h0] at h2
    exact Nat.even_iff.mpr h2
  rw [hsplit, card_univalent, ht] at he
  rw [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  rcases he with ⟨m, hm⟩
  exact ⟨m - t, by omega⟩

/-- The S-degree is exactly half of the A-degree less the number of free legs: the difference is
even, so the division by two does not round. -/
theorem two_mul_sDegree : 2 * D.sDegree = (D.aDegree : ℤ) - freeCount D := by
  have he := even_vertices D
  rw [← aDegree_eq] at he
  have hfree : (Finset.univ.filter fun h => D.rot h = h ∧ (D.foot h).isNone).card = freeCount D := by
    rw [freeCount]
    congr 1
    ext h
    simp
  rw [sDegree, hfree]
  obtain ⟨m, hm⟩ := he
  have : ((D.aDegree : ℤ) - freeCount D) = 2 * (m - freeCount D) := by
    have : (D.aDegree : ℤ) + freeCount D = m + m := by exact_mod_cast hm
    linarith
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- In terms of the three counts: twice the S-degree is `t + u_α - u_H`. -/
theorem two_mul_sDegree_eq :
    2 * D.sDegree = (trivalentEnds D / 3 : ℕ) + (footCount D : ℤ) - freeCount D := by
  rw [two_mul_sDegree, aDegree_eq]
  push_cast
  rfl

/-! ### Admissible graphs and strict graphs -/

/-- A graph is strict exactly when it is admissible and has no free leg. -/
theorem isStrict_iff_isAdmissible_and_freeCount :
    D.IsStrict ↔ D.IsAdmissible ∧ freeCount D = 0 := by
  rw [freeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h _ hh => h1 h hh.1 hh.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h hr hf => h2 (Finset.mem_univ h) ⟨hr, hf⟩, h1⟩

/-- A strict graph is admissible. -/
theorem IsStrict.isAdmissible {D : UniTrivalentGraph α} (hD : D.IsStrict) : D.IsAdmissible :=
  ((isStrict_iff_isAdmissible_and_freeCount D).mp hD).1

/-- On a strict graph the S-degree is the degree: half the number of vertices. -/
theorem IsStrict.sDegree_eq_degree {D : UniTrivalentGraph α} (hD : D.IsStrict) :
    D.sDegree = D.degree := by
  have h0 := ((isStrict_iff_isAdmissible_and_freeCount D).mp hD).2
  have h2 := two_mul_sDegree D
  have he := even_vertices D
  have hd : D.degree = (footCount D + trivalentEnds D / 3) / 2 := by
    rw [degree, card_univalent, h0, add_zero]
    rfl
  rw [h0] at h2 he
  rw [aDegree_eq] at h2
  obtain ⟨m, hm⟩ := he
  rw [hd]
  have h3 : (footCount D + trivalentEnds D / 3) / 2 = m := by omega
  rw [h3]
  have h4 : ((trivalentEnds D / 3 + footCount D : ℕ) : ℤ) = m + m := by exact_mod_cast hm
  push_cast at h2 h4 ⊢
  linarith

/-- In an admissible graph every half-edge is joined by a chain of adjacent half-edges to a
univalent vertex on `α`. -/
theorem IsAdmissible.exists_foot {D : UniTrivalentGraph α} (hD : D.IsAdmissible)
    (h : D.HalfEdge) :
    ∃ h' a, D.foot h' = some a ∧ D.rot h' = h' ∧ Relation.ReflTransGen (Adj D) h h' := by
  obtain ⟨h', hf, hr⟩ := hD h
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hf
  exact ⟨h', a, ha, D.rot_eq_of_foot h' a ha, hr⟩

/-- A nonempty admissible graph has a univalent vertex on `α`. -/
theorem IsAdmissible.footCount_pos {D : UniTrivalentGraph α} (hD : D.IsAdmissible)
    [Nonempty D.HalfEdge] : 0 < footCount D := by
  obtain ⟨h', hf, -⟩ := hD (Classical.arbitrary _)
  exact Finset.card_pos.mpr ⟨h', by simp [hf]⟩

/-- An admissible graph on an empty `α` has no half-edges. -/
theorem IsAdmissible.isEmpty_halfEdge [IsEmpty α] {D : UniTrivalentGraph α}
    (hD : D.IsAdmissible) : IsEmpty D.HalfEdge :=
  ⟨fun h => by
    obtain ⟨h', hf, -⟩ := hD h
    cases hf' : D.foot h' with
    | none => exact hf hf'
    | some a => exact isEmptyElim a⟩

/-- Being joined by a chain of adjacent half-edges is a symmetric relation: an edge is passed
back through its other end, and a vertex by going on around its cyclic order. -/
theorem reflTransGen_adj_symm {h h' : D.HalfEdge} (hh : Relation.ReflTransGen (Adj D) h h') :
    Relation.ReflTransGen (Adj D) h' h := by
  induction hh with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · exact Relation.ReflTransGen.single (Or.inl (D.pair_pair b).symm)
    · have h1 : Adj D (D.rot b) (D.rot (D.rot b)) := Or.inr rfl
      have h2 : Adj D (D.rot (D.rot b)) b := Or.inr (D.rot_rot_rot b).symm
      exact (Relation.ReflTransGen.single h1).tail h2

/-- Admissibility is a property of the connected components: a graph is admissible as soon as
each half-edge is joined, by a chain of adjacent half-edges in either direction, to a half-edge
from which a univalent vertex on `α` is reached. -/
theorem isAdmissible_of_joined
    (h : ∀ x, ∃ y, Relation.ReflTransGen (Adj D) y x ∧
      ∃ z, D.foot z ≠ none ∧ Relation.ReflTransGen (Adj D) y z) : D.IsAdmissible := by
  intro x
  obtain ⟨y, hyx, z, hz, hyz⟩ := h x
  exact ⟨z, hz, (reflTransGen_adj_symm D hyx).trans hyz⟩

end General

section Examples

/-! ### Admissible and inadmissible graphs on the real line -/

/-- The chord is admissible. -/
theorem isAdmissible_chord : chord.IsAdmissible :=
  fun h => ⟨h, by cases h <;> simp, Relation.ReflTransGen.refl⟩

/-- The tripod with its three legs on the line is admissible. -/
theorem isAdmissible_tripod : tripod.IsAdmissible := by
  rintro ⟨i, b⟩
  refine ⟨(i, true), by simp, ?_⟩
  cases b
  · exact Relation.ReflTransGen.single (Or.inl rfl)
  · exact Relation.ReflTransGen.refl

/-- The edge with one end on the line and one free end is admissible, though it is not strict: a
free leg is allowed as long as its component reaches the line. -/
theorem isAdmissible_freeChord : freeChord.IsAdmissible := by
  intro h
  refine ⟨true, by simp, ?_⟩
  cases h
  · exact Relation.ReflTransGen.single (Or.inl rfl)
  · exact Relation.ReflTransGen.refl

/-- The tripod with one leg on the line and two free legs is admissible. -/
theorem isAdmissible_tripodOneFoot : tripodOneFoot.IsAdmissible := by
  have key : ∀ h : tripodOneFoot.HalfEdge,
      Relation.ReflTransGen (fun a b => b = tripodOneFoot.pair a ∨ b = tripodOneFoot.rot a)
        h ((0 : Fin 3), true) := by
    have step : ∀ a b : tripodOneFoot.HalfEdge, (b = tripodOneFoot.pair a ∨ b = tripodOneFoot.rot a) →
        Relation.ReflTransGen (fun a b => b = tripodOneFoot.pair a ∨ b = tripodOneFoot.rot a) a b :=
      fun a b h => Relation.ReflTransGen.single h
    have h0 := step ((0 : Fin 3), false) ((0 : Fin 3), true) (Or.inl rfl)
    have h2 := (step ((2 : Fin 3), false) ((0 : Fin 3), false) (Or.inr rfl)).trans h0
    have h1 := (step ((1 : Fin 3), false) ((2 : Fin 3), false) (Or.inr rfl)).trans h2
    rintro ⟨i, b⟩
    fin_cases i <;> cases b
    · exact h0
    · exact Relation.ReflTransGen.refl
    · exact h1
    · exact (step ((1 : Fin 3), true) ((1 : Fin 3), false) (Or.inl rfl)).trans h1
    · exact h2
    · exact (step ((2 : Fin 3), true) ((2 : Fin 3), false) (Or.inl rfl)).trans h2
  exact fun h => ⟨((0 : Fin 3), true), by simp, key h⟩

/-- The graph without half-edges is admissible. -/
theorem isAdmissible_empty (α : Type*) : (empty α).IsAdmissible :=
  fun h => h.elim

/-- The edge with two free ends is not admissible: no vertex is on the line. -/
theorem not_isAdmissible_freeEdge : ¬ freeEdge.IsAdmissible := fun h => by
  obtain ⟨h', hf, -⟩ := h true
  exact hf rfl

/-- The tripod with three free legs is not admissible. -/
theorem not_isAdmissible_tripodFree : ¬ tripodFree.IsAdmissible := fun h => by
  obtain ⟨h', hf, -⟩ := h ((0 : Fin 3), false)
  exact hf rfl

/-- The theta graph is not admissible: it has no univalent vertex at all. -/
theorem not_isAdmissible_theta : ¬ theta.IsAdmissible := fun h => by
  obtain ⟨h', hf, -⟩ := h ((0 : Fin 3), false)
  exact hf rfl

/-- The disjoint union of a chord and a theta graph is not admissible, although it has vertices
on the line: the component formed by the theta graph contains none of them. -/
theorem not_isAdmissible_chordTheta : ¬ chordTheta.IsAdmissible := by
  intro h
  obtain ⟨h', hf, hr⟩ := h ((0 : Fin 4), false)
  have key : ∀ x y : chordTheta.HalfEdge,
      Relation.ReflTransGen (fun a b => b = chordTheta.pair a ∨ b = chordTheta.rot a) x y →
        x.1 ≠ 3 → y.1 ≠ 3 := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hx
      have hb := ih hx
      rcases hbc with rfl | rfl
      · exact hb
      · revert hb
        generalize b = p
        revert p
        decide
  exact hf (if_neg (key _ _ hr (by decide)))

/-! ### Values of the A-degree and of the S-degree -/

/-- The chord: two vertices on the line, so A-degree `2` and S-degree `1`. -/
theorem sDegree_chord : chord.aDegree = 2 ∧ chord.sDegree = 1 := by
  decide

/-- The edge with one free end: one vertex on the line and one free leg, so A-degree `1` and
S-degree `0`. -/
theorem sDegree_freeChord : freeChord.aDegree = 1 ∧ freeChord.sDegree = 0 := by
  decide

/-- The tripod on the line: one trivalent vertex and three vertices on the line, so A-degree `4`
and S-degree `2`. -/
theorem sDegree_tripod : tripod.aDegree = 4 ∧ tripod.sDegree = 2 := by
  decide

/-- The tripod with one leg on the line: one trivalent vertex, one vertex on the line and two
free legs, so A-degree `2` and S-degree `0`. -/
theorem sDegree_tripodOneFoot : tripodOneFoot.aDegree = 2 ∧ tripodOneFoot.sDegree = 0 := by
  decide

/-- The lollipop: one trivalent vertex and one vertex on the line, so A-degree `2` and S-degree
`1`. -/
theorem sDegree_lollipop : lollipop.aDegree = 2 ∧ lollipop.sDegree = 1 := by
  decide

/-- The union of a chord and a theta graph: two trivalent vertices and two vertices on the line,
so A-degree `4` and S-degree `2`. -/
theorem sDegree_chordTheta : chordTheta.aDegree = 4 ∧ chordTheta.sDegree = 2 := by
  decide

/-- Off the admissible graphs the S-degree may be negative: the tripod with three free legs has
A-degree `1` and three free legs, so S-degree `-1`. -/
theorem sDegree_tripodFree : tripodFree.aDegree = 1 ∧ tripodFree.sDegree = -1 := by
  decide

/-- The edge with two free ends has A-degree `0` and S-degree `-1`. -/
theorem sDegree_freeEdge : freeEdge.aDegree = 0 ∧ freeEdge.sDegree = -1 := by
  decide

end Examples

end AFiltrationSanity

end UniTrivalentGraph

namespace LabeledUniTrivalentGraph

namespace AFiltrationSanity

open UniTrivalentGraph.AFiltrationSanity

section General

variable {α Λ : Type*} [Zero Λ]

/-- A labelling carries information only at the free legs: two labelled graphs with the same
underlying graph and the same labels at the free legs are equal. -/
theorem eq_of_label_eq (D : UniTrivalentGraph α) (ℓ ℓ' : D.HalfEdge → Λ)
    (h h') (hℓ : ∀ x, D.rot x = x → D.foot x = none → ℓ x = ℓ' x) :
    (⟨D, ℓ, h⟩ : LabeledUniTrivalentGraph α Λ) = ⟨D, ℓ', h'⟩ := by
  have : ℓ = ℓ' := by
    funext x
    by_cases hx : D.rot x = x ∧ D.foot x = none
    · exact hℓ x hx.1 hx.2
    · have hx' : D.rot x ≠ x ∨ (D.foot x).isSome := by
        by_cases hr : D.rot x = x
        · exact Or.inr (Option.isSome_iff_ne_none.mpr fun hf => hx ⟨hr, hf⟩)
        · exact Or.inl hr
      rw [h x hx', h' x hx']
  subst this
  rfl

/-- Every choice of labels for the free legs occurs: the labelling `labelling D ℓ` has underlying
graph `D` and label `ℓ h` at each free leg `h`. -/
theorem labelling_label (D : UniTrivalentGraph α) (ℓ : D.HalfEdge → Λ) (h : D.HalfEdge)
    (hr : D.rot h = h) (hf : D.foot h = none) :
    (labelling D ℓ).graph = D ∧ (labelling D ℓ).label h = ℓ h :=
  ⟨rfl, if_pos ⟨hr, hf⟩⟩

/-- Every labelled graph is the labelling of its underlying graph by its own labels. -/
theorem eq_labelling (L : LabeledUniTrivalentGraph α Λ) : L = labelling L.graph L.label := by
  obtain ⟨D, ℓ, h⟩ := L
  exact eq_of_label_eq D _ _ _ _ fun x hr hf => (if_pos ⟨hr, hf⟩).symm

/-- A half-edge at a trivalent vertex carries no label. -/
theorem label_eq_zero_of_trivalent (L : LabeledUniTrivalentGraph α Λ) (h : L.graph.HalfEdge)
    (hr : L.graph.rot h ≠ h) : L.label h = 0 :=
  L.label_eq_zero h (Or.inl hr)

/-- A univalent vertex on `α` carries no label. -/
theorem label_eq_zero_of_foot (L : LabeledUniTrivalentGraph α Λ) (h : L.graph.HalfEdge) (a : α)
    (hf : L.graph.foot h = some a) : L.label h = 0 :=
  L.label_eq_zero h (Or.inr (by simp [hf]))

/-- A strict graph has no free leg, so it has only one labelling: all labels vanish. -/
theorem label_eq_zero_of_isStrict (L : LabeledUniTrivalentGraph α Λ) (hL : L.graph.IsStrict)
    (h : L.graph.HalfEdge) : L.label h = 0 := by
  by_cases hr : L.graph.rot h = h
  · exact L.label_eq_zero h (Or.inr (Option.isSome_iff_ne_none.mpr (hL.1 h hr)))
  · exact L.label_eq_zero h (Or.inl hr)

end General

section Examples

/-- The labellings of the edge with one end on the line and one free end correspond to the
elements of the group of labels, through the label of the free end: different labels give
different labelled graphs, and every labelled graph on this edge arises. -/
theorem labelling_freeChord_injective (Λ : Type*) [Zero Λ] :
    Function.Injective fun a : Λ => labelling freeChord fun _ => a := by
  intro a b hab
  have h := congrArg (fun L : LabeledUniTrivalentGraph ℝ Λ =>
    ∀ (e : L.graph = freeChord), L.label (e ▸ (false : freeChord.HalfEdge)) = a) hab
  have h1 : (∀ (e : (labelling freeChord fun _ : freeChord.HalfEdge => b).graph = freeChord),
      (labelling freeChord fun _ : freeChord.HalfEdge => b).label
        (e ▸ (false : freeChord.HalfEdge)) = a) := by
    rw [← h]
    intro e
    rfl
  exact (h1 rfl).symm

/-- Every labelled graph whose underlying graph is the edge with one free end is
`labelling freeChord fun _ => a` for one label `a`. -/
theorem exists_labelling_freeChord (Λ : Type*) [Zero Λ] (ℓ : freeChord.HalfEdge → Λ) (h) :
    ∃ a : Λ, (⟨freeChord, ℓ, h⟩ : LabeledUniTrivalentGraph ℝ Λ) = labelling freeChord fun _ => a := by
  refine ⟨ℓ false, eq_of_label_eq freeChord _ _ _ _ fun x hr hf => ?_⟩
  cases x
  · exact (if_pos ⟨rfl, rfl⟩).symm
  · simp at hf

/-- The chord has both ends on the line, so every labelling of it is trivial. -/
theorem label_chord (L : LabeledUniTrivalentGraph ℝ ℤ) (hL : L.graph = chord)
    (h : L.graph.HalfEdge) : L.label h = 0 := by
  obtain ⟨D, ℓ, hz⟩ := L
  subst hL
  exact hz h (Or.inr rfl)

/-- The theta graph has no univalent vertex, so it carries no label at all. -/
theorem label_theta (L : LabeledUniTrivalentGraph ℝ ℤ) (hL : L.graph = theta)
    (h : L.graph.HalfEdge) : L.label h = 0 := by
  obtain ⟨D, ℓ, hz⟩ := L
  subst hL
  have key : ∀ x : theta.HalfEdge, theta.rot x ≠ x := by decide
  exact hz h (Or.inl (key h))

/-- An integer labelling of the tripod with one leg on the line is admissible, its two free legs
carry the labels `5` and `-3`, and the other four half-edges carry no label. -/
theorem label_tripodLabelled :
    tripodLabelled.graph.IsAdmissible ∧ tripodLabelled.label ((1 : Fin 3), true) = 5 ∧
      tripodLabelled.label ((2 : Fin 3), true) = -3 ∧
        tripodLabelled.label ((0 : Fin 3), true) = 0 ∧
          ∀ i : Fin 3, tripodLabelled.label (i, false) = 0 := by
  refine ⟨isAdmissible_tripodOneFoot, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end Examples

end AFiltrationSanity

end LabeledUniTrivalentGraph

namespace Clasper

namespace AFiltrationSanity

/-- All constituents of the I-shaped clasper with two constituents of the kind `κ` have the kind
`κ`, so the constituents of any kind `κ'` are both of them if `κ' = κ` and none otherwise. -/
theorem card_kind_iClasper (κ : ConstituentKind) (hκ : κ = .leaf ∨ κ = .diskLeaf)
    (κ' : ConstituentKind) :
    Nat.card {c // (PlaneClasper.iClasper κ hκ).kind c = κ'} = if κ = κ' then 2 else 0 := by
  have hk : ∀ c, (PlaneClasper.iClasper κ hκ).kind c = κ := fun _ => rfl
  split_ifs with h
  · have e : {c // (PlaneClasper.iClasper κ hκ).kind c = κ'} ≃ Fin 2 :=
      Equiv.subtypeUnivEquiv fun c => (hk c).trans h
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have : IsEmpty {c // (PlaneClasper.iClasper κ hκ).kind c = κ'} :=
      ⟨fun c => h ((hk c.1).symm.trans c.2)⟩
    exact Nat.card_of_isEmpty

section ADegree

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link}

/-- For a connected graph clasper the A-degree is the number of all its disk-leaves and nodes. -/
theorem aDegree_of_isConnected (G : Clasper γ) (hG : IsConnected G.surface) :
    G.aDegree = (Nat.card {c // G.kind c = .diskLeaf} + Nat.card {c // G.kind c = .node} : ℕ) := by
  have : Nonempty G.Component := Component.nonempty_of_isConnected hG
  have hK : ∀ K : G.Component, K.aDegree =
      Nat.card {c // G.kind c = .diskLeaf} + Nat.card {c // G.kind c = .node} := fun K => by
    unfold Component.aDegree
    congr 1 <;> exact Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      and_iff_right (Component.mem_constituents hG K c))
  simp only [aDegree, hK, iInf_const]

/-- The surface of an I-shaped clasper is connected: the band meets both constituents. -/
theorem isConnected_surface_iClasper (κ : ConstituentKind) (hκ : κ = .leaf ∨ κ = .diskLeaf) :
    IsConnected (PlaneClasper.iClasper κ hκ).surface := by
  set G := PlaneClasper.iClasper κ hκ
  have hpiece : ∀ c, IsConnected (range (G.piece c)) := fun c => by
    have : ConnectedSpace (G.kind c).model :=
      isConnected_iff_connectedSpace.1 (ConstituentKind.isConnected_model _)
    exact isConnected_range (G.piece c).continuous
  have hband : IsConnected (range PlaneClasper.bandFun) :=
    isConnected_range PlaneClasper.continuous_bandFun
  obtain ⟨z₀, -, hz₀⟩ := G.end_mem () false 0
  obtain ⟨z₁, -, hz₁⟩ := G.end_mem () true 0
  have h : G.surface = range (G.piece (0 : Fin 2)) ∪ range PlaneClasper.bandFun ∪
      range (G.piece (1 : Fin 2)) := by
    change ((⋃ c : Fin 2, range (G.piece c)) ∪ ⋃ _ : Unit, range PlaneClasper.bandFun) = _
    ext p
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
    tauto
  rw [h]
  refine IsConnected.union ⟨PlaneClasper.bandFun (1, 0), .inr (mem_range_self _), z₁, hz₁⟩
    (IsConnected.union ⟨PlaneClasper.bandFun (0, 0), ⟨z₀, hz₀⟩, mem_range_self _⟩ (hpiece _) hband)
    (hpiece _)

/-- The I-shaped clasper with two disk-leaves joined by one band has no node and two disk-leaves,
so its A-degree is `2`. -/
theorem aDegree_diskClasper : PlaneClasper.diskClasper.aDegree = 2 := by
  have h := card_kind_iClasper .diskLeaf (.inr rfl)
  refine (aDegree_of_isConnected _ (isConnected_surface_iClasper _ _)).trans ?_
  rw [h, h]
  rfl

/-- A basic clasper, two leaves joined by one band, has no node and no disk-leaf, so its A-degree
is `0`. -/
theorem aDegree_leafClasper : PlaneClasper.leafClasper.aDegree = 0 := by
  have h := card_kind_iClasper .leaf (.inl rfl)
  refine (aDegree_of_isConnected _ (isConnected_surface_iClasper _ _)).trans ?_
  rw [h, h]
  rfl

/-- Two disk-leaves on one level and two leaves on another form a graph clasper with two components,
of A-degree `0`, the least of `2` and `0`, although it has two disk-leaves in all. -/
theorem aDegree_twoLevelClasper : PlaneClasper.twoLevelClasper.aDegree = 0 ∧
    Nat.card {c // PlaneClasper.twoLevelClasper.kind c = .diskLeaf} = 2 := by
  set G := PlaneClasper.twoLevelClasper with hG
  refine ⟨?_, by rw [Nat.card_eq_fintype_card]; rfl⟩
  obtain ⟨K, hK⟩ := exists_component_mem_constituents G ((0 : Fin 2), true)
  have hlevel : ∀ c ∈ K.constituents, G.kind c = .leaf := fun c hc => by
    show PlaneClasper.levelKind c.2 = _
    rw [PlaneClasper.twoLevelClasper_level_eq K hc hK]
    rfl
  have h0 : ∀ κ, κ ≠ ConstituentKind.leaf →
      Nat.card {c // c ∈ K.constituents ∧ G.kind c = κ} = 0 := fun κ hκ =>
    @Nat.card_of_isEmpty _ ⟨fun c => hκ (c.2.2.symm.trans (hlevel _ c.2.1))⟩
  refine le_antisymm ((iInf_le _ K).trans ?_) bot_le
  rw [Component.aDegree, h0 _ (by decide), h0 _ (by decide)]
  rfl

end ADegree

end AFiltrationSanity

end Clasper
