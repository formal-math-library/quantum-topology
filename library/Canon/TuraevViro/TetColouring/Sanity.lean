/-
Tests of the admissible colourings of a tetrahedron.
-/
import Canon.TuraevViro.TetColouring
import Canon.TuraevViro.Colouring
import Canon.TuraevViro.HalfIntegerAdmissible.Sanity
import Canon.Lemmas.TuraevViro.StateSum
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Tests of the admissible colourings of a tetrahedron

The four faces of the tetrahedron and the admissible 6-tuple of the six colours; admissible and
non-admissible colourings at the levels `3`, `4` and `5`; the eight admissible colourings at the
level `3`; the bound on the colours; the passage to half-integer colours; and the admissible
colourings of a triangulation by glued tetrahedra, which are the colourings of its edges that are
admissible on every tetrahedron.
-/

namespace TuraevViro.TetColouringSanity

open GluedTetrahedra

/-- The colouring of the six edges of a tetrahedron with the colours `i, j, k, l, m, n` on the
edges `{0, 1}`, `{0, 2}`, `{1, 2}`, `{2, 3}`, `{1, 3}`, `{0, 3}`: the edges `e₁₂, e₁₃, e₂₃, e₃₄,
e₂₄, e₁₄` of the sources, whose vertices are numbered from `1`. -/
def ofSixTuple (i j k l m n : ℕ) : TetEdge → ℕ := fun s =>
  if s.1 = {0, 1} then i else if s.1 = {0, 2} then j else if s.1 = {1, 2} then k
  else if s.1 = {2, 3} then l else if s.1 = {1, 3} then m else n

/-- The four faces. A colouring is admissible exactly when the colours of the three edges of each
of the four faces `{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 3}` and `{1, 2, 3}` form an admissible
triple. -/
theorem isAdmissibleTetColouring_iff_faces (r : ℕ) (c : TetEdge → ℕ) :
    IsAdmissibleTetColouring r c ↔
      Admissible r (c (TetEdge.mk' 0 1 (by decide))) (c (TetEdge.mk' 0 2 (by decide)))
          (c (TetEdge.mk' 1 2 (by decide))) ∧
        Admissible r (c (TetEdge.mk' 0 1 (by decide))) (c (TetEdge.mk' 0 3 (by decide)))
          (c (TetEdge.mk' 1 3 (by decide))) ∧
        Admissible r (c (TetEdge.mk' 0 2 (by decide))) (c (TetEdge.mk' 0 3 (by decide)))
          (c (TetEdge.mk' 2 3 (by decide))) ∧
        Admissible r (c (TetEdge.mk' 1 2 (by decide))) (c (TetEdge.mk' 1 3 (by decide)))
          (c (TetEdge.mk' 2 3 (by decide))) := by
  constructor
  · intro h
    exact ⟨h 0 1 2 (by decide) (by decide) (by decide), h 0 1 3 (by decide) (by decide) (by decide),
      h 0 2 3 (by decide) (by decide) (by decide), h 1 2 3 (by decide) (by decide) (by decide)⟩
  · rintro ⟨h012, h013, h023, h123⟩ a b d hab had hbd
    obtain ⟨x, hx⟩ := exists_sideEdges_eq a b d hab had hbd
    have key : ∀ x : Fin 4, Admissible r (c (TetEdge.mk' (x.succAbove 0) (x.succAbove 1)
        (succAbove_ne x (by decide)))) (c (TetEdge.mk' (x.succAbove 0) (x.succAbove 2)
        (succAbove_ne x (by decide)))) (c (TetEdge.mk' (x.succAbove 1) (x.succAbove 2)
        (succAbove_ne x (by decide)))) := by
      intro x
      fin_cases x
      exacts [h123, h023, h013, h012]
    refine (admissible_congr ?_).2 (key x)
    have h3 := congrArg (Multiset.map c) hx
    rw [sideEdges_eq] at h3
    obtain ⟨n1, n2, n3⟩ := sideEdges_nodup x
    rw [Finset.insert_val_of_notMem (by simp [n1, n2]),
      Finset.insert_val_of_notMem (by simp [n3])] at h3
    simpa [Multiset.insert_eq_cons, TetEdge.mk'] using h3

/-- The admissible 6-tuple. The colouring with the colours `(i, j, k, l, m, n)` on the edges
`e₁₂, e₁₃, e₂₃, e₃₄, e₂₄, e₁₄` is admissible exactly when the four triples `(i, j, k)`,
`(j, l, n)`, `(i, m, n)` and `(k, l, m)` are admissible. -/
theorem isAdmissibleTetColouring_ofSixTuple_iff (r i j k l m n : ℕ) :
    IsAdmissibleTetColouring r (ofSixTuple i j k l m n) ↔
      Admissible r i j k ∧ Admissible r j l n ∧ Admissible r i m n ∧ Admissible r k l m := by
  rw [isAdmissibleTetColouring_iff_faces]
  have e01 : ofSixTuple i j k l m n (TetEdge.mk' 0 1 (by decide)) = i := by
    simp +decide [ofSixTuple]
  have e02 : ofSixTuple i j k l m n (TetEdge.mk' 0 2 (by decide)) = j := by
    simp +decide [ofSixTuple]
  have e12 : ofSixTuple i j k l m n (TetEdge.mk' 1 2 (by decide)) = k := by
    simp +decide [ofSixTuple]
  have e23 : ofSixTuple i j k l m n (TetEdge.mk' 2 3 (by decide)) = l := by
    simp +decide [ofSixTuple]
  have e13 : ofSixTuple i j k l m n (TetEdge.mk' 1 3 (by decide)) = m := by
    simp +decide [ofSixTuple]
  have e03 : ofSixTuple i j k l m n (TetEdge.mk' 0 3 (by decide)) = n := by
    simp +decide [ofSixTuple]
  rw [e01, e02, e12, e23, e13, e03]
  have s1 : Admissible r i n m ↔ Admissible r i m n :=
    admissible_congr (multiset_triple_swap i n m)
  have s2 : Admissible r j n l ↔ Admissible r j l n :=
    admissible_congr (multiset_triple_swap j n l)
  have s3 : Admissible r k m l ↔ Admissible r k l m :=
    admissible_congr (multiset_triple_swap k m l)
  rw [s1, s2, s3]
  tauto

/-- Link with the half-integer colours: the colouring with the colours `(i, j, k, l, m, n)` is
admissible exactly when the 6-tuple of their halves is an admissible 6-tuple of half-integer
colours. -/
theorem isAdmissibleTetColouring_ofSixTuple_iff_halfInteger (r i j k l m n : ℕ) :
    IsAdmissibleTetColouring r (ofSixTuple i j k l m n) ↔
      HalfInteger.IsAdmissibleSixTuple r (i / 2) (j / 2) (k / 2) (l / 2) (m / 2) (n / 2) := by
  rw [isAdmissibleTetColouring_ofSixTuple_iff,
    HalfInteger.AdmissibleSanity.isAdmissibleSixTuple_div_two_iff]

/-- Example. The colouring zero is admissible at every level `r ≥ 2`. -/
theorem isAdmissibleTetColouring_zero (r : ℕ) (hr : 2 ≤ r) :
    IsAdmissibleTetColouring r fun _ => 0 := by
  intro a b d _ _ _
  show Admissible r 0 0 0
  exact ⟨hr, hr, hr, le_rfl, le_rfl, le_rfl, Even.zero, by omega⟩

/-- Example. At the level `3` the colouring with the colour `1` on the three edges at the vertex
`0` and `0` on the three others is admissible: three faces carry `(1, 1, 0)` and one carries
`(0, 0, 0)`. -/
theorem isAdmissibleTetColouring_three : IsAdmissibleTetColouring 3 (ofSixTuple 1 1 0 0 0 1) := by
  decide

/-- Non-example. At the level `3` the colouring with all colours `1` is not admissible, the sum
`3` on a face being odd; the colouring with one edge of colour `1` and five of colour `0` is not
admissible either, the triple `(1, 0, 0)` violating a triangle inequality. -/
theorem not_isAdmissibleTetColouring_three :
    ¬ IsAdmissibleTetColouring 3 (fun _ => 1) ∧
      ¬ IsAdmissibleTetColouring 3 (ofSixTuple 1 0 0 0 0 0) := by
  decide

/-- Example and non-example. The colouring with all colours `2` is admissible at the level `5`
and not at the level `4`, where the sum `6` on a face exceeds `2 (4 - 2)`. -/
theorem isAdmissibleTetColouring_two :
    IsAdmissibleTetColouring 5 (fun _ => 2) ∧ ¬ IsAdmissibleTetColouring 4 (fun _ => 2) := by
  decide

/-- Non-example. At the level `4` the colouring with the colour `1` on the three edges at the
vertex `0` and `2` on the three others is not admissible, although its triples `(1, 1, 2)` on the
three faces at the vertex `0` are admissible: the fourth face carries `(2, 2, 2)`. -/
theorem not_isAdmissibleTetColouring_four :
    ¬ IsAdmissibleTetColouring 4 (ofSixTuple 1 1 2 2 2 1) ∧ Admissible 4 1 1 2 := by
  decide

/-- Non-examples at every level. The colouring with all colours `1` is never admissible, the sum
`3` on a face being odd; the colouring with the colour `2` on one edge and `0` on the five others
is never admissible, the triple `(2, 0, 0)` violating a triangle inequality although its sum is
even. -/
theorem not_isAdmissibleTetColouring (r : ℕ) :
    ¬ IsAdmissibleTetColouring r (fun _ => 1) ∧
      ¬ IsAdmissibleTetColouring r (ofSixTuple 2 0 0 0 0 0) := by
  constructor
  · intro h
    have h' : Admissible r 1 1 1 := h 0 1 2 (by decide) (by decide) (by decide)
    exact absurd h'.2.2.2.2.2.2.1 (by decide)
  · intro h
    have h' := ((isAdmissibleTetColouring_ofSixTuple_iff r 2 0 0 0 0 0).1 h).1
    exact absurd h'.2.2.2.2.1 (by decide)

/-- Value. At the level `3`, where the colours are `0` and `1`, a tetrahedron has exactly eight
admissible colourings among the `64` colourings of its six edges. -/
theorem card_isAdmissibleTetColouring_three :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
      IsAdmissibleTetColouring 3
        (ofSixTuple p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)).card = 8 := by
  decide +kernel

/-- Every colour of an admissible colouring lies in `I_r = {0, …, r - 2}`. -/
theorem le_of_isAdmissibleTetColouring {r : ℕ} {c : TetEdge → ℕ}
    (h : IsAdmissibleTetColouring r c) (s : TetEdge) : c s + 2 ≤ r := by
  have key : ∀ s : TetEdge, ∃ (a b d : Fin 4) (hab : a ≠ b) (_ : a ≠ d) (_ : b ≠ d),
      s = ⟨{a, b}, Finset.card_pair hab⟩ := by
    decide
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := key s
  exact (h a b d hab had hbd).1

/-- Link with the edges as unordered pairs. Reading an edge `s(k, l)` of the tetrahedron as the
set `{k, l}`, the admissible colourings are those of `TuraevViro.IsAdmissibleTetrahedronColoring`,
which names the face opposite each vertex. -/
theorem isAdmissibleTetColouring_iff_isAdmissibleTetrahedronColoring (r : ℕ) (c : TetEdge → ℕ) :
    IsAdmissibleTetColouring r c ↔
      IsAdmissibleTetrahedronColoring r fun p =>
        c ⟨(p : Sym2 (Fin 4)).toFinset, Sym2.card_toFinset_of_not_isDiag _ p.2⟩ := by
  have key : ∀ i j k : ℕ, QuantumGroup.IsAdmissibleColorTriple r i j k ↔ Admissible r i j k := by
    intro i j k
    simp only [QuantumGroup.IsAdmissibleColorTriple, QuantumGroup.levelColors, Finset.mem_range,
      Admissible]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨by omega, by omega, by omega, h4, h5, h6, h7, by omega⟩
  have edge : ∀ (a : Fin 4) (b d : Fin 3) (h : b ≠ d),
      (⟨((faceEdge a b d h : TetrahedronEdge) : Sym2 (Fin 4)).toFinset,
        Sym2.card_toFinset_of_not_isDiag _ (faceEdge a b d h).2⟩ : TetEdge) =
        TetEdge.mk' (a.succAbove b) (a.succAbove d) (succAbove_ne a h) := by
    intro a b d h
    apply Subtype.ext
    ext x
    simp [faceEdge, tetrahedronEdge, TetEdge.mk']
  rw [isAdmissibleTetColouring_iff_faces]
  simp only [IsAdmissibleTetrahedronColoring, key, edge]
  have s0 := admissible_congr (r := r)
    (multiset_triple_swap (c (TetEdge.mk' 1 2 (by decide))) (c (TetEdge.mk' 2 3 (by decide)))
      (c (TetEdge.mk' 1 3 (by decide))))
  have s1 := admissible_congr (r := r)
    (multiset_triple_swap (c (TetEdge.mk' 0 2 (by decide))) (c (TetEdge.mk' 2 3 (by decide)))
      (c (TetEdge.mk' 0 3 (by decide))))
  have s2 := admissible_congr (r := r)
    (multiset_triple_swap (c (TetEdge.mk' 0 1 (by decide))) (c (TetEdge.mk' 1 3 (by decide)))
      (c (TetEdge.mk' 0 3 (by decide))))
  have s3 := admissible_congr (r := r)
    (multiset_triple_swap (c (TetEdge.mk' 0 1 (by decide))) (c (TetEdge.mk' 1 2 (by decide)))
      (c (TetEdge.mk' 0 2 (by decide))))
  constructor
  · rintro ⟨h012, h013, h023, h123⟩ a
    fin_cases a
    exacts [s0.2 h123, s1.2 h023, s2.2 h013, s3.2 h012]
  · intro h
    exact ⟨s3.1 (h 3), s2.1 (h 2), s1.1 (h 1), s0.1 (h 0)⟩

/-- Admissible colourings of a triangulation. A colouring of the edges of a triangulation by
glued tetrahedra is one of its admissible colourings of level `r` exactly when, on every
tetrahedron, the colouring of its six edges is admissible. -/
theorem mem_admissibleColourings_iff {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (r : ℕ) (c : T.Edge → ℕ) :
    c ∈ T.admissibleColourings r ↔
      ∀ t : T.Tet, IsAdmissibleTetColouring r fun s => c (T.edge t s) := by
  classical
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩ t
    rw [isAdmissibleTetColouring_iff_faces]
    have h3 := h (t, 3)
    have h2 := h (t, 2)
    have h1 := h (t, 1)
    have h0 := h (t, 0)
    rw [sideColours_three] at h3
    rw [sideColours_two] at h2
    rw [sideColours_one] at h1
    rw [sideColours_zero] at h0
    exact ⟨h3, h2, h1, h0⟩
  · intro h
    refine ⟨fun e => ?_, fun x => ?_⟩
    · induction e using Quot.ind with
      | _ x =>
        have := le_of_isAdmissibleTetColouring (h x.1) x.2
        have h' : c (T.edge x.1 x.2) + 2 ≤ r := this
        show c (T.edge x.1 x.2) < r - 1
        omega
    · obtain ⟨t, a⟩ := x
      obtain ⟨h3, h2, h1, h0⟩ := (isAdmissibleTetColouring_iff_faces r _).1 (h t)
      fin_cases a
      exacts [h0, h1, h2, h3]

end TuraevViro.TetColouringSanity
