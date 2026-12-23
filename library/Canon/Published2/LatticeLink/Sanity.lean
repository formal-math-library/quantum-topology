/-
Tests for lattice links and their elementary moves.
-/
import Canon.Lemmas.Links2.LatticeLink.Edge
import Canon.Published2.LatticeLink

/-!
# Tests for lattice links

Examples: the unit square, a hexagon, and two linked squares of side two.  Non-examples: an edge run
to and fro, a diagonal step, a walk that visits a vertex twice, two squares with a common vertex.  A
lattice link is a polygonal link in the library's sense, and its polygons have an even number of
edges.  The elementary moves keep lattice links; pushing an edge makes a component longer by two,
and flipping a corner keeps its length and can be undone by flipping back.
-/

namespace Published2.LatticeLink.Sanity

variable {n : ℕ} {c c' : Fin n → Cycle (Fin 3 → ℤ)}

/-! ### Examples -/

/-- The boundary of a unit square of the lattice, in the plane of the first two coordinates. -/
def square : Fin 1 → Cycle (Fin 3 → ℤ) :=
  fun _ => ([![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0]] : List (Fin 3 → ℤ))

/-- Two unit squares with a common edge and at a right angle, without that edge. -/
def hexagon : Fin 1 → Cycle (Fin 3 → ℤ) :=
  fun _ => ([![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0]] :
    List (Fin 3 → ℤ))

/-- Two squares of side two, each of which passes through the middle of the other: a lattice form of
the Hopf link. -/
def hopf : Fin 2 → Cycle (Fin 3 → ℤ) :=
  ![([![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![2, 1, 0], ![2, 2, 0], ![1, 2, 0], ![0, 2, 0],
      ![0, 1, 0]] : List (Fin 3 → ℤ)),
    ([![1, 1, -1], ![2, 1, -1], ![3, 1, -1], ![3, 1, 0], ![3, 1, 1], ![2, 1, 1], ![1, 1, 1],
      ![1, 1, 0]] : List (Fin 3 → ℤ))]

/-- The unit square is a lattice knot. -/
theorem isLatticeLink_square : IsLatticeLink square where
  three_le_length := by decide
  chain _ := by
    rw [square, Cycle.chain_coe_cons]
    decide
  nodup _ := by
    rw [square, Cycle.nodup_coe_iff]
    decide
  disjoint hij := absurd (Subsingleton.elim _ _) hij

/-- The hexagon is a lattice knot. -/
theorem isLatticeLink_hexagon : IsLatticeLink hexagon where
  three_le_length := by decide
  chain _ := by
    rw [hexagon, Cycle.chain_coe_cons]
    decide
  nodup _ := by
    rw [hexagon, Cycle.nodup_coe_iff]
    decide
  disjoint hij := absurd (Subsingleton.elim _ _) hij

/-- The two linked squares form a lattice link with two components. -/
theorem isLatticeLink_hopf : IsLatticeLink hopf where
  three_le_length := by decide
  chain := by
    rw [Fin.forall_fin_two]
    constructor
    all_goals
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Cycle.chain_coe_cons]
      decide
  nodup := by
    rw [Fin.forall_fin_two]
    constructor
    all_goals
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Cycle.nodup_coe_iff]
      decide
  disjoint := by
    have h : ∀ a ∈ hopf 0, a ∉ hopf 1 := by
      simp only [hopf, Matrix.cons_val_zero, Matrix.cons_val_one, Cycle.mem_coe_iff]
      decide
    intro i j hij a ha
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h a ha
    · exact fun h' => h a h' ha
    · exact absurd rfl hij

/-- A point lies on the unit square, the polygonal knot in `ℝ³`, exactly when its third coordinate
is zero and it lies on one of the four sides of the square with the opposite corners `(0, 0)` and
`(1, 1)`. -/
theorem mem_carrier_square (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ carrier square ↔ x 2 = 0 ∧ (x 0 ∈ Set.Icc 0 1 ∧ (x 1 = 0 ∨ x 1 = 1) ∨
      x 1 ∈ Set.Icc 0 1 ∧ (x 0 = 0 ∨ x 0 = 1)) := by
  let v : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0]]
  have h : x ∈ carrier square ↔ ∃ k, x ∈ segment ℝ (toSpace (v k)) (toSpace (v (k + 1))) := by
    constructor
    · rintro ⟨i, a, b, l, hl, hx⟩
      obtain ⟨k, rfl, rfl⟩ := (exists_coe_cons_cons_iff (m := 3) rfl (by decide)).1 ⟨l, hl⟩
      refine ⟨k, ?_⟩
      fin_cases k <;> exact hx
    · rintro ⟨k, hx⟩
      obtain ⟨l, hl⟩ := (exists_coe_cons_cons_iff (m := 3)
        (l := ([![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0]] : List (Fin 3 → ℤ))) rfl
        (by decide)).2 ⟨k, rfl, rfl⟩
      refine ⟨0, _, _, l, hl, ?_⟩
      fin_cases k <;> exact hx
  rw [h]
  simp only [mem_segment_toSpace]
  constructor
  · rintro ⟨k, s, ⟨hs0, hs1⟩, hj⟩
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    fin_cases k <;> simp [v] at h0 h1 h2
    · exact ⟨h2, Or.inl ⟨h0 ▸ ⟨hs0, hs1⟩, Or.inl h1⟩⟩
    · exact ⟨h2, Or.inr ⟨h1 ▸ ⟨hs0, hs1⟩, Or.inr h0⟩⟩
    · exact ⟨h2, Or.inl ⟨⟨by linarith, by linarith⟩, Or.inr h1⟩⟩
    · exact ⟨h2, Or.inr ⟨⟨by linarith, by linarith⟩, Or.inl h0⟩⟩
  · rintro ⟨h2, ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩⟩
    · refine ⟨0, x 0, h0, fun j => ?_⟩
      fin_cases j <;> simp [v, h1, h2]
    · refine ⟨2, 1 - x 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, fun j => ?_⟩
      fin_cases j <;> simp [v, h1, h2]
    · refine ⟨3, 1 - x 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, fun j => ?_⟩
      fin_cases j <;> simp [v, h0, h2]
    · refine ⟨1, x 1, h1, fun j => ?_⟩
      fin_cases j <;> simp [v, h0, h2]

/-! ### Non-examples -/

/-- An edge run to and fro is no lattice knot. -/
theorem not_isLatticeLink_edge :
    ¬ IsLatticeLink fun _ : Fin 1 => (([![0, 0, 0], ![1, 0, 0]] : List (Fin 3 → ℤ)) : Cycle _) :=
  fun h => absurd (h.three_le_length 0) (by decide)

/-- A triangle with a diagonal side is no lattice knot. -/
theorem not_isLatticeLink_triangle :
    ¬ IsLatticeLink fun _ : Fin 1 =>
      (([![0, 0, 0], ![1, 0, 0], ![1, 1, 0]] : List (Fin 3 → ℤ)) : Cycle _) := fun h => by
  have := h.chain 0
  rw [Cycle.chain_coe_cons] at this
  revert this
  decide

/-- Two unit squares run one after the other from a common vertex are no lattice knot. -/
theorem not_isLatticeLink_eight :
    ¬ IsLatticeLink fun _ : Fin 1 =>
      (([![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 0], ![-1, 0, 0], ![-1, -1, 0],
        ![0, -1, 0]] : List (Fin 3 → ℤ)) : Cycle _) := fun h => by
  have := h.nodup 0
  rw [Cycle.nodup_coe_iff] at this
  revert this
  decide

/-- Two equal unit squares are no lattice link with two components. -/
theorem not_isLatticeLink_double : ¬ IsLatticeLink fun _ : Fin 2 => square 0 := fun h =>
  h.disjoint (i := 0) (j := 1) (by decide) (a := ![0, 0, 0])
    (by simp [square, Cycle.mem_coe_iff]) (by simp [square, Cycle.mem_coe_iff])

/-! ### Properties -/

/-- A lattice link with `n` components is a polygonal link with `n` components in the library's
sense. -/
theorem isPolygonalLink (h : IsLatticeLink c) : Knot.IsPolygonalLink (carrier c) n :=
  isPolygonalLink_carrier h

/-- The polygons of a lattice link have an even number of edges. -/
theorem even_length (h : IsLatticeLink c) (i : Fin n) : Even (c i).length := by
  have key : ∀ (l : List (Fin 3 → ℤ)) (a z : Fin 3 → ℤ),
      List.IsChain (fun a b : Fin 3 → ℤ => ∑ k, |b k - a k| = 1) (a :: (l ++ [z])) →
        Even (∑ k, z k - ∑ k, a k + l.length + 1) := by
    have hodd : ∀ a b : Fin 3 → ℤ, ∑ k, |b k - a k| = 1 → Odd (∑ k, b k - ∑ k, a k) := by
      intro a b hab
      obtain ⟨k, hk, hk0⟩ := exists_of_sum_abs_eq_one (e := fun k => b k - a k) hab
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k (fun j _ hj => hk0 j hj) (by simp)]
      rcases hk with hk | hk <;> rw [hk] <;> decide
    intro l
    induction l with
    | nil =>
      intro a z haz
      simpa using (hodd a z (by simpa using haz)).add_one
    | cons b l ih =>
      intro a z haz
      rw [List.cons_append, List.isChain_cons_cons] at haz
      have h1 := (hodd a b haz.1).add_one
      have h2 := h1.add (ih b z haz.2)
      have h3 : ∑ k, z k - ∑ k, a k + ((b :: l).length : ℤ) + 1 =
          ∑ k, b k - ∑ k, a k + 1 + (∑ k, z k - ∑ k, b k + l.length + 1) := by
        rw [List.length_cons]
        push_cast
        ring
      exact h3 ▸ h2
  have hch := h.chain i
  have h3 := h.three_le_length i
  obtain ⟨l, hl⟩ := Quotient.exists_rep (c i)
  have hl : c i = (l : Cycle _) := hl.symm
  rw [hl] at hch h3 ⊢
  cases l with
  | nil => simp at h3
  | cons a l =>
    have := key l a a ((Cycle.chain_coe_cons _ _ _).1 hch)
    rw [sub_self, zero_add] at this
    rw [Cycle.length_coe, List.length_cons]
    exact_mod_cast this

/-! ### Elementary moves -/

/-- Pushing one edge of the unit square upwards gives the hexagon. -/
theorem isEdgePush_square : IsEdgePush square hexagon :=
  ⟨0, ![0, 0, 0], ![1, 0, 0], ![0, 0, 1], [![1, 1, 0], ![0, 1, 0]], by decide, by decide,
    fun _ => by simp only [square, Cycle.mem_coe_iff]; decide, rfl, by simp [hexagon],
    fun j hj => absurd (Subsingleton.elim _ _) hj⟩

/-- Pushing an edge makes one component longer by two edges and keeps the length of the others. -/
theorem length_of_isEdgePush (h : IsEdgePush c c') :
    ∃ i, (c' i).length = (c i).length + 2 ∧ ∀ j ≠ i, (c' j).length = (c j).length := by
  obtain ⟨i, a, b, e, l, -, -, -, hc, hc', hj⟩ := h
  exact ⟨i, by rw [hc, hc']; simp, fun j h => by rw [hj j h]⟩

/-- Pushing an edge of a lattice link gives a lattice link. -/
theorem isLatticeLink_of_isEdgePush (hc : IsLatticeLink c) (h : IsEdgePush c c') :
    IsLatticeLink c' := by
  obtain ⟨i, a, b, e, l, he, -, hn, hi, hi', hj⟩ := h
  have hch := hc.chain i
  have hnd := hc.nodup i
  have hna := (hn i).1
  have hnb := (hn i).2
  rw [hi, Cycle.chain_coe_cons] at hch
  rw [hi, Cycle.nodup_coe_iff] at hnd
  rw [hi, Cycle.mem_coe_iff] at hna hnb
  have hmem : ∀ x, x ∈ c' i ↔ x = a + e ∨ x = b + e ∨ x ∈ c i := fun x => by
    rw [hi, hi', Cycle.mem_coe_iff, Cycle.mem_coe_iff]
    simp only [List.mem_cons]
    tauto
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun {k m} hkm x hx => ?_⟩
  · by_cases hk : k = i
    · rw [hk, hi']
      simp
    · rw [hj k hk]
      exact hc.three_le_length k
  · by_cases hk : k = i
    · rw [hk, hi', Cycle.chain_coe_cons]
      rw [List.cons_append, List.isChain_cons_cons] at hch
      simp only [List.cons_append, List.isChain_cons_cons]
      refine ⟨?_, ?_, ?_, hch.2⟩
      · simpa using he
      · simpa using hch.1
      · simpa using he
    · rw [hj k hk]
      exact hc.chain k
  · by_cases hk : k = i
    · rw [hk, hi', Cycle.nodup_coe_iff]
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hna hnb ⊢
      refine ⟨⟨fun h => hna.1 h.symm, fun h => hnb.1 h.symm, hnd.1⟩, ⟨fun h => hnd.1.1 ?_, hna.2⟩,
        hnb.2, hnd.2⟩
      exact add_right_cancel h
    · rw [hj k hk]
      exact hc.nodup k
  · by_cases hk : k = i
    · have hm : m ≠ i := fun h => hkm (hk.trans h.symm)
      rw [hj m hm]
      rw [hk, hmem] at hx
      rcases hx with rfl | rfl | hx
      · exact (hn m).1
      · exact (hn m).2
      · exact hc.disjoint (Ne.symm hm) hx
    · rw [hj k hk] at hx
      by_cases hm : m = i
      · rw [hm, hmem]
        rintro (rfl | rfl | h)
        · exact (hn k).1 hx
        · exact (hn k).2 hx
        · exact hc.disjoint hk hx h
      · rw [hj m hm]
        exact hc.disjoint hkm hx

/-- An edge of the unit square cannot be pushed into the square, whose other side is on the link. -/
theorem not_isEdgePush_square :
    ¬ IsEdgePush square fun _ => (([![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 0], ![1, 1, 0],
      ![0, 1, 0]] : List (Fin 3 → ℤ)) : Cycle _) := fun h => by
  have := (isLatticeLink_of_isEdgePush isLatticeLink_square h).nodup 0
  rw [Cycle.nodup_coe_iff] at this
  revert this
  decide

/-- The hexagon with the corner at `(1, 0, 0)` flipped to `(1, 1, 1)`: its vertices are the vertices
of a cube other than two opposite ones. -/
def cubeHexagon : Fin 1 → Cycle (Fin 3 → ℤ) :=
  fun _ => ([![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1], ![1, 1, 0], ![0, 1, 0]] :
    List (Fin 3 → ℤ))

/-- Flipping a corner of the hexagon. -/
theorem isCornerFlip_hexagon : IsCornerFlip hexagon cubeHexagon :=
  ⟨0, ![1, 0, 1], ![1, 0, 0], ![1, 1, 0], [![0, 1, 0], ![0, 0, 0], ![0, 0, 1]], by decide,
    fun _ => by simp only [hexagon, Cycle.mem_coe_iff]; decide, Cycle.coe_eq_coe.2 ⟨2, rfl⟩,
    Cycle.coe_eq_coe.2 ⟨2, by decide⟩, fun j hj => absurd (Subsingleton.elim _ _) hj⟩

/-- Flipping a corner keeps the lengths of all components. -/
theorem length_of_isCornerFlip (h : IsCornerFlip c c') (j : Fin n) :
    (c' j).length = (c j).length := by
  obtain ⟨i, a, p, b, l, -, -, hc, hc', hj⟩ := h
  by_cases h : j = i
  · rw [h, hc, hc']
    rfl
  · rw [hj j h]

/-- Flipping a corner of a lattice link gives a lattice link, and the flip can be undone by flipping
back. -/
theorem isLatticeLink_of_isCornerFlip (hc : IsLatticeLink c) (h : IsCornerFlip c c') :
    IsLatticeLink c' ∧ IsCornerFlip c' c := by
  obtain ⟨i, a, p, b, l, ho, hn, hi, hi', hj⟩ := h
  have hch := hc.chain i
  have hnd := hc.nodup i
  have hni := hn i
  rw [hi, Cycle.chain_coe_cons] at hch
  rw [hi, Cycle.nodup_coe_iff] at hnd
  rw [hi, Cycle.mem_coe_iff] at hni
  have hp : p ∈ c i := by
    rw [hi, Cycle.mem_coe_iff]
    simp
  have hmem : ∀ x, x ∈ c' i → x = a + b - p ∨ x ∈ c i ∧ x ≠ p := fun x => by
    rw [hi, hi', Cycle.mem_coe_iff, Cycle.mem_coe_iff]
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    rintro (rfl | rfl | rfl | hx)
    · exact Or.inr ⟨Or.inl rfl, hnd.1.1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), Ne.symm hnd.2.1.1⟩
    · exact Or.inr ⟨Or.inr (Or.inr (Or.inr hx)), fun h => hnd.2.1.2 (h ▸ hx)⟩
  refine ⟨⟨fun k => ?_, fun k => ?_, fun k => ?_, fun {k m} hkm x hx => ?_⟩,
    ⟨i, a, a + b - p, b, l, ?_, fun j => ?_, hi', by rw [hi, sub_sub_cancel], fun j h =>
      (hj j h).symm⟩⟩
  · by_cases hk : k = i
    · rw [hk, hi']
      simp
    · rw [hj k hk]
      exact hc.three_le_length k
  · by_cases hk : k = i
    · rw [hk, hi', Cycle.chain_coe_cons]
      simp only [List.cons_append, List.isChain_cons_cons] at hch ⊢
      refine ⟨?_, ?_, hch.2.2⟩
      · rw [← hch.2.1]
        exact Finset.sum_congr rfl fun k _ => congrArg _ (by simp; ring)
      · rw [← hch.1]
        exact Finset.sum_congr rfl fun k _ => congrArg _ (by simp; ring)
    · rw [hj k hk]
      exact hc.chain k
  · by_cases hk : k = i
    · rw [hk, hi', Cycle.nodup_coe_iff]
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hni ⊢
      exact ⟨⟨Ne.symm hni.1, hnd.1.2⟩, hni.2.2, hnd.2.2⟩
    · rw [hj k hk]
      exact hc.nodup k
  · by_cases hk : k = i
    · have hm : m ≠ i := fun h => hkm (hk.trans h.symm)
      rw [hj m hm]
      rw [hk] at hx
      rcases hmem x hx with rfl | hx
      · exact hn m
      · exact hc.disjoint (Ne.symm hm) hx.1
    · rw [hj k hk] at hx
      by_cases hm : m = i
      · rw [hm]
        intro h
        rcases hmem x h with rfl | h
        · exact hn k hx
        · exact hc.disjoint hk hx h.1
      · rw [hj m hm]
        exact hc.disjoint hkm hx
  · rw [← ho]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  · rw [sub_sub_cancel]
    by_cases h : j = i
    · rw [h]
      intro h'
      rcases hmem p h' with h' | h'
      · exact hn i (h' ▸ hp)
      · exact h'.2 rfl
    · rw [hj j h]
      exact hc.disjoint (Ne.symm h) hp

/-- A corner of the unit square cannot be flipped to the opposite corner, which is on the link. -/
theorem not_isCornerFlip_square :
    ¬ IsCornerFlip square fun _ => (([![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 1, 0]] :
      List (Fin 3 → ℤ)) : Cycle _) := fun h => by
  have := (isLatticeLink_of_isCornerFlip isLatticeLink_square h).1.nodup 0
  rw [Cycle.nodup_coe_iff] at this
  revert this
  decide

end Published2.LatticeLink.Sanity
