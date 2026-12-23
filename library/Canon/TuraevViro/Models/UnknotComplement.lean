/-
An ideal triangulation of the complement of the unknot by two tetrahedra.
-/
import Canon.Lemmas.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An ideal triangulation of the complement of the unknot

The complement of the unknot in the 3-sphere is an open solid torus.  The gluing
`TuraevViro.unknotComplement` of two tetrahedra with all vertices ideal triangulates it: two sides
of the first tetrahedron are folded onto each other along their common edge, its two other sides
are glued to two sides of the second tetrahedron, and the two remaining sides of the second
tetrahedron are glued to each other.  The gluing has one class of vertices, whose link is a torus,
and two edges; the loops of its dual complex generate an infinite cyclic group.

This file determines its edges and its admissible colourings, and computes its Turaev–Viro state
sums at the levels `3` and `5`: both are `1`, the value of the state sums on a solid torus.
-/

namespace TuraevViro

open QuantumGroup GluedTetrahedra

/-- The gluing maps of the four faces of the triangulation of the complement of the unknot: three
transpositions of the vertices and one cyclic permutation. -/
def unknotComplementPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![1, 0, 2, 3], ![0, 1, 3, 2], ![0, 3, 2, 1], ![2, 0, 3, 1]] f
  invFun := ![![1, 0, 2, 3], ![0, 1, 3, 2], ![0, 3, 2, 1], ![1, 3, 0, 2]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the four faces of the triangulation of the complement of the unknot.  The first
face consists of the sides of the first tetrahedron opposite to its vertices `0` and `1`, the
second and the third face join the sides of the first tetrahedron opposite to `2` and `3` to the
sides of the second tetrahedron opposite to `3` and `1`, and the fourth face consists of the sides
of the second tetrahedron opposite to `0` and `2`. -/
def unknotComplementSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := match p with
    | (0, false) => (false, 0)
    | (0, true) => (false, 1)
    | (1, false) => (false, 2)
    | (1, true) => (true, 3)
    | (2, false) => (false, 3)
    | (2, true) => (true, 1)
    | (3, false) => (true, 0)
    | (3, true) => (true, 2)
  invFun q := match q with
    | (false, 0) => (0, false)
    | (false, 1) => (0, true)
    | (false, 2) => (1, false)
    | (true, 3) => (1, true)
    | (false, 3) => (2, false)
    | (true, 1) => (2, true)
    | (true, 0) => (3, false)
    | (true, 2) => (3, true)
  left_inv := by decide
  right_inv := by decide

/-- An ideal triangulation of the complement of the unknot, an open solid torus, by two
tetrahedra, as a triangulation of the space that they glue; all vertices are ideal.  The sides of
the first tetrahedron opposite to `0` and `1` are folded onto each other along the edge `{2, 3}`;
its sides opposite to `2` and `3` are glued to sides of the second tetrahedron, whose two other
sides are glued to each other. -/
def unknotComplement :
    GluedTetrahedra (GluedSpace unknotComplementSide unknotComplementPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := unknotComplementSide
  perm := unknotComplementPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

namespace unknotComplement

/-- Whether an edge of a tetrahedron is the edge `{2, 3}` of the first tetrahedron, along which
two of its sides are folded. -/
def isFold (x : Bool × TetEdge) : Bool :=
  !x.1 && decide (x.2.1 = {2, 3})

/-- A gluing step neither leaves nor reaches the edge of the fold. -/
theorem isFold_step : ∀ (f : Fin 4) (t t' : Bool) (s s' : TetEdge),
    t = (unknotComplementSide (f, false)).1 → (unknotComplementSide (f, false)).2 ∉ s.1 →
    t' = (unknotComplementSide (f, true)).1 → s'.1 = s.1.image (unknotComplementPerm f) →
    isFold (t, s) = isFold (t', s') := by
  decide

/-- One step of a walk along the gluings, from an edge of a tetrahedron other than the edge of the
fold towards the edge `{0, 1}` of the first tetrahedron. -/
def walk (x : Bool × TetEdge) : Bool × TetEdge :=
  if x.1 then
    if x.2.1 = {2, 3} then (true, TetEdge.mk' 1 3 (by decide))
    else if x.2.1 = {1, 3} then (true, TetEdge.mk' 0 1 (by decide))
    else if x.2.1 = {1, 2} then (true, TetEdge.mk' 0 3 (by decide))
    else if x.2.1 = {0, 2} then (false, TetEdge.mk' 0 2 (by decide))
    else (false, TetEdge.mk' 0 1 (by decide))
  else
    if x.2.1 = {0, 2} then (false, TetEdge.mk' 1 2 (by decide))
    else if x.2.1 = {0, 3} then (false, TetEdge.mk' 1 3 (by decide))
    else if x.2.1 = {1, 2} then (true, TetEdge.mk' 2 3 (by decide))
    else if x.2.1 = {1, 3} then (true, TetEdge.mk' 1 2 (by decide))
    else x

/-- A step of the walk does not change the edge of the triangulation. -/
theorem edge_walk (x : Bool × TetEdge) :
    unknotComplement.edge (walk x).1 (walk x).2 = unknotComplement.edge x.1 x.2 := by
  have h : ∀ x : Bool × TetEdge, walk x = x ∨
      (∃ f : Fin 4, x.1 = (unknotComplementSide (f, false)).1 ∧
        (unknotComplementSide (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (unknotComplementSide (f, true)).1 ∧
          (walk x).2.1 = x.2.1.image (unknotComplementPerm f)) ∨
      ∃ f : Fin 4, (walk x).1 = (unknotComplementSide (f, false)).1 ∧
        (unknotComplementSide (f, false)).2 ∉ (walk x).2.1 ∧
          x.1 = (unknotComplementSide (f, true)).1 ∧
            x.2.1 = (walk x).2.1.image (unknotComplementPerm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Iterating the walk does not change the edge of the triangulation. -/
theorem edge_walk_iterate (k : ℕ) (x : Bool × TetEdge) :
    unknotComplement.edge (walk^[k] x).1 (walk^[k] x).2 = unknotComplement.edge x.1 x.2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, edge_walk]

/-- The walk reaches the edge `{0, 1}` of the first tetrahedron from every edge other than the
edge of the fold. -/
theorem walk_reaches : ∀ x : Bool × TetEdge, ∃ k : Fin 7, walk^[k] x =
    (false, if isFold x then TetEdge.mk' 2 3 (by decide) else TetEdge.mk' 0 1 (by decide)) := by
  decide +kernel

/-- The triangulation of the complement of the unknot has two edges: the edge of the fold, carried
by the edge `{2, 3}` of the first tetrahedron alone, and the class of the eleven other edges of the
two tetrahedra.  The equivalence sends the edge of the fold to `true`. -/
def edgeEquiv : unknotComplement.Edge ≃ Bool :=
  quotEquivOfLabel (r := unknotComplement.EdgeStep) isFold
    (fun b => (false, if b then TetEdge.mk' 2 3 (by decide) else TetEdge.mk' 0 1 (by decide)))
    (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
      exact isFold_step f t t' s s' h1 h2 h3 h4)
    (by decide)
    (by
      intro x
      obtain ⟨k, hk⟩ := walk_reaches x
      have h := edge_walk_iterate k x
      rw [hk] at h
      exact h.symm)

/-- The triangulation of the complement of the unknot, an ideal triangulation, has no vertices. -/
theorem card_vertex : Nat.card unknotComplement.Vertex = 0 := by
  have : IsEmpty unknotComplement.Vertex :=
    ⟨fun v => by induction v using Quot.ind with | _ x => exact x.2 trivial⟩
  exact Nat.card_of_isEmpty

/-- The colouring with the colour `b` on the edge of the fold and the colour `a` on the other
edge. -/
def colouring (a b : ℕ) : unknotComplement.Edge → ℕ :=
  fun e => if edgeEquiv e then b else a

/-- Every colouring is given by its two colours. -/
theorem eq_colouring (c : unknotComplement.Edge → ℕ) :
    c = colouring (c (edgeEquiv.symm false)) (c (edgeEquiv.symm true)) := by
  funext e
  obtain ⟨b, rfl⟩ := edgeEquiv.symm.surjective e
  cases b <;> simp [colouring]

theorem colouring_symm_false (a b : ℕ) : colouring a b (edgeEquiv.symm false) = a := by
  simp [colouring]

theorem colouring_symm_true (a b : ℕ) : colouring a b (edgeEquiv.symm true) = b := by
  simp [colouring]

/-- A colouring has even values exactly when its two colours are even. -/
theorem forall_even_colouring (a b : ℕ) :
    (∀ e, Even (colouring a b e)) ↔ Even a ∧ Even b := by
  constructor
  · intro h
    have h1 := h (edgeEquiv.symm false)
    have h2 := h (edgeEquiv.symm true)
    rw [colouring_symm_false] at h1
    rw [colouring_symm_true] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨ha, hb⟩ e
    unfold colouring
    split_ifs
    exacts [hb, ha]

/-- A product over the two edges of the triangulation. -/
theorem prod_edge {M : Type*} [CommMonoid M] (F : unknotComplement.Edge → M) :
    ∏ e : unknotComplement.Edge, F e = F (edgeEquiv.symm false) * F (edgeEquiv.symm true) := by
  rw [← Equiv.prod_comp edgeEquiv.symm, Fintype.prod_bool, mul_comm]

/-- A product over the two tetrahedra of the triangulation. -/
theorem prod_tet {M : Type*} [CommMonoid M] (G : unknotComplement.Tet → M) :
    ∏ t : unknotComplement.Tet, G t = G true * G false :=
  Fintype.prod_bool (α := M) G

/-- A product over the four faces of the triangulation. -/
theorem prod_face {M : Type*} [CommMonoid M] (G : unknotComplement.Face → M) :
    ∏ f : unknotComplement.Face, G f =
      G (0 : Fin 4) * G (1 : Fin 4) * G (2 : Fin 4) * G (3 : Fin 4) :=
  Fin.prod_univ_four (M := M) G

/-- The colours of the three edges of the sides of the two tetrahedra: `(a, a, b)` on the two
sides of the first tetrahedron that are folded onto each other and `(a, a, a)` on the six other
sides. -/
theorem sideColours_colouring (a b : ℕ) :
    unknotComplement.sideColours (colouring a b) (false, 0) = (a, a, b) ∧
    unknotComplement.sideColours (colouring a b) (false, 1) = (a, a, b) ∧
    unknotComplement.sideColours (colouring a b) (false, 2) = (a, a, a) ∧
    unknotComplement.sideColours (colouring a b) (false, 3) = (a, a, a) ∧
    ∀ i : Fin 4, unknotComplement.sideColours (colouring a b) (true, i) = (a, a, a) :=
  ⟨rfl, rfl, rfl, rfl, fun i => by fin_cases i <;> rfl⟩

/-- A colouring with the colours `a` and `b` is admissible at the level `r` exactly when the
triples `(a, a, b)` and `(a, a, a)` are admissible. -/
theorem colouring_mem_admissibleColourings (r a b : ℕ) :
    colouring a b ∈ unknotComplement.admissibleColourings r ↔
      Admissible r a a b ∧ Admissible r a a a := by
  classical
  obtain ⟨h0, h1, h2, h3, ht⟩ := sideColours_colouring a b
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    have k0 := h (false, 0)
    have k2 := h (false, 2)
    rw [h0] at k0
    rw [h2] at k2
    exact ⟨k0, k2⟩
  · rintro ⟨k0, k2⟩
    refine ⟨fun e => ?_, ?_⟩
    · have ha := k0.1
      have hb := k0.2.2.1
      unfold colouring
      split_ifs <;> omega
    · rintro ⟨t, i⟩
      cases t
      · fin_cases i
        · change Admissible r (unknotComplement.sideColours (colouring a b) (false, 0)).1 _ _
          rw [h0]
          exact k0
        · change Admissible r (unknotComplement.sideColours (colouring a b) (false, 1)).1 _ _
          rw [h1]
          exact k0
        · change Admissible r (unknotComplement.sideColours (colouring a b) (false, 2)).1 _ _
          rw [h2]
          exact k2
        · change Admissible r (unknotComplement.sideColours (colouring a b) (false, 3)).1 _ _
          rw [h3]
          exact k2
      · rw [ht i]
        exact k2

/-- A sum over the admissible colourings is a sum over the pairs of colours `(a, b)` with
`(a, a, b)` and `(a, a, a)` admissible. -/
theorem sum_admissibleColourings {M : Type*} [AddCommMonoid M] (r : ℕ)
    (F : (unknotComplement.Edge → ℕ) → M) :
    ∑ c ∈ unknotComplement.admissibleColourings r, F c =
      ∑ a ∈ Finset.range (r - 1), ∑ b ∈ Finset.range (r - 1),
        if Admissible r a a b ∧ Admissible r a a a then F (colouring a b) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => (c (edgeEquiv.symm false), c (edgeEquiv.symm true)))
    (fun p => colouring p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [eq_colouring c, colouring_mem_admissibleColourings] at hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hc.1.1; omega, by have := hc.1.2.2.1; omega⟩, hc⟩
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact (colouring_mem_admissibleColourings r p.1 p.2).2 hp.2
  · intro c _
    exact (eq_colouring c).symm
  · intro p _
    simp [colouring_symm_false, colouring_symm_true]
  · intro c _
    rw [← eq_colouring c]

variable {K : Type*} [Field K]

/-- The weight of a colouring: two edges, two tetrahedra, of which the first has the colour `b` on
one edge, and four faces, of which the first has the colours `(a, a, b)`. -/
theorem kauffmanLinsWeight_colouring (A : Kˣ) (a b : ℕ) :
    unknotComplement.kauffmanLinsWeight A (colouring a b) =
      ((-1) ^ a * qInt (A ^ 2) (a + 1)) * ((-1) ^ b * qInt (A ^ 2) (b + 1)) *
        (tet A a a a a a a * tet A a a a b a a) /
          (theta A a a b * theta A a a a * theta A a a a * theta A a a a) := by
  have k0 : unknotComplement.sideColours (colouring a b)
      (unknotComplement.side ((0 : Fin 4), false)) = (a, a, b) := rfl
  have k1 : unknotComplement.sideColours (colouring a b)
      (unknotComplement.side ((1 : Fin 4), false)) = (a, a, a) := rfl
  have k2 : unknotComplement.sideColours (colouring a b)
      (unknotComplement.side ((2 : Fin 4), false)) = (a, a, a) := rfl
  have k3 : unknotComplement.sideColours (colouring a b)
      (unknotComplement.side ((3 : Fin 4), false)) = (a, a, a) := rfl
  have c23 : unknotComplement.colour (colouring a b) false 2 3 (by decide) = b := rfl
  have c01 : unknotComplement.colour (colouring a b) false 0 1 (by decide) = a := rfl
  have c02 : unknotComplement.colour (colouring a b) false 0 2 (by decide) = a := rfl
  have c12 : unknotComplement.colour (colouring a b) false 1 2 (by decide) = a := rfl
  have c13 : unknotComplement.colour (colouring a b) false 1 3 (by decide) = a := rfl
  have c03 : unknotComplement.colour (colouring a b) false 0 3 (by decide) = a := rfl
  have ct : ∀ (i j : Fin 4) (h : i ≠ j),
      unknotComplement.colour (colouring a b) true i j h = a := fun _ _ _ => rfl
  simp only [GluedTetrahedra.kauffmanLinsWeight, prod_edge, colouring_symm_false,
    colouring_symm_true, prod_tet, prod_face, k0, k1, k2, k3, c23, c01, c02, c12, c13, c03, ct]

/-- At the level `3` the only admissible colouring of the triangulation of the complement of the
unknot is zero, and its state sum is `1` for every `A`. -/
theorem turaevViro_level_three (A : Kˣ) : unknotComplement.turaevViro 3 A = 1 := by
  rw [turaevViro, card_vertex, pow_zero, one_mul, sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  rw [kauffmanLinsWeight_colouring]
  simp [theta, tet, Fin.prod_univ_succ]

/-- At the level `3` the `SO(3)` state sum of the triangulation of the complement of the unknot
is `1` for every `A`. -/
theorem turaevViroSO3_level_three (A : Kˣ) : unknotComplement.turaevViroSO3 3 A = 1 := by
  rw [turaevViroSO3, card_vertex, pow_zero, one_mul, Finset.sum_filter,
    sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, forall_even_colouring, and_true]
  rw [kauffmanLinsWeight_colouring]
  simp [theta, tet, Fin.prod_univ_succ]

/-- At a primitive tenth root of unity `A`, where `[5] = 0`, `[4] = -1` and `[3] = -[2]`, the three
admissible colourings of the triangulation of the complement of the unknot at the level `5`, with
the colours `(0, 0)`, `(2, 0)` and `(2, 2)`, have the weights `1`, `-1 / [2]²` and `1 / [2]²`. -/
theorem kauffmanLinsWeight_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    unknotComplement.kauffmanLinsWeight A (colouring 0 0) = 1 ∧
      unknotComplement.kauffmanLinsWeight A (colouring 2 0) = -1 / qInt (A ^ 2) 2 ^ 2 ∧
      unknotComplement.kauffmanLinsWeight A (colouring 2 2) = 1 / qInt (A ^ 2) 2 ^ 2 := by
  have hv : (A ^ 2) ^ 5 = 1 := by rw [← pow_mul]; exact hA.pow_eq_one
  have hne : ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 :=
    val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (r := 5) (by norm_num) hA
  have q5 : qInt (A ^ 2) 5 = (0 : K) := qInt_natCast_eq_zero_of_pow_eq_one hv hne
  have q4 : qInt (A ^ 2) 4 = (-1 : K) := by
    have h := qInt_natCast_sub_of_pow_eq_one hv hne 1
    rw [qInt_one] at h
    exact h
  have q3 : qInt (A ^ 2) 3 = -qInt (A ^ 2) 2 := qInt_natCast_sub_of_pow_eq_one hv hne 2
  have h2 : qInt (A ^ 2) 2 ≠ (0 : K) := by
    intro h
    have hx := qInt_two_mul (v := A ^ 2) (R := K) 2
    rw [show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl, q3, qInt_one, h] at hx
    norm_num at hx
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, Fin.prod_univ_succ]
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp

/-- At a primitive tenth root of unity the state sum at the level `5` of the triangulation of the
complement of the unknot is `1`: the weights of the colourings `(2, 0)` and `(2, 2)` cancel. -/
theorem turaevViro_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    unknotComplement.turaevViro 5 A = 1 := by
  obtain ⟨w00, w20, w22⟩ := kauffmanLinsWeight_level_five hA
  rw [turaevViro, card_vertex, pow_zero, one_mul, sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  rw [w00, w20, w22]
  ring

/-- At a primitive tenth root of unity the `SO(3)` state sum at the level `5` of the triangulation
of the complement of the unknot is `1`: its three admissible colourings have even colours. -/
theorem turaevViroSO3_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    unknotComplement.turaevViroSO3 5 A = 1 := by
  obtain ⟨w00, w20, w22⟩ := kauffmanLinsWeight_level_five hA
  rw [turaevViroSO3, card_vertex, pow_zero, one_mul, Finset.sum_filter,
    sum_admissibleColourings]
  simp only [forall_even_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  rw [w00, w20, w22]
  ring

end unknotComplement

end TuraevViro
