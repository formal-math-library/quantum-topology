/-
An ideal triangulation of the complement of the Hopf link by three tetrahedra.
-/
import Canon.Lemmas.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An ideal triangulation of the complement of the Hopf link

The complement of the Hopf link in the 3-sphere is the product of a torus and an open interval.
The gluing `TuraevViro.hopfLinkComplement` of three tetrahedra with all vertices ideal triangulates
it: two sides of the first tetrahedron are folded onto each other along their common edge, its two
other sides are glued to a side of the second and to a side of the third tetrahedron, and the
three remaining sides of the second tetrahedron are glued to those of the third.  The gluing has
two classes of vertices, whose links are tori, and three edges; the loops of its dual complex
generate a free abelian group of rank two.

This file determines its edges and its admissible colourings, and computes its Turaev–Viro state
sums at the levels `3` and `5`: the state sum over all colours is `2` and `4`, and the state sum
over the even colours is `1` and `2`.
-/

namespace TuraevViro

open QuantumGroup GluedTetrahedra

/-- The gluing maps of the six faces of the triangulation of the complement of the Hopf link: four
transpositions of the vertices and two cyclic permutations. -/
def hopfLinkComplementPerm (f : Fin 6) : Equiv.Perm (Fin 4) where
  toFun := ![![1, 0, 2, 3], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![1, 3, 0, 2],
    ![3, 0, 1, 2]] f
  invFun := ![![1, 0, 2, 3], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![2, 0, 3, 1],
    ![1, 2, 3, 0]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the six faces of the triangulation of the complement of the Hopf link.  The first
face consists of the sides of the first tetrahedron opposite to its vertices `0` and `1`; the
second and the third face join its sides opposite to `2` and `3` to the side of the second
tetrahedron opposite to `3` and to the side of the third tetrahedron opposite to `2`; the three
last faces join the sides of the second tetrahedron opposite to `0`, `1`, `2` to the sides of the
third tetrahedron opposite to `0`, `3`, `1`. -/
def hopfLinkComplementSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := match p with
    | (0, false) => (0, 0)
    | (0, true) => (0, 1)
    | (1, false) => (0, 2)
    | (1, true) => (1, 3)
    | (2, false) => (0, 3)
    | (2, true) => (2, 2)
    | (3, false) => (1, 0)
    | (3, true) => (2, 0)
    | (4, false) => (1, 1)
    | (4, true) => (2, 3)
    | (5, false) => (1, 2)
    | (5, true) => (2, 1)
  invFun q := match q with
    | (0, 0) => (0, false)
    | (0, 1) => (0, true)
    | (0, 2) => (1, false)
    | (1, 3) => (1, true)
    | (0, 3) => (2, false)
    | (2, 2) => (2, true)
    | (1, 0) => (3, false)
    | (2, 0) => (3, true)
    | (1, 1) => (4, false)
    | (2, 3) => (4, true)
    | (1, 2) => (5, false)
    | (2, 1) => (5, true)
  left_inv := by decide
  right_inv := by decide

/-- An ideal triangulation of the complement of the Hopf link, the product of a torus and an open
interval, by three tetrahedra, as a triangulation of the space that they glue; all vertices are
ideal.  The sides of the first tetrahedron opposite to `0` and `1` are folded onto each other along
the edge `{2, 3}`; its sides opposite to `2` and `3` are glued to a side of the second and to a
side of the third tetrahedron, and the three other sides of the second tetrahedron are glued to
those of the third.  The vertex `3` of the second tetrahedron and the vertex `2` of the third form
one of the two classes of vertices. -/
def hopfLinkComplement :
    GluedTetrahedra (GluedSpace hopfLinkComplementSide hopfLinkComplementPerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := hopfLinkComplementSide
  perm := hopfLinkComplementPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

namespace hopfLinkComplement

/-- The label of an edge of a tetrahedron: `1` on the edge `{2, 3}` of the first tetrahedron, along
which two of its sides are folded; `2` on the edges of the second tetrahedron at its vertex `3`
and on the edges of the third tetrahedron at its vertex `2`, which join the two classes of
vertices; and `0` on the other edges. -/
def label (x : Fin 3 × TetEdge) : Fin 3 :=
  if x.1 = 0 then (if x.2.1 = {2, 3} then 1 else 0)
  else if x.1 = 1 then (if 3 ∈ x.2.1 then 2 else 0)
  else (if 2 ∈ x.2.1 then 2 else 0)

/-- A gluing step does not change the label of an edge. -/
theorem label_step : ∀ (f : Fin 6) (t t' : Fin 3) (s s' : TetEdge),
    t = (hopfLinkComplementSide (f, false)).1 → (hopfLinkComplementSide (f, false)).2 ∉ s.1 →
    t' = (hopfLinkComplementSide (f, true)).1 → s'.1 = s.1.image (hopfLinkComplementPerm f) →
    label (t, s) = label (t', s') := by
  decide +kernel

/-- The edge of a tetrahedron chosen in each of the three classes. -/
def representative (i : Fin 3) : Fin 3 × TetEdge :=
  ![(0, TetEdge.mk' 0 1 (by decide)), (0, TetEdge.mk' 2 3 (by decide)),
    (1, TetEdge.mk' 0 3 (by decide))] i

/-- One step of a walk along the gluings, from an edge of a tetrahedron towards the chosen edge
with the same label. -/
def walk (x : Fin 3 × TetEdge) : Fin 3 × TetEdge :=
  if x.1 = 0 then
    if x.2.1 = {0, 2} then (2, TetEdge.mk' 0 3 (by decide))
    else if x.2.1 = {0, 3} then (1, TetEdge.mk' 0 2 (by decide))
    else if x.2.1 = {1, 2} then (0, TetEdge.mk' 0 2 (by decide))
    else if x.2.1 = {1, 3} then (0, TetEdge.mk' 0 3 (by decide))
    else x
  else if x.1 = 1 then
    if x.2.1 = {0, 1} then (0, TetEdge.mk' 0 1 (by decide))
    else if x.2.1 = {0, 2} then (2, TetEdge.mk' 0 1 (by decide))
    else if x.2.1 = {1, 2} then (0, TetEdge.mk' 1 3 (by decide))
    else if x.2.1 = {1, 3} then (2, TetEdge.mk' 1 2 (by decide))
    else if x.2.1 = {2, 3} then (2, TetEdge.mk' 2 3 (by decide))
    else x
  else
    if x.2.1 = {0, 1} then (0, TetEdge.mk' 0 1 (by decide))
    else if x.2.1 = {0, 2} then (1, TetEdge.mk' 1 3 (by decide))
    else if x.2.1 = {0, 3} then (1, TetEdge.mk' 0 1 (by decide))
    else if x.2.1 = {1, 2} then (1, TetEdge.mk' 0 3 (by decide))
    else if x.2.1 = {1, 3} then (0, TetEdge.mk' 1 2 (by decide))
    else (1, TetEdge.mk' 0 3 (by decide))

/-- A step of the walk does not change the edge of the triangulation. -/
theorem edge_walk (x : Fin 3 × TetEdge) :
    hopfLinkComplement.edge (walk x).1 (walk x).2 = hopfLinkComplement.edge x.1 x.2 := by
  have h : ∀ x : Fin 3 × TetEdge, walk x = x ∨
      (∃ f : Fin 6, x.1 = (hopfLinkComplementSide (f, false)).1 ∧
        (hopfLinkComplementSide (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (hopfLinkComplementSide (f, true)).1 ∧
          (walk x).2.1 = x.2.1.image (hopfLinkComplementPerm f)) ∨
      ∃ f : Fin 6, (walk x).1 = (hopfLinkComplementSide (f, false)).1 ∧
        (hopfLinkComplementSide (f, false)).2 ∉ (walk x).2.1 ∧
          x.1 = (hopfLinkComplementSide (f, true)).1 ∧
            x.2.1 = (walk x).2.1.image (hopfLinkComplementPerm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Iterating the walk does not change the edge of the triangulation. -/
theorem edge_walk_iterate (k : ℕ) (x : Fin 3 × TetEdge) :
    hopfLinkComplement.edge (walk^[k] x).1 (walk^[k] x).2 = hopfLinkComplement.edge x.1 x.2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, edge_walk]

/-- The walk reaches the chosen edge with the same label from every edge of a tetrahedron. -/
theorem walk_reaches :
    ∀ x : Fin 3 × TetEdge, ∃ k : Fin 6, walk^[k] x = representative (label x) := by
  decide +kernel

/-- The triangulation of the complement of the Hopf link has three edges: the class of eleven
edges of the tetrahedra with the label `0`, the edge of the fold, carried by the edge `{2, 3}` of
the first tetrahedron alone, and the class of the six edges with the label `2`, which join the two
classes of vertices. -/
def edgeEquiv : hopfLinkComplement.Edge ≃ Fin 3 :=
  quotEquivOfLabel (r := hopfLinkComplement.EdgeStep) label representative
    (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
      exact label_step f t t' s s' h1 h2 h3 h4)
    (by decide)
    (by
      intro x
      obtain ⟨k, hk⟩ := walk_reaches x
      have h := edge_walk_iterate k x
      rw [hk] at h
      exact h.symm)

/-- The triangulation of the complement of the Hopf link, an ideal triangulation, has no
vertices. -/
theorem card_vertex : Nat.card hopfLinkComplement.Vertex = 0 := by
  have : IsEmpty hopfLinkComplement.Vertex :=
    ⟨fun v => by induction v using Quot.ind with | _ x => exact x.2 trivial⟩
  exact Nat.card_of_isEmpty

/-- The colouring with the colour `a` on the edge with the label `0`, the colour `b` on the edge of
the fold and the colour `c` on the edge that joins the two classes of vertices. -/
def colouring (a b c : ℕ) : hopfLinkComplement.Edge → ℕ :=
  fun e => ![a, b, c] (edgeEquiv e)

/-- Every colouring is given by its three colours. -/
theorem eq_colouring (g : hopfLinkComplement.Edge → ℕ) :
    g = colouring (g (edgeEquiv.symm 0)) (g (edgeEquiv.symm 1)) (g (edgeEquiv.symm 2)) := by
  funext e
  obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
  fin_cases i <;> simp [colouring]

theorem colouring_symm_zero (a b c : ℕ) : colouring a b c (edgeEquiv.symm 0) = a := by
  simp [colouring]

theorem colouring_symm_one (a b c : ℕ) : colouring a b c (edgeEquiv.symm 1) = b := by
  simp [colouring]

theorem colouring_symm_two (a b c : ℕ) : colouring a b c (edgeEquiv.symm 2) = c := by
  simp [colouring]

/-- A colouring has even values exactly when its three colours are even. -/
theorem forall_even_colouring (a b c : ℕ) :
    (∀ e, Even (colouring a b c e)) ↔ Even a ∧ Even b ∧ Even c := by
  constructor
  · intro h
    have h0 := h (edgeEquiv.symm 0)
    have h1 := h (edgeEquiv.symm 1)
    have h2 := h (edgeEquiv.symm 2)
    rw [colouring_symm_zero] at h0
    rw [colouring_symm_one] at h1
    rw [colouring_symm_two] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨ha, hb, hc⟩ e
    obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
    fin_cases i <;> simp [colouring] <;> assumption

/-- A product over the three edges of the triangulation. -/
theorem prod_edge {M : Type*} [CommMonoid M] (F : hopfLinkComplement.Edge → M) :
    ∏ e : hopfLinkComplement.Edge, F e =
      F (edgeEquiv.symm 0) * F (edgeEquiv.symm 1) * F (edgeEquiv.symm 2) := by
  rw [← Equiv.prod_comp edgeEquiv.symm, Fin.prod_univ_three]

/-- A product over the three tetrahedra of the triangulation. -/
theorem prod_tet {M : Type*} [CommMonoid M] (G : hopfLinkComplement.Tet → M) :
    ∏ t : hopfLinkComplement.Tet, G t = G (0 : Fin 3) * G (1 : Fin 3) * G (2 : Fin 3) :=
  Fin.prod_univ_three (M := M) G

/-- A product over the six faces of the triangulation. -/
theorem prod_face {M : Type*} [CommMonoid M] (G : hopfLinkComplement.Face → M) :
    ∏ f : hopfLinkComplement.Face, G f =
      G (0 : Fin 6) * G (1 : Fin 6) * G (2 : Fin 6) * G (3 : Fin 6) * G (4 : Fin 6) *
        G (5 : Fin 6) :=
  Fin.prod_univ_six (M := M) G

/-- The colours of the three edges of the sides of the three tetrahedra: `(a, a, b)` on the two
sides of the first tetrahedron that are folded onto each other, `(a, a, a)` on its two other sides
and on the sides glued to them, and `a`, `c`, `c` on the six sides that form the faces between the
second and the third tetrahedron. -/
theorem sideColours_colouring (a b c : ℕ) :
    hopfLinkComplement.sideColours (colouring a b c) ((0 : Fin 3), 0) = (a, a, b) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((0 : Fin 3), 1) = (a, a, b) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((0 : Fin 3), 2) = (a, a, a) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((0 : Fin 3), 3) = (a, a, a) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((1 : Fin 3), 0) = (a, c, c) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((1 : Fin 3), 1) = (a, c, c) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((1 : Fin 3), 2) = (a, c, c) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((1 : Fin 3), 3) = (a, a, a) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((2 : Fin 3), 0) = (c, a, c) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((2 : Fin 3), 1) = (c, a, c) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((2 : Fin 3), 2) = (a, a, a) ∧
    hopfLinkComplement.sideColours (colouring a b c) ((2 : Fin 3), 3) = (a, c, c) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A colouring with the colours `a`, `b`, `c` is admissible at the level `r` exactly when the
triples `(a, a, b)`, `(a, a, a)` and `(a, c, c)` are admissible. -/
theorem colouring_mem_admissibleColourings (r a b c : ℕ) :
    colouring a b c ∈ hopfLinkComplement.admissibleColourings r ↔
      Admissible r a a b ∧ Admissible r a a a ∧ Admissible r a c c := by
  classical
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩ :=
    sideColours_colouring a b c
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    have k0 := h ((0 : Fin 3), 0)
    have k2 := h ((0 : Fin 3), 2)
    have k3 := h ((1 : Fin 3), 0)
    rw [h00] at k0
    rw [h02] at k2
    rw [h10] at k3
    exact ⟨k0, k2, k3⟩
  · rintro ⟨k0, k2, k3⟩
    have k4 : Admissible r c a c := by
      simp only [Admissible, Nat.even_iff] at k3 ⊢
      omega
    refine ⟨fun e => ?_, ?_⟩
    · have ha := k0.1
      have hb := k0.2.2.1
      have hc := k3.2.1
      obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
      fin_cases i <;> simp [colouring] <;> omega
    · have key : ∀ (x : Fin 3 × Fin 4) (u v w : ℕ),
          hopfLinkComplement.sideColours (colouring a b c) x = (u, v, w) → Admissible r u v w →
            Admissible r (hopfLinkComplement.sideColours (colouring a b c) x).1
              (hopfLinkComplement.sideColours (colouring a b c) x).2.1
              (hopfLinkComplement.sideColours (colouring a b c) x).2.2 := by
        intro x u v w hx h
        rw [hx]
        exact h
      rintro ⟨t, i⟩
      fin_cases t <;> fin_cases i
      exacts [key _ _ _ _ h00 k0, key _ _ _ _ h01 k0, key _ _ _ _ h02 k2, key _ _ _ _ h03 k2,
        key _ _ _ _ h10 k3, key _ _ _ _ h11 k3, key _ _ _ _ h12 k3, key _ _ _ _ h13 k2,
        key _ _ _ _ h20 k4, key _ _ _ _ h21 k4, key _ _ _ _ h22 k2, key _ _ _ _ h23 k3]

/-- A sum over the admissible colourings is a sum over the triples of colours `(a, b, c)` with
`(a, a, b)`, `(a, a, a)` and `(a, c, c)` admissible. -/
theorem sum_admissibleColourings {M : Type*} [AddCommMonoid M] (r : ℕ)
    (F : (hopfLinkComplement.Edge → ℕ) → M) :
    ∑ g ∈ hopfLinkComplement.admissibleColourings r, F g =
      ∑ a ∈ Finset.range (r - 1), ∑ b ∈ Finset.range (r - 1), ∑ c ∈ Finset.range (r - 1),
        if Admissible r a a b ∧ Admissible r a a a ∧ Admissible r a c c then
          F (colouring a b c) else 0 := by
  have hR : (∑ a ∈ Finset.range (r - 1), ∑ b ∈ Finset.range (r - 1), ∑ c ∈ Finset.range (r - 1),
      if Admissible r a a b ∧ Admissible r a a a ∧ Admissible r a c c then
        F (colouring a b c) else 0) =
      ∑ p ∈ Finset.range (r - 1) ×ˢ Finset.range (r - 1) ×ˢ Finset.range (r - 1),
        if Admissible r p.1 p.1 p.2.1 ∧ Admissible r p.1 p.1 p.1 ∧ Admissible r p.1 p.2.2 p.2.2
          then F (colouring p.1 p.2.1 p.2.2) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product]
  rw [hR, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun g => (g (edgeEquiv.symm 0), g (edgeEquiv.symm 1), g (edgeEquiv.symm 2)))
    (fun p => colouring p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [eq_colouring g, colouring_mem_admissibleColourings] at hg
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hg.1.1; omega, by have := hg.1.2.2.1; omega,
      by have := hg.2.2.2.1; omega⟩, hg⟩
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact (colouring_mem_admissibleColourings r p.1 p.2.1 p.2.2).2 hp.2
  · intro g _
    exact (eq_colouring g).symm
  · intro p _
    simp [colouring_symm_zero, colouring_symm_one, colouring_symm_two]
  · intro g _
    rw [← eq_colouring g]

variable {K : Type*} [Field K]

/-- The weight of a colouring: three edges, three tetrahedra and six faces, of which the first has
the colours `(a, a, b)`, the next two `(a, a, a)` and the last three `(a, c, c)`. -/
theorem kauffmanLinsWeight_colouring (A : Kˣ) (a b c : ℕ) :
    hopfLinkComplement.kauffmanLinsWeight A (colouring a b c) =
      ((-1) ^ a * qInt (A ^ 2) (a + 1)) * ((-1) ^ b * qInt (A ^ 2) (b + 1)) *
          ((-1) ^ c * qInt (A ^ 2) (c + 1)) *
        (tet A a a a b a a * tet A a a a c c c * tet A a c c c a a) /
          (theta A a a b * theta A a a a * theta A a a a * theta A a c c * theta A a c c *
            theta A a c c) := by
  have k0 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((0 : Fin 6), false)) = (a, a, b) := rfl
  have k1 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((1 : Fin 6), false)) = (a, a, a) := rfl
  have k2 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((2 : Fin 6), false)) = (a, a, a) := rfl
  have k3 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((3 : Fin 6), false)) = (a, c, c) := rfl
  have k4 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((4 : Fin 6), false)) = (a, c, c) := rfl
  have k5 : hopfLinkComplement.sideColours (colouring a b c)
      (hopfLinkComplement.side ((5 : Fin 6), false)) = (a, c, c) := rfl
  have c001 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 0 1 (by decide) = a := rfl
  have c002 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 0 2 (by decide) = a := rfl
  have c012 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 1 2 (by decide) = a := rfl
  have c023 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 2 3 (by decide) = b := rfl
  have c013 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 1 3 (by decide) = a := rfl
  have c003 : hopfLinkComplement.colour (colouring a b c) (0 : Fin 3) 0 3 (by decide) = a := rfl
  have c101 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 0 1 (by decide) = a := rfl
  have c102 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 0 2 (by decide) = a := rfl
  have c112 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 1 2 (by decide) = a := rfl
  have c123 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 2 3 (by decide) = c := rfl
  have c113 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 1 3 (by decide) = c := rfl
  have c103 : hopfLinkComplement.colour (colouring a b c) (1 : Fin 3) 0 3 (by decide) = c := rfl
  have c201 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 0 1 (by decide) = a := rfl
  have c202 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 0 2 (by decide) = c := rfl
  have c212 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 1 2 (by decide) = c := rfl
  have c223 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 2 3 (by decide) = c := rfl
  have c213 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 1 3 (by decide) = a := rfl
  have c203 : hopfLinkComplement.colour (colouring a b c) (2 : Fin 3) 0 3 (by decide) = a := rfl
  simp only [GluedTetrahedra.kauffmanLinsWeight, prod_edge, colouring_symm_zero,
    colouring_symm_one, colouring_symm_two, prod_tet, prod_face, k0, k1, k2, k3, k4, k5,
    c001, c002, c012, c023, c013, c003, c101, c102, c112, c123, c113, c103,
    c201, c202, c212, c223, c213, c203]

/-- At the level `3` the triangulation of the complement of the Hopf link has two admissible
colourings, zero and the colouring with the colour `1` on the edge that joins the two classes of
vertices, both of weight `1`: its state sum is `2` for every `A` with `[2] ≠ 0`. -/
theorem turaevViro_level_three (A : Kˣ) (h : qInt (A ^ 2) 2 ≠ (0 : K)) :
    hopfLinkComplement.turaevViro 3 A = 2 := by
  rw [turaevViro, card_vertex, pow_zero, one_mul, sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  rw [kauffmanLinsWeight_colouring, kauffmanLinsWeight_colouring]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  field_simp
  norm_num

/-- At the level `3` the `SO(3)` state sum of the triangulation of the complement of the Hopf link
is `1` for every `A`: zero is the only admissible colouring with even colours. -/
theorem turaevViroSO3_level_three (A : Kˣ) : hopfLinkComplement.turaevViroSO3 3 A = 1 := by
  rw [turaevViroSO3, card_vertex, pow_zero, one_mul, Finset.sum_filter,
    sum_admissibleColourings]
  simp only [forall_even_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  rw [kauffmanLinsWeight_colouring]
  simp [theta, tet, Fin.prod_univ_succ]

/-- At a primitive tenth root of unity `A`, where `[5] = 0`, `[4] = -1` and `[3] = -[2]`, the eight
admissible colourings of the triangulation of the complement of the Hopf link at the level `5`
have the following weights: `1` for the four colourings `(0, 0, c)` with `c ≤ 3`, `-1 / [2]³` for
`(2, 0, 1)` and `(2, 0, 2)`, and `1 / [2]³` for `(2, 2, 1)` and `(2, 2, 2)`. -/
theorem kauffmanLinsWeight_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    (∀ c < 4, hopfLinkComplement.kauffmanLinsWeight A (colouring 0 0 c) = 1) ∧
      hopfLinkComplement.kauffmanLinsWeight A (colouring 2 0 1) = -1 / qInt (A ^ 2) 2 ^ 3 ∧
      hopfLinkComplement.kauffmanLinsWeight A (colouring 2 0 2) = -1 / qInt (A ^ 2) 2 ^ 3 ∧
      hopfLinkComplement.kauffmanLinsWeight A (colouring 2 2 1) = 1 / qInt (A ^ 2) 2 ^ 3 ∧
      hopfLinkComplement.kauffmanLinsWeight A (colouring 2 2 2) = 1 / qInt (A ^ 2) 2 ^ 3 := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    interval_cases c
    · rw [kauffmanLinsWeight_colouring]
      simp [theta, tet, Fin.prod_univ_succ]
    · rw [kauffmanLinsWeight_colouring]
      simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
      field_simp
    · rw [kauffmanLinsWeight_colouring]
      simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
      field_simp
    · rw [kauffmanLinsWeight_colouring]
      simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
      field_simp
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp
  · rw [kauffmanLinsWeight_colouring]
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp

/-- At a primitive tenth root of unity the state sum at the level `5` of the triangulation of the
complement of the Hopf link is `4`: the four colourings `(0, 0, c)` have the weight `1` and the
weights of the four other admissible colourings cancel in pairs. -/
theorem turaevViro_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    hopfLinkComplement.turaevViro 5 A = 4 := by
  obtain ⟨w0, w201, w202, w221, w222⟩ := kauffmanLinsWeight_level_five hA
  rw [turaevViro, card_vertex, pow_zero, one_mul, sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  rw [w0 0 (by norm_num), w0 1 (by norm_num), w0 2 (by norm_num), w0 3 (by norm_num), w201, w202,
    w221, w222]
  ring

/-- At a primitive tenth root of unity the `SO(3)` state sum at the level `5` of the triangulation
of the complement of the Hopf link is `2`: the admissible colourings with even colours are
`(0, 0, 0)` and `(0, 0, 2)`, of weight `1`, and `(2, 0, 2)` and `(2, 2, 2)`, whose weights
cancel. -/
theorem turaevViroSO3_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    hopfLinkComplement.turaevViroSO3 5 A = 2 := by
  obtain ⟨w0, -, w202, -, w222⟩ := kauffmanLinsWeight_level_five hA
  rw [turaevViroSO3, card_vertex, pow_zero, one_mul, Finset.sum_filter,
    sum_admissibleColourings]
  simp only [forall_even_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  rw [w0 0 (by norm_num), w0 2 (by norm_num), w202, w222]
  ring

end hopfLinkComplement

end TuraevViro
