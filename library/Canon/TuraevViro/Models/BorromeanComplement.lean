/-
An ideal triangulation of the complement of the Borromean rings by eight tetrahedra.
-/
import Canon.Lemmas.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An ideal triangulation of the complement of the Borromean rings

The complement of the Borromean rings in the 3-sphere is the union of two octahedra with ideal
vertices `N`, `S` and `E₀, E₁, E₂, E₃`, the last four in cyclic order around the equator: each of
the eight faces `X Eᵢ Eᵢ₊₁` of the first octahedron, with `X` one of `N` and `S`, is glued to the
face of the second octahedron with the same vertices after a rotation by a third of a turn,
`X ↦ Eᵢ ↦ Eᵢ₊₁ ↦ X` for even `i` and in the other direction for odd `i` (Thurston).  Cutting
both octahedra into the four tetrahedra `N S Eᵢ Eᵢ₊₁` around the axis `N S` gives the gluing
`TuraevViro.borromeanComplement` of eight tetrahedra with all vertices ideal.  It has three classes
of vertices, whose links are tori, and eight edges: the two axes and six edges made of four edges
of the octahedra each.

This file determines its edges and its admissible colourings with even colours at the level `5`,
and computes its `SO(3)` state sum at the level `5` at a primitive tenth root of unity `A`:
it is `18 + 6 [2]`, where `[2] = A² + A⁻²`.
-/

namespace TuraevViro

open QuantumGroup GluedTetrahedra

/-- The gluing maps of the sixteen faces of the triangulation of the complement of the Borromean
rings: the first eight, inside the two octahedra, exchange the last two vertices, and the last
eight, between the two octahedra, are cyclic permutations of the four vertices. -/
def borromeanComplementPerm (f : Fin 16) : Equiv.Perm (Fin 4) where
  toFun :=
    ![![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2],
      ![0, 1, 3, 2], ![0, 1, 3, 2], ![2, 0, 3, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![1, 3, 0, 2],
      ![2, 0, 3, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![1, 3, 0, 2]] f
  invFun :=
    ![![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 3, 2],
      ![0, 1, 3, 2], ![0, 1, 3, 2], ![1, 3, 0, 2], ![3, 0, 1, 2], ![1, 2, 3, 0], ![2, 0, 3, 1],
      ![1, 3, 0, 2], ![3, 0, 1, 2], ![1, 2, 3, 0], ![2, 0, 3, 1]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the sixteen faces of the triangulation of the complement of the Borromean rings.
The tetrahedra `0, 1, 2, 3` are the tetrahedra `N S Eᵢ Eᵢ₊₁` of the first octahedron, with the
vertices in this order, and the tetrahedra `4, 5, 6, 7` are the tetrahedra `S N Eᵢ Eᵢ₊₁` of the
second.  The faces `0, …, 3` and `4, …, 7` join the side of a tetrahedron opposite to `Eᵢ` to the
side of the next tetrahedron of the same octahedron opposite to `Eᵢ₊₂`; the faces `8, …, 15` join
the sides of the tetrahedra of the first octahedron opposite to `S` and to `N` to the sides of the
tetrahedron of the second octahedron with the same vertices. -/
def borromeanComplementSide : Fin 16 × Bool ≃ Fin 8 × Fin 4 where
  toFun p :=
    cond p.2
      (![(1, 3), (2, 3), (3, 3), (0, 3), (5, 3), (6, 3), (7, 3), (4, 3), (4, 0), (4, 1), (5, 0),
          (5, 1), (6, 0), (6, 1), (7, 0), (7, 1)] p.1)
      (![(0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (0, 1), (0, 0), (1, 1),
          (1, 0), (2, 1), (2, 0), (3, 1), (3, 0)] p.1)
  invFun q :=
    ![![(9, false), (8, false), (0, false), (3, true)],
      ![(11, false), (10, false), (1, false), (0, true)],
      ![(13, false), (12, false), (2, false), (1, true)],
      ![(15, false), (14, false), (3, false), (2, true)],
      ![(8, true), (9, true), (4, false), (7, true)],
      ![(10, true), (11, true), (5, false), (4, true)],
      ![(12, true), (13, true), (6, false), (5, true)],
      ![(14, true), (15, true), (7, false), (6, true)]] q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- An ideal triangulation of the complement of the Borromean rings by eight tetrahedra, as a
triangulation of the space that they glue; all vertices are ideal.  Two octahedra with the vertices
`N`, `S` and `E₀, E₁, E₂, E₃` are cut into the tetrahedra `N S Eᵢ Eᵢ₊₁`, and each face
`X Eᵢ Eᵢ₊₁` of the first octahedron, with `X` one of `N` and `S`, is glued to the face of the
second with the same vertices by the rotation `X ↦ Eᵢ ↦ Eᵢ₊₁ ↦ X` for even `i` and by its inverse
for odd `i`. -/
def borromeanComplement :
    GluedTetrahedra
      (GluedSpace borromeanComplementSide borromeanComplementPerm fun _ _ => True) where
  Tet := Fin 8
  Face := Fin 16
  side := borromeanComplementSide
  perm := borromeanComplementPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

namespace borromeanComplement

/-- The place of an edge of a tetrahedron in the list `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}`,
`{1, 3}`, `{2, 3}`. -/
def slot (s : TetEdge) : Fin 6 :=
  if s.1 = {0, 1} then 0 else if s.1 = {0, 2} then 1 else if s.1 = {0, 3} then 2
  else if s.1 = {1, 2} then 3 else if s.1 = {1, 3} then 4 else 5

/-- The label of an edge of a tetrahedron: `0` and `7` on the axes `N S` of the first and of the
second octahedron; `1` and `5` on the edges of the first octahedron from `N` and `S` to `E₀` and to
`E₂`, and on the two edges of the equator of the second at the same vertex; `4` and `6` on the
edges of the second octahedron from `N` and `S` to `E₁` and to `E₃`, and on the two edges of the
equator of the first at the same vertex; `2` on the edges from `N` to `E₁`, `E₃` in the first
octahedron and to `E₀`, `E₂` in the second; `3` on the edges from `S` to the same vertices. -/
def label (x : Fin 8 × TetEdge) : Fin 8 :=
  ![![0, 1, 2, 1, 3, 4], ![0, 2, 5, 3, 5, 4], ![0, 5, 2, 5, 3, 6], ![0, 2, 1, 3, 1, 6],
    ![7, 3, 4, 2, 4, 1], ![7, 4, 3, 4, 2, 5], ![7, 3, 6, 2, 6, 5],
    ![7, 6, 3, 6, 2, 1]] x.1 (slot x.2)

/-- A gluing step does not change the label of an edge. -/
theorem label_step : ∀ (f : Fin 16) (s s' : TetEdge),
    (borromeanComplementSide (f, false)).2 ∉ s.1 → s'.1 = s.1.image (borromeanComplementPerm f) →
      label ((borromeanComplementSide (f, false)).1, s) =
        label ((borromeanComplementSide (f, true)).1, s') := by
  decide +kernel

/-- The edge of a tetrahedron chosen in each of the eight classes. -/
def representative (i : Fin 8) : Fin 8 × TetEdge :=
  ![(0, TetEdge.mk' 0 1 (by decide)), (0, TetEdge.mk' 0 2 (by decide)),
    (0, TetEdge.mk' 0 3 (by decide)), (0, TetEdge.mk' 1 3 (by decide)),
    (0, TetEdge.mk' 2 3 (by decide)), (1, TetEdge.mk' 0 3 (by decide)),
    (2, TetEdge.mk' 2 3 (by decide)), (4, TetEdge.mk' 0 1 (by decide))] i

/-- One step of a walk along the gluings, from an edge of a tetrahedron towards the chosen edge
with the same label. -/
def walk (x : Fin 8 × TetEdge) : Fin 8 × TetEdge :=
  ![![(0, TetEdge.mk' 0 1 (by decide)), (0, TetEdge.mk' 0 2 (by decide)),
      (0, TetEdge.mk' 0 3 (by decide)), (4, TetEdge.mk' 2 3 (by decide)),
      (0, TetEdge.mk' 1 3 (by decide)), (0, TetEdge.mk' 2 3 (by decide))],
    ![(0, TetEdge.mk' 0 1 (by decide)), (0, TetEdge.mk' 0 3 (by decide)),
      (1, TetEdge.mk' 0 3 (by decide)), (0, TetEdge.mk' 1 3 (by decide)),
      (5, TetEdge.mk' 2 3 (by decide)), (5, TetEdge.mk' 0 2 (by decide))],
    ![(1, TetEdge.mk' 0 1 (by decide)), (1, TetEdge.mk' 0 3 (by decide)),
      (3, TetEdge.mk' 0 2 (by decide)), (1, TetEdge.mk' 1 3 (by decide)),
      (3, TetEdge.mk' 1 2 (by decide)), (2, TetEdge.mk' 2 3 (by decide))],
    ![(0, TetEdge.mk' 0 1 (by decide)), (7, TetEdge.mk' 1 3 (by decide)),
      (0, TetEdge.mk' 0 2 (by decide)), (7, TetEdge.mk' 0 3 (by decide)),
      (0, TetEdge.mk' 1 2 (by decide)), (7, TetEdge.mk' 0 2 (by decide))],
    ![(4, TetEdge.mk' 0 1 (by decide)), (0, TetEdge.mk' 1 3 (by decide)),
      (0, TetEdge.mk' 2 3 (by decide)), (0, TetEdge.mk' 0 3 (by decide)),
      (0, TetEdge.mk' 2 3 (by decide)), (0, TetEdge.mk' 0 2 (by decide))],
    ![(4, TetEdge.mk' 0 1 (by decide)), (4, TetEdge.mk' 0 3 (by decide)),
      (1, TetEdge.mk' 1 2 (by decide)), (4, TetEdge.mk' 1 3 (by decide)),
      (1, TetEdge.mk' 0 2 (by decide)), (1, TetEdge.mk' 0 3 (by decide))],
    ![(5, TetEdge.mk' 0 1 (by decide)), (5, TetEdge.mk' 0 3 (by decide)),
      (2, TetEdge.mk' 2 3 (by decide)), (5, TetEdge.mk' 1 3 (by decide)),
      (2, TetEdge.mk' 2 3 (by decide)), (2, TetEdge.mk' 0 2 (by decide))],
    ![(4, TetEdge.mk' 0 1 (by decide)), (6, TetEdge.mk' 0 3 (by decide)),
      (4, TetEdge.mk' 0 2 (by decide)), (6, TetEdge.mk' 1 3 (by decide)),
      (4, TetEdge.mk' 1 2 (by decide)), (3, TetEdge.mk' 0 3 (by decide))]] x.1 (slot x.2)

/-- A step of the walk does not change the edge of the triangulation. -/
theorem edge_walk (x : Fin 8 × TetEdge) :
    borromeanComplement.edge (walk x).1 (walk x).2 = borromeanComplement.edge x.1 x.2 := by
  have h : ∀ x : Fin 8 × TetEdge, walk x = x ∨
      (∃ f : Fin 16, x.1 = (borromeanComplementSide (f, false)).1 ∧
        (borromeanComplementSide (f, false)).2 ∉ x.2.1 ∧
        (walk x).1 = (borromeanComplementSide (f, true)).1 ∧
          (walk x).2.1 = x.2.1.image (borromeanComplementPerm f)) ∨
      ∃ f : Fin 16, (walk x).1 = (borromeanComplementSide (f, false)).1 ∧
        (borromeanComplementSide (f, false)).2 ∉ (walk x).2.1 ∧
          x.1 = (borromeanComplementSide (f, true)).1 ∧
            x.2.1 = (walk x).2.1.image (borromeanComplementPerm f) := by
    decide +kernel
  rcases h x with h | h | h
  · rw [h]
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- Iterating the walk does not change the edge of the triangulation. -/
theorem edge_walk_iterate (k : ℕ) (x : Fin 8 × TetEdge) :
    borromeanComplement.edge (walk^[k] x).1 (walk^[k] x).2 = borromeanComplement.edge x.1 x.2 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, edge_walk]

/-- The walk reaches the chosen edge with the same label from every edge of a tetrahedron. -/
theorem walk_reaches :
    ∀ x : Fin 8 × TetEdge, ∃ k : Fin 5, walk^[k] x = representative (label x) := by
  decide +kernel

/-- The triangulation of the complement of the Borromean rings has eight edges: the axes of the two
octahedra, met by four tetrahedra each, four edges met by six tetrahedra and two edges met by
eight. -/
def edgeEquiv : borromeanComplement.Edge ≃ Fin 8 :=
  quotEquivOfLabel (r := borromeanComplement.EdgeStep) label representative
    (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
      obtain rfl : t = _ := h1
      obtain rfl : t' = _ := h3
      exact label_step f s s' h2 h4)
    (by decide)
    (by
      intro x
      obtain ⟨k, hk⟩ := walk_reaches x
      have h := edge_walk_iterate k x
      rw [hk] at h
      exact h.symm)

/-- The triangulation of the complement of the Borromean rings, an ideal triangulation, has no
vertices. -/
theorem card_vertex : Nat.card borromeanComplement.Vertex = 0 := by
  have : IsEmpty borromeanComplement.Vertex :=
    ⟨fun v => by induction v using Quot.ind with | _ x => exact x.2 trivial⟩
  exact Nat.card_of_isEmpty


/-- The colouring with the colour `g i` on the edge with the label `i`. -/
def colouring (g : Fin 8 → ℕ) : borromeanComplement.Edge → ℕ :=
  fun e => g (edgeEquiv e)

/-- Every colouring is given by its eight colours. -/
theorem colouring_comp_symm (g : borromeanComplement.Edge → ℕ) :
    colouring (g ∘ edgeEquiv.symm) = g := by
  funext e
  simp [colouring]

/-- Colourings with distinct colours on an edge are distinct. -/
theorem colouring_injective : Function.Injective colouring := by
  intro g h hgh
  funext i
  have := congrFun hgh (edgeEquiv.symm i)
  simpa [colouring] using this

/-- The twenty admissible colourings of the triangulation of the complement of the Borromean rings
at the level `5` with even colours, each given by the colours of the eight edges. -/
def evenColours : List (Fin 8 → ℕ) :=
  [![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 2, 0, 2, 0], ![0, 0, 2, 2, 2, 0, 2, 2],
    ![0, 0, 2, 2, 2, 2, 2, 0], ![0, 0, 2, 2, 2, 2, 2, 2], ![0, 2, 0, 0, 2, 2, 2, 0],
    ![0, 2, 2, 2, 0, 2, 0, 0], ![0, 2, 2, 2, 0, 2, 2, 0], ![0, 2, 2, 2, 2, 0, 2, 0],
    ![0, 2, 2, 2, 2, 0, 2, 2], ![0, 2, 2, 2, 2, 2, 0, 0], ![0, 2, 2, 2, 2, 2, 2, 0],
    ![0, 2, 2, 2, 2, 2, 2, 2], ![2, 2, 0, 2, 2, 2, 2, 2], ![2, 2, 2, 0, 2, 2, 2, 2],
    ![2, 2, 2, 2, 0, 2, 0, 0], ![2, 2, 2, 2, 0, 2, 2, 0], ![2, 2, 2, 2, 2, 2, 0, 0],
    ![2, 2, 2, 2, 2, 2, 2, 0], ![2, 2, 2, 2, 2, 2, 2, 2]]

/-- A colouring with the colours `0` and `2` that is admissible at the level `5` is in the list. -/
theorem mem_evenColours_of_admissible (h : Fin 8 → ℕ) (h02 : ∀ i, h i = 0 ∨ h i = 2)
    (hadm : ∀ x : Fin 8 × Fin 4, Admissible 5 (borromeanComplement.sideColours (colouring h) x).1
      (borromeanComplement.sideColours (colouring h) x).2.1
      (borromeanComplement.sideColours (colouring h) x).2.2) : h ∈ evenColours := by
  have key : ∀ p q r s t u v w : Fin 2,
      (∀ x : Fin 8 × Fin 4, Admissible 5
        (borromeanComplement.sideColours
          (colouring ![2 * ↑p, 2 * ↑q, 2 * ↑r, 2 * ↑s, 2 * ↑t, 2 * ↑u, 2 * ↑v, 2 * ↑w]) x).1
        (borromeanComplement.sideColours
          (colouring ![2 * ↑p, 2 * ↑q, 2 * ↑r, 2 * ↑s, 2 * ↑t, 2 * ↑u, 2 * ↑v, 2 * ↑w]) x).2.1
        (borromeanComplement.sideColours
          (colouring ![2 * ↑p, 2 * ↑q, 2 * ↑r, 2 * ↑s, 2 * ↑t, 2 * ↑u, 2 * ↑v, 2 * ↑w]) x).2.2) →
        (![2 * ↑p, 2 * ↑q, 2 * ↑r, 2 * ↑s, 2 * ↑t, 2 * ↑u, 2 * ↑v, 2 * ↑w] : Fin 8 → ℕ) ∈
          evenColours := by
    decide +kernel
  have hb : ∀ i, ∃ x : Fin 2, h i = 2 * x := fun i =>
    (h02 i).elim (fun h0 => ⟨0, by simpa using h0⟩) fun h2 => ⟨1, by simpa using h2⟩
  obtain ⟨p, h₀⟩ := hb 0
  obtain ⟨q, h₁⟩ := hb 1
  obtain ⟨r, h₂⟩ := hb 2
  obtain ⟨s, h₃⟩ := hb 3
  obtain ⟨t, h₄⟩ := hb 4
  obtain ⟨u, h₅⟩ := hb 5
  obtain ⟨v, h₆⟩ := hb 6
  obtain ⟨w, h₇⟩ := hb 7
  have hh : h =
      (![2 * ↑p, 2 * ↑q, 2 * ↑r, 2 * ↑s, 2 * ↑t, 2 * ↑u, 2 * ↑v, 2 * ↑w] : Fin 8 → ℕ) := by
    funext i
    fin_cases i
    exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  rw [hh] at hadm ⊢
  exact key _ _ _ _ _ _ _ _ hadm

/-- The colourings of the list have even colours below `4` and are admissible at the level `5`. -/
theorem admissible_of_mem_evenColours : ∀ h ∈ evenColours, (∀ i, h i < 4 ∧ Even (h i)) ∧
    ∀ x : Fin 8 × Fin 4, Admissible 5 (borromeanComplement.sideColours (colouring h) x).1
      (borromeanComplement.sideColours (colouring h) x).2.1
      (borromeanComplement.sideColours (colouring h) x).2.2 := by
  decide +kernel

/-- A sum over the admissible colourings with even colours at the level `5` is the sum over the
twenty colourings of the list. -/
theorem sum_even_admissibleColourings {M : Type*} [AddCommMonoid M]
    (F : (borromeanComplement.Edge → ℕ) → M) :
    ∑ g ∈ (borromeanComplement.admissibleColourings 5).filter fun g => ∀ e, Even (g e), F g =
      (evenColours.map fun h => F (colouring h)).sum := by
  classical
  have hS : ((borromeanComplement.admissibleColourings 5).filter fun g => ∀ e, Even (g e)) =
      (evenColours.map colouring).toFinset := by
    ext g
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨hlt, hadm⟩, hev⟩
      refine ⟨g ∘ edgeEquiv.symm, mem_evenColours_of_admissible _ (fun i => ?_) ?_,
        colouring_comp_symm g⟩
      · have h1 := hlt (edgeEquiv.symm i)
        obtain ⟨m, hm⟩ := hev (edgeEquiv.symm i)
        simp only [Function.comp_apply]
        omega
      · rw [colouring_comp_symm]
        exact hadm
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨h1, h2⟩ := admissible_of_mem_evenColours h hh
      exact ⟨⟨fun e => by have := (h1 (edgeEquiv e)).1; exact this, h2⟩,
        fun e => (h1 (edgeEquiv e)).2⟩
  rw [hS, List.sum_toFinset _ (List.Nodup.map colouring_injective (by decide)), List.map_map]
  rfl

/-- A product over the eight edges of the triangulation. -/
theorem prod_edge {M : Type*} [CommMonoid M] (F : borromeanComplement.Edge → M) :
    ∏ e : borromeanComplement.Edge, F e =
      F (edgeEquiv.symm 0) * F (edgeEquiv.symm 1) * F (edgeEquiv.symm 2) * F (edgeEquiv.symm 3) *
        F (edgeEquiv.symm 4) * F (edgeEquiv.symm 5) * F (edgeEquiv.symm 6) *
          F (edgeEquiv.symm 7) := by
  rw [← Equiv.prod_comp edgeEquiv.symm, Fin.prod_univ_eight]

/-- A product over the eight tetrahedra of the triangulation. -/
theorem prod_tet {M : Type*} [CommMonoid M] (G : borromeanComplement.Tet → M) :
    ∏ t : borromeanComplement.Tet, G t =
      G (0 : Fin 8) * G (1 : Fin 8) * G (2 : Fin 8) * G (3 : Fin 8) * G (4 : Fin 8) *
        G (5 : Fin 8) * G (6 : Fin 8) * G (7 : Fin 8) :=
  Fin.prod_univ_eight (M := M) G

/-- A product over the sixteen faces of the triangulation. -/
theorem prod_face {M : Type*} [CommMonoid M] (G : borromeanComplement.Face → M) :
    ∏ f : borromeanComplement.Face, G f =
      G (0 : Fin 16) * G (1 : Fin 16) * G (2 : Fin 16) * G (3 : Fin 16) * G (4 : Fin 16) *
          G (5 : Fin 16) * G (6 : Fin 16) * G (7 : Fin 16) *
        (G (8 : Fin 16) * G (9 : Fin 16) * G (10 : Fin 16) * G (11 : Fin 16) * G (12 : Fin 16) *
          G (13 : Fin 16) * G (14 : Fin 16) * G (15 : Fin 16)) := by
  have h := Fin.prod_univ_add (M := M) (a := 8) (b := 8) G
  rw [Fin.prod_univ_eight, Fin.prod_univ_eight] at h
  exact h

variable {K : Type*} [Field K]

/-- The weight of a colouring: eight edges, eight tetrahedra and sixteen faces. -/
theorem kauffmanLinsWeight_colouring (A : Kˣ) (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℕ) :
    borromeanComplement.kauffmanLinsWeight A (colouring ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]) =
      ((-1) ^ a₀ * qInt (A ^ 2) (a₀ + 1)) * ((-1) ^ a₁ * qInt (A ^ 2) (a₁ + 1)) *
        ((-1) ^ a₂ * qInt (A ^ 2) (a₂ + 1)) * ((-1) ^ a₃ * qInt (A ^ 2) (a₃ + 1)) *
        ((-1) ^ a₄ * qInt (A ^ 2) (a₄ + 1)) * ((-1) ^ a₅ * qInt (A ^ 2) (a₅ + 1)) *
        ((-1) ^ a₆ * qInt (A ^ 2) (a₆ + 1)) * ((-1) ^ a₇ * qInt (A ^ 2) (a₇ + 1)) *
          (tet A a₀ a₁ a₁ a₄ a₃ a₂ * tet A a₀ a₂ a₃ a₄ a₅ a₅ * tet A a₀ a₅ a₅ a₆ a₃ a₂ *
            tet A a₀ a₂ a₃ a₆ a₁ a₁ * tet A a₇ a₃ a₂ a₁ a₄ a₄ * tet A a₇ a₄ a₄ a₅ a₂ a₃ *
            tet A a₇ a₃ a₂ a₅ a₆ a₆ * tet A a₇ a₆ a₆ a₁ a₂ a₃) /
        (theta A a₀ a₂ a₃ * theta A a₀ a₅ a₅ * theta A a₀ a₂ a₃ * theta A a₀ a₁ a₁ *
          theta A a₇ a₄ a₄ * theta A a₇ a₃ a₂ * theta A a₇ a₆ a₆ * theta A a₇ a₃ a₂ *
          (theta A a₁ a₂ a₄ * theta A a₁ a₃ a₄ * theta A a₂ a₅ a₄ * theta A a₃ a₅ a₄ *
            theta A a₅ a₂ a₆ * theta A a₅ a₃ a₆ * theta A a₂ a₁ a₆ * theta A a₃ a₁ a₆)) := by
  set c := colouring ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  have e0 : c (edgeEquiv.symm 0) = a₀ := rfl
  have e1 : c (edgeEquiv.symm 1) = a₁ := rfl
  have e2 : c (edgeEquiv.symm 2) = a₂ := rfl
  have e3 : c (edgeEquiv.symm 3) = a₃ := rfl
  have e4 : c (edgeEquiv.symm 4) = a₄ := rfl
  have e5 : c (edgeEquiv.symm 5) = a₅ := rfl
  have e6 : c (edgeEquiv.symm 6) = a₆ := rfl
  have e7 : c (edgeEquiv.symm 7) = a₇ := rfl
  have k0 : borromeanComplement.sideColours c (borromeanComplement.side ((0 : Fin 16), false)) =
      (a₀, a₂, a₃) := rfl
  have k1 : borromeanComplement.sideColours c (borromeanComplement.side ((1 : Fin 16), false)) =
      (a₀, a₅, a₅) := rfl
  have k2 : borromeanComplement.sideColours c (borromeanComplement.side ((2 : Fin 16), false)) =
      (a₀, a₂, a₃) := rfl
  have k3 : borromeanComplement.sideColours c (borromeanComplement.side ((3 : Fin 16), false)) =
      (a₀, a₁, a₁) := rfl
  have k4 : borromeanComplement.sideColours c (borromeanComplement.side ((4 : Fin 16), false)) =
      (a₇, a₄, a₄) := rfl
  have k5 : borromeanComplement.sideColours c (borromeanComplement.side ((5 : Fin 16), false)) =
      (a₇, a₃, a₂) := rfl
  have k6 : borromeanComplement.sideColours c (borromeanComplement.side ((6 : Fin 16), false)) =
      (a₇, a₆, a₆) := rfl
  have k7 : borromeanComplement.sideColours c (borromeanComplement.side ((7 : Fin 16), false)) =
      (a₇, a₃, a₂) := rfl
  have k8 : borromeanComplement.sideColours c (borromeanComplement.side ((8 : Fin 16), false)) =
      (a₁, a₂, a₄) := rfl
  have k9 : borromeanComplement.sideColours c (borromeanComplement.side ((9 : Fin 16), false)) =
      (a₁, a₃, a₄) := rfl
  have k10 : borromeanComplement.sideColours c (borromeanComplement.side ((10 : Fin 16), false)) =
      (a₂, a₅, a₄) := rfl
  have k11 : borromeanComplement.sideColours c (borromeanComplement.side ((11 : Fin 16), false)) =
      (a₃, a₅, a₄) := rfl
  have k12 : borromeanComplement.sideColours c (borromeanComplement.side ((12 : Fin 16), false)) =
      (a₅, a₂, a₆) := rfl
  have k13 : borromeanComplement.sideColours c (borromeanComplement.side ((13 : Fin 16), false)) =
      (a₅, a₃, a₆) := rfl
  have k14 : borromeanComplement.sideColours c (borromeanComplement.side ((14 : Fin 16), false)) =
      (a₂, a₁, a₆) := rfl
  have k15 : borromeanComplement.sideColours c (borromeanComplement.side ((15 : Fin 16), false)) =
      (a₃, a₁, a₆) := rfl
  have c001 : borromeanComplement.colour c (0 : Fin 8) 0 1 (by decide) = a₀ := rfl
  have c002 : borromeanComplement.colour c (0 : Fin 8) 0 2 (by decide) = a₁ := rfl
  have c012 : borromeanComplement.colour c (0 : Fin 8) 1 2 (by decide) = a₁ := rfl
  have c023 : borromeanComplement.colour c (0 : Fin 8) 2 3 (by decide) = a₄ := rfl
  have c013 : borromeanComplement.colour c (0 : Fin 8) 1 3 (by decide) = a₃ := rfl
  have c003 : borromeanComplement.colour c (0 : Fin 8) 0 3 (by decide) = a₂ := rfl
  have c101 : borromeanComplement.colour c (1 : Fin 8) 0 1 (by decide) = a₀ := rfl
  have c102 : borromeanComplement.colour c (1 : Fin 8) 0 2 (by decide) = a₂ := rfl
  have c112 : borromeanComplement.colour c (1 : Fin 8) 1 2 (by decide) = a₃ := rfl
  have c123 : borromeanComplement.colour c (1 : Fin 8) 2 3 (by decide) = a₄ := rfl
  have c113 : borromeanComplement.colour c (1 : Fin 8) 1 3 (by decide) = a₅ := rfl
  have c103 : borromeanComplement.colour c (1 : Fin 8) 0 3 (by decide) = a₅ := rfl
  have c201 : borromeanComplement.colour c (2 : Fin 8) 0 1 (by decide) = a₀ := rfl
  have c202 : borromeanComplement.colour c (2 : Fin 8) 0 2 (by decide) = a₅ := rfl
  have c212 : borromeanComplement.colour c (2 : Fin 8) 1 2 (by decide) = a₅ := rfl
  have c223 : borromeanComplement.colour c (2 : Fin 8) 2 3 (by decide) = a₆ := rfl
  have c213 : borromeanComplement.colour c (2 : Fin 8) 1 3 (by decide) = a₃ := rfl
  have c203 : borromeanComplement.colour c (2 : Fin 8) 0 3 (by decide) = a₂ := rfl
  have c301 : borromeanComplement.colour c (3 : Fin 8) 0 1 (by decide) = a₀ := rfl
  have c302 : borromeanComplement.colour c (3 : Fin 8) 0 2 (by decide) = a₂ := rfl
  have c312 : borromeanComplement.colour c (3 : Fin 8) 1 2 (by decide) = a₃ := rfl
  have c323 : borromeanComplement.colour c (3 : Fin 8) 2 3 (by decide) = a₆ := rfl
  have c313 : borromeanComplement.colour c (3 : Fin 8) 1 3 (by decide) = a₁ := rfl
  have c303 : borromeanComplement.colour c (3 : Fin 8) 0 3 (by decide) = a₁ := rfl
  have c401 : borromeanComplement.colour c (4 : Fin 8) 0 1 (by decide) = a₇ := rfl
  have c402 : borromeanComplement.colour c (4 : Fin 8) 0 2 (by decide) = a₃ := rfl
  have c412 : borromeanComplement.colour c (4 : Fin 8) 1 2 (by decide) = a₂ := rfl
  have c423 : borromeanComplement.colour c (4 : Fin 8) 2 3 (by decide) = a₁ := rfl
  have c413 : borromeanComplement.colour c (4 : Fin 8) 1 3 (by decide) = a₄ := rfl
  have c403 : borromeanComplement.colour c (4 : Fin 8) 0 3 (by decide) = a₄ := rfl
  have c501 : borromeanComplement.colour c (5 : Fin 8) 0 1 (by decide) = a₇ := rfl
  have c502 : borromeanComplement.colour c (5 : Fin 8) 0 2 (by decide) = a₄ := rfl
  have c512 : borromeanComplement.colour c (5 : Fin 8) 1 2 (by decide) = a₄ := rfl
  have c523 : borromeanComplement.colour c (5 : Fin 8) 2 3 (by decide) = a₅ := rfl
  have c513 : borromeanComplement.colour c (5 : Fin 8) 1 3 (by decide) = a₂ := rfl
  have c503 : borromeanComplement.colour c (5 : Fin 8) 0 3 (by decide) = a₃ := rfl
  have c601 : borromeanComplement.colour c (6 : Fin 8) 0 1 (by decide) = a₇ := rfl
  have c602 : borromeanComplement.colour c (6 : Fin 8) 0 2 (by decide) = a₃ := rfl
  have c612 : borromeanComplement.colour c (6 : Fin 8) 1 2 (by decide) = a₂ := rfl
  have c623 : borromeanComplement.colour c (6 : Fin 8) 2 3 (by decide) = a₅ := rfl
  have c613 : borromeanComplement.colour c (6 : Fin 8) 1 3 (by decide) = a₆ := rfl
  have c603 : borromeanComplement.colour c (6 : Fin 8) 0 3 (by decide) = a₆ := rfl
  have c701 : borromeanComplement.colour c (7 : Fin 8) 0 1 (by decide) = a₇ := rfl
  have c702 : borromeanComplement.colour c (7 : Fin 8) 0 2 (by decide) = a₆ := rfl
  have c712 : borromeanComplement.colour c (7 : Fin 8) 1 2 (by decide) = a₆ := rfl
  have c723 : borromeanComplement.colour c (7 : Fin 8) 2 3 (by decide) = a₁ := rfl
  have c713 : borromeanComplement.colour c (7 : Fin 8) 1 3 (by decide) = a₂ := rfl
  have c703 : borromeanComplement.colour c (7 : Fin 8) 0 3 (by decide) = a₃ := rfl
  simp only [GluedTetrahedra.kauffmanLinsWeight, prod_edge, prod_tet, prod_face, e0, e1, e2, e3, e4,
    e5, e6, e7, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, c001, c002,
    c012, c023, c013, c003, c101, c102, c112, c123, c113, c103, c201, c202, c212, c223, c213, c203,
    c301, c302, c312, c323, c313, c303, c401, c402, c412, c423, c413, c403, c501, c502, c512, c523,
    c513, c503, c601, c602, c612, c623, c613, c603, c701, c702, c712, c723, c713, c703]

/-- The quantum integers at a primitive tenth root of unity `A`: `[3] = -[2]`, `[4] = -1` and
`[5] = 0`, and `[2]`, which is not zero, is a root of `x² + x - 1`. -/
theorem qInt_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    qInt (A ^ 2) 3 = -qInt (A ^ 2) 2 ∧ qInt (A ^ 2) 4 = (-1 : K) ∧ qInt (A ^ 2) 5 = (0 : K) ∧
      qInt (A ^ 2) 2 ≠ (0 : K) ∧ qInt (A ^ 2) 2 ^ 2 + qInt (A ^ 2) 2 - 1 = (0 : K) := by
  have hv : (A ^ 2) ^ 5 = 1 := by rw [← pow_mul]; exact hA.pow_eq_one
  have hne : ((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) ≠ 0 :=
    val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (r := 5) (by norm_num) hA
  have q5 : qInt (A ^ 2) 5 = (0 : K) := qInt_natCast_eq_zero_of_pow_eq_one hv hne
  have q4 : qInt (A ^ 2) 4 = (-1 : K) := by
    have h := qInt_natCast_sub_of_pow_eq_one hv hne 1
    rw [qInt_one] at h
    exact h
  have q3 : qInt (A ^ 2) 3 = -qInt (A ^ 2) 2 := qInt_natCast_sub_of_pow_eq_one hv hne 2
  have hd : qInt (A ^ 2) 2 ^ 2 + qInt (A ^ 2) 2 - 1 = (0 : K) := by
    have hx := qInt_two_mul (v := A ^ 2) (R := K) 2
    rw [show (2 : ℤ) + 1 = 3 from rfl, show (2 : ℤ) - 1 = 1 from rfl, q3, qInt_one] at hx
    linear_combination hx
  refine ⟨q3, q4, q5, ?_, hd⟩
  intro h
  rw [h] at hd
  norm_num at hd

/-- The trihedral coefficients of the triples of the colours `0` and `2` that are admissible at
the level `5`, at a primitive tenth root of unity. -/
theorem theta_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    theta A 0 0 0 = (1 : K) ∧ theta A 0 2 2 = -qInt (A ^ 2) 2 ∧ theta A 2 0 2 = -qInt (A ^ 2) 2 ∧
      theta A 2 2 0 = -qInt (A ^ 2) 2 ∧ theta A 2 2 2 = -1 / qInt (A ^ 2) 2 := by
  obtain ⟨q3, q4, -, h2, -⟩ := qInt_level_five hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [theta]
  · simp [theta, qFactorial, Finset.prod_range_succ, q3]
    field_simp
  · simp [theta, qFactorial, Finset.prod_range_succ, q3]
    field_simp
  · simp [theta, qFactorial, Finset.prod_range_succ, q3]
    field_simp
  · simp [theta, qFactorial, Finset.prod_range_succ, q3, q4]
    field_simp

/-- The tetrahedral coefficients of the 6-tuples of the colours `0` and `2` that occur in the
admissible colourings of the triangulation at the level `5`, at a primitive tenth root of unity:
`-[2]` when the edges with the colour `2` are the three edges at a vertex or four edges in a
cycle, `-1 / [2]` when they are five edges and `-1 / [2]⁴` when they are all six. -/
theorem tet_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    tet A 0 0 0 0 0 0 = (1 : K) ∧ tet A 0 0 0 2 2 2 = -qInt (A ^ 2) 2 ∧
      tet A 0 2 2 0 2 2 = -qInt (A ^ 2) 2 ∧ tet A 0 2 2 2 0 0 = -qInt (A ^ 2) 2 ∧
      tet A 0 2 2 2 2 2 = -1 / qInt (A ^ 2) 2 ∧ tet A 2 0 2 2 2 2 = -1 / qInt (A ^ 2) 2 ∧
      tet A 2 2 0 2 2 2 = -1 / qInt (A ^ 2) 2 ∧ tet A 2 2 2 0 2 2 = -1 / qInt (A ^ 2) 2 ∧
      tet A 2 2 2 2 0 2 = -1 / qInt (A ^ 2) 2 ∧ tet A 2 2 2 2 2 0 = -1 / qInt (A ^ 2) 2 ∧
      tet A 2 2 2 2 2 2 = -1 / qInt (A ^ 2) 2 ^ 4 := by
  obtain ⟨q3, q4, q5, h2, -⟩ := qInt_level_five hA
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tet, Fin.prod_univ_succ]
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, q3, q4]
    field_simp
  · simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5]
    field_simp

/-- At a primitive tenth root of unity the weights of the twenty admissible colourings with even
colours at the level `5`, in the order of the list: each is a power of `[2]` up to sign. -/
theorem kauffmanLinsWeight_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    evenColours.map (fun h => borromeanComplement.kauffmanLinsWeight A (colouring h)) =
      [1, 1 / qInt (A ^ 2) 2 ^ 2, -1 / qInt (A ^ 2) 2, 1 / qInt (A ^ 2) 2 ^ 2,
        -1 / qInt (A ^ 2) 2 ^ 3, 1, 1 / qInt (A ^ 2) 2 ^ 2, 1 / qInt (A ^ 2) 2 ^ 2,
        1 / qInt (A ^ 2) 2 ^ 2, -1 / qInt (A ^ 2) 2 ^ 3, 1 / qInt (A ^ 2) 2 ^ 2,
        1 / qInt (A ^ 2) 2 ^ 2, -1 / qInt (A ^ 2) 2 ^ 5, -1 / qInt (A ^ 2) 2, -1 / qInt (A ^ 2) 2,
        -1 / qInt (A ^ 2) 2, -1 / qInt (A ^ 2) 2 ^ 3, -1 / qInt (A ^ 2) 2 ^ 3,
        -1 / qInt (A ^ 2) 2 ^ 5, 1 / qInt (A ^ 2) 2 ^ 8] := by
  obtain ⟨q3, -, -, h2, -⟩ := qInt_level_five hA
  obtain ⟨θ0, θ1, θ2, θ3, θ4⟩ := theta_level_five hA
  obtain ⟨τ0, τ1, τ2, τ3, τ4, τ5, τ6, τ7, τ8, τ9, τ10⟩ := tet_level_five hA
  have w0 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 0, 0, 0, 0, 0, 0, 0]) = 1 := by
    rw [kauffmanLinsWeight_colouring]
    simp [θ0, τ0]
  have w1 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 0, 2, 2, 2, 0, 2, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, τ1, τ2, τ3]
    field_simp
  have w2 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 0, 2, 2, 2, 0, 2, 2]) = -1 / qInt (A ^ 2) 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, θ4, τ1, τ3, τ7]
    field_simp
  have w3 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 0, 2, 2, 2, 2, 2, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, θ4, τ1, τ2, τ3, τ4]
    field_simp
  have w4 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 0, 2, 2, 2, 2, 2, 2]) = -1 / qInt (A ^ 2) 2 ^ 3 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, θ4, τ1, τ3, τ4, τ7, τ10]
    field_simp
  have w5 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 0, 0, 2, 2, 2, 0]) = 1 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, τ1, τ3, h2]
  have w6 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 0, 2, 0, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, τ1, τ2, τ3]
    field_simp
  have w7 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 0, 2, 2, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, θ4, τ1, τ2, τ3, τ4]
    field_simp
  have w8 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 2, 0, 2, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, θ4, τ1, τ2, τ3, τ4]
    field_simp
  have w9 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 2, 0, 2, 2]) = -1 / qInt (A ^ 2) 2 ^ 3 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ2, θ4, τ1, τ3, τ4, τ7, τ10]
    field_simp
  have w10 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 2, 2, 0, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, θ4, τ1, τ2, τ3, τ4]
    field_simp
  have w11 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 2, 2, 2, 0]) = 1 / qInt (A ^ 2) 2 ^ 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ1, θ4, τ4]
    field_simp
  have w12 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![0, 2, 2, 2, 2, 2, 2, 2]) = -1 / qInt (A ^ 2) 2 ^ 5 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ1, θ4, τ4, τ10]
    field_simp
  have w13 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 0, 2, 2, 2, 2, 2]) = -1 / qInt (A ^ 2) 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ1, θ2, θ3, θ4, τ5, τ6, τ8, τ9]
    field_simp
  have w14 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 0, 2, 2, 2, 2]) = -1 / qInt (A ^ 2) 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ1, θ2, θ3, θ4, τ5, τ6, τ8, τ9]
    field_simp
  have w15 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 2, 0, 2, 0, 0]) = -1 / qInt (A ^ 2) 2 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, θ4, τ1, τ3, τ7]
    field_simp
  have w16 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 2, 0, 2, 2, 0]) = -1 / qInt (A ^ 2) 2 ^ 3 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, θ4, τ1, τ3, τ4, τ7, τ10]
    field_simp
  have w17 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 2, 2, 2, 0, 0]) = -1 / qInt (A ^ 2) 2 ^ 3 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ0, θ1, θ3, θ4, τ1, τ3, τ4, τ7, τ10]
    field_simp
  have w18 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 2, 2, 2, 2, 0]) = -1 / qInt (A ^ 2) 2 ^ 5 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ1, θ4, τ4, τ10]
    field_simp
  have w19 : borromeanComplement.kauffmanLinsWeight A
      (colouring ![2, 2, 2, 2, 2, 2, 2, 2]) = 1 / qInt (A ^ 2) 2 ^ 8 := by
    rw [kauffmanLinsWeight_colouring]
    simp [q3, θ4, τ10]
    field_simp
  simp only [evenColours, List.map_cons, List.map_nil, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
    w11, w12, w13, w14, w15, w16, w17, w18, w19]

/-- At a primitive tenth root of unity `A` the `SO(3)` state sum at the level `5` of the
triangulation of the complement of the Borromean rings is `18 + 6 [2]`, where `[2] = A² + A⁻²`;
for `A = e^{iπ/5}` this is `3 (5 + √5)`. -/
theorem turaevViroSO3_level_five {A : Kˣ} (hA : IsPrimitiveRoot A 10) :
    borromeanComplement.turaevViroSO3 5 A = 18 + 6 * qInt (A ^ 2) 2 := by
  obtain ⟨-, -, -, h2, hd⟩ := qInt_level_five hA
  rw [turaevViroSO3, card_vertex, pow_zero, one_mul, sum_even_admissibleColourings,
    kauffmanLinsWeight_level_five hA]
  simp only [List.sum_cons, List.sum_nil]
  field_simp
  linear_combination (-6 * qInt (A ^ 2) 2 ^ 7 - 10 * qInt (A ^ 2) 2 ^ 6 - 3 * qInt (A ^ 2) 2 ^ 4 -
    qInt (A ^ 2) 2 ^ 3 - 2 * qInt (A ^ 2) 2 ^ 2 - qInt (A ^ 2) 2 - 1) * hd

end borromeanComplement

end TuraevViro
