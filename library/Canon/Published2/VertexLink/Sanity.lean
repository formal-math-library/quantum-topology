import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Models.DoubledTetrahedron
import Canon.Published2.VertexLink
import Canon.Published3.Surface.FlagSurfaceBoundary
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the link of a vertex

The triangles of the link of a vertex are the corners of tetrahedra at this vertex, and each of them
has three sides. The link has no boundary. The link of a vertex of the doubled tetrahedron is a
sphere, and the link of the only vertex of the figure-eight gluing has Euler characteristic zero.
The surfaces in the glued space that cut off a vertex have one point on the edges for each vertex of
its link.
-/

namespace Published2.VertexLink.Sanity

open Equiv Canon.Models.DoubledTetrahedron Published3.FlagSurface

variable {τ : Type*} (g : TetrahedralGluing τ) (v : g.space)

/-- The steps inside a triangle of the link stay in one tetrahedron. -/
theorem fst_switch {j : Fin 3} (hj : j ≠ 2) (F : FlagAt g v) :
    ((link g v).switch j F).1.1 = F.1.1 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by revert hj; revert j; decide
  all_goals rfl

/-- The step from a triangle of the link to the next one crosses the face opposite to the last
vertex of the flag. -/
theorem fst_switch_two (F : FlagAt g v) :
    ((link g v).switch 2 F).1.1 = (g.partner (F.1.1, F.1.2 3)).1 := rfl

/-- The corners of tetrahedra at a point. -/
abbrev CornerAt : Type _ := {c : τ × Fin 4 // g.vertex c.1 c.2 = v}

/-- The corner of a flag at a point. -/
def corner (F : FlagAt g v) : CornerAt g v := ⟨(F.1.1, F.1.2 0), F.2⟩

/-- Going round a triangle of the link one passes six flags. -/
theorem flags_triangle {F G : FlagAt g v} (h : corner g v F = corner g v G) :
    G = F ∨ G = (link g v).switch 0 F ∨ G = (link g v).switch 1 F ∨
      G = (link g v).switch 0 ((link g v).switch 1 F) ∨
      G = (link g v).switch 1 ((link g v).switch 0 F) ∨
        G = (link g v).switch 0 ((link g v).switch 1 ((link g v).switch 0 F)) := by
  obtain ⟨⟨t, σ⟩, hF⟩ := F
  obtain ⟨⟨t', σ'⟩, hG⟩ := G
  obtain ⟨rfl, h⟩ := Prod.mk.inj (congrArg Subtype.val h)
  obtain ⟨π, rfl⟩ : ∃ π, σ' = σ * π := ⟨σ⁻¹ * σ', (mul_inv_cancel_left σ σ').symm⟩
  have key : ∀ π : Perm (Fin 4), 0 = π 0 → π = 1 ∨ π = swap 1 2 ∨ π = swap 2 3 ∨
      π = swap 2 3 * swap 1 2 ∨ π = swap 1 2 * swap 2 3 ∨ π = swap 1 2 * swap 2 3 * swap 1 2 := by
    decide
  refine (key π (σ.injective h)).imp ?_ (.imp ?_ (.imp ?_ (.imp ?_ (.imp ?_ ?_)))) <;>
    rintro rfl <;>
    exact Subtype.ext (Prod.ext rfl (by simp [link, GluingFlag.adjacent_of_ne, mul_assoc]))

/-- The link is a closed surface: every side of a triangle is glued to another one. -/
theorem boundary_link : (link g v).boundary = ∅ :=
  Set.eq_empty_of_forall_notMem fun F h => GluingFlag.adjacent_ne 3 F.1 (congrArg Subtype.val h)

/-- The flags of the link in one corner belong to one triangle. -/
theorem cellOf_two_of_corner_eq {F G : FlagAt g v} (h : corner g v F = corner g v G) :
    (link g v).cellOf 2 F = (link g v).cellOf 2 G := by
  have h0 (F) : (link g v).cellOf 2 ((link g v).switch 0 F) = (link g v).cellOf 2 F :=
    cellOf_switch (by decide) F
  have h1 (F) : (link g v).cellOf 2 ((link g v).switch 1 F) = (link g v).cellOf 2 F :=
    cellOf_switch (by decide) F
  obtain rfl | rfl | rfl | rfl | rfl | rfl := flags_triangle g v h <;> simp only [h0, h1]

/-- There is one triangle of the link for each corner of a tetrahedron at the vertex. -/
theorem card_triangles : Nat.card ((link g v).Cell 2) = Nat.card (CornerAt g v) := by
  refine card_cell_of_name (corner g v) (fun ⟨(t, a), h⟩ => ⟨⟨(t, swap 0 a), ?_⟩, ?_⟩)
    (fun j hj F => ?_) fun F G h => cellOf_two_of_corner_eq g v h
  · rwa [swap_apply_left]
  · exact Subtype.ext (Prod.ext rfl (swap_apply_left 0 a))
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by revert hj; revert j; decide
    all_goals exact Subtype.ext (Prod.ext rfl (congrArg F.1.2 (by decide)))

/-- A flag at a point is a corner there with an ordering of the other three vertices. -/
def flagEquiv : FlagAt g v ≃ CornerAt g v × {π : Perm (Fin 4) // π 0 = 0} where
  toFun F := (corner g v F, ⟨swap 0 (F.1.2 0) * F.1.2, swap_apply_right _ _⟩)
  invFun c := ⟨(c.1.1.1, swap 0 c.1.1.2 * c.2.1), by
    rw [Perm.mul_apply, c.2.2, swap_apply_left]; exact c.1.2⟩
  left_inv F := Subtype.ext (Prod.ext rfl (swap_mul_self_mul _ _ _))
  right_inv := by
    rintro ⟨⟨⟨t, a⟩, h⟩, ⟨π, hπ⟩⟩
    have ha : (swap 0 a * π) 0 = a := by rw [Perm.mul_apply, hπ, swap_apply_left]
    refine Prod.ext (Subtype.ext (Prod.ext rfl ha)) (Subtype.ext ?_)
    change swap 0 ((swap 0 a * π) 0) * (swap 0 a * π) = π
    rw [ha, swap_mul_self_mul]

/-- The Euler characteristic of the link is the number of its vertices less half the number of the
corners at the vertex. -/
theorem two_mul_eulerChar [Finite τ] : 2 * (link g v).eulerChar =
    2 * Nat.card ((link g v).Cell 0) - Nat.card (CornerAt g v) := by
  have h := (link g v).four_mul_card_edges
  have h2 : IsEmpty {F // (link g v).switch 2 F = F} :=
    ⟨fun F => (Set.ext_iff.1 (boundary_link g v) F.1).1 F.2⟩
  have h6 : Nat.card {π : Perm (Fin 4) // π 0 = 0} = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [Nat.card_congr (flagEquiv g v), Nat.card_prod, h6,
    Nat.card_of_isEmpty (α := {F // (link g v).switch 2 F = F})] at h
  rw [eulerChar, card_triangles]
  omega

variable {g v}

/-- The walk around a vertex of the link that starts at a flag: it crosses in turn a face and a
tetrahedron. -/
def walk (F : FlagAt g v) : ℕ → FlagAt g v
  | 0 => F
  | k + 1 => (link g v).switch (bif k.bodd then 1 else 2) (walk F k)

/-- The same walk through the flags of the gluing. -/
def walkFlag (g : TetrahedralGluing τ) (F : GluingFlag.Flag τ) : ℕ → GluingFlag.Flag τ
  | 0 => F
  | k + 1 => GluingFlag.adjacent g (bif k.bodd then 2 else 3) (walkFlag g F k)

theorem coe_walk (F : FlagAt g v) : ∀ k, (walk F k : GluingFlag.Flag τ) = walkFlag g F k
  | 0 => rfl
  | k + 1 => by
    rw [walk, walkFlag, ← coe_walk F k]
    cases k.bodd <;> rfl

/-- The number of vertices of the link is the number of values of a function that does not change
around a vertex, provided that a walk around a vertex meets the chosen flag with the same value. -/
theorem card_vertices {X : Type*} (κ : FlagAt g v → X) (rep : X → FlagAt g v)
    (hs : ∀ x, κ (rep x) = x) (h1 : ∀ F, κ ((link g v).switch 1 F) = κ F)
    (h2 : ∀ F, κ ((link g v).switch 2 F) = κ F)
    (h : ∀ F : FlagAt g v, ∃ k, walkFlag g F k = rep (κ F)) :
    Nat.card ((link g v).Cell 0) = Nat.card X := by
  have hwalk (F : FlagAt g v) (k : ℕ) :
      (link g v).cellOf 0 (walk F k) = (link g v).cellOf 0 F := by
    induction k with
    | zero => rfl
    | succ k ih => exact (cellOf_switch (by cases k.bodd <;> decide) _).trans ih
  refine card_cell_of_name κ (fun x => ⟨rep x, hs x⟩) (fun j hj => ?_) fun F G hFG => ?_
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by revert hj; revert j; decide
    exacts [h1, h2]
  · obtain ⟨k, hk⟩ := h F
    obtain ⟨l, hl⟩ := h G
    rw [← hwalk F k, ← hwalk G l]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_walk, coe_walk, hk, hl, hFG]

section DoubledTetrahedron

open TetrahedralGluing.Sanity

/-- The flags of the doubled tetrahedron at its first vertex begin with the label of this vertex. -/
theorem vertex_doubleGluing_eq_iff (t : Fin 2) (a : Fin 4) :
    doubleGluing.vertex t a = doubleGluing.vertex 0 0 ↔ a = 0 := by
  fin_cases t
  · exact doubleGluing_vertex_injective.eq_iff
  · exact (Eq.congr_left (doubleGluing_vertex_zero_eq_one a).symm).trans
      doubleGluing_vertex_injective.eq_iff

/-- The link of a vertex of the doubled tetrahedron has three vertices, one on each edge. -/
theorem card_vertices_doubleGluing :
    Nat.card ((link doubleGluing (doubleGluing.vertex 0 0)).Cell 0) = 3 := by
  have h0 (F : FlagAt doubleGluing (doubleGluing.vertex 0 0)) : F.1.2 0 = 0 :=
    (vertex_doubleGluing_eq_iff _ _).1 F.2
  have hr : ∀ b : {b : Fin 4 // b ≠ 0}, swap 1 b.1 0 = 0 ∧ swap 1 b.1 1 = b := by decide
  have h : ∀ F : GluingFlag.Flag (Fin 2), F.2 0 = 0 →
      ∃ k < 4, walkFlag doubleGluing F k = (0, swap 1 (F.2 1)) := by
    decide +kernel
  rw [card_vertices (X := {b : Fin 4 // b ≠ 0})
    (fun F => ⟨F.1.2 1, fun h => absurd (F.1.2.injective (h.trans (h0 F).symm)) (by decide)⟩)
    (fun b => ⟨(0, swap 1 b.1), (vertex_doubleGluing_eq_iff _ _).2 (hr b).1⟩)
    (fun b => Subtype.ext (hr b).2) (fun F => rfl) (fun F => rfl)
    fun F => (h F.1 (h0 F)).imp fun k h => h.2, Nat.card_eq_fintype_card]
  rfl

/-- The link of a vertex of the doubled tetrahedron has the Euler characteristic of the sphere. -/
theorem eulerChar_doubleGluing :
    (link doubleGluing (doubleGluing.vertex 0 0)).eulerChar = 2 := by
  have hC : Nat.card (CornerAt doubleGluing (doubleGluing.vertex 0 0)) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c : Fin 2 × Fin 4 =>
      vertex_doubleGluing_eq_iff c.1 c.2),
      Nat.card_eq_fintype_card]
    rfl
  have := two_mul_eulerChar doubleGluing (doubleGluing.vertex 0 0)
  rw [card_vertices_doubleGluing, hC] at this
  omega

/-- The link of a vertex of the doubled tetrahedron is connected, so it is a sphere: its two
triangles have their sides in common. -/
theorem isConnected_doubleGluing :
    (link doubleGluing (doubleGluing.vertex 0 0)).IsConnected := by
  have h0 (F : FlagAt doubleGluing (doubleGluing.vertex 0 0)) : F.1.2 0 = 0 :=
    (vertex_doubleGluing_eq_iff _ _).1 F.2
  let L := link doubleGluing (doubleGluing.vertex 0 0)
  let F₀ : FlagAt doubleGluing (doubleGluing.vertex 0 0) := ⟨(0, 1), rfl⟩
  have key (F G) (h : F.1.1 = G.1.1) (hG : G ∈ L.component F₀) : F ∈ L.component F₀ :=
    (eq_of_cellOf_eq (f := fun F => F ∈ L.component F₀)
      (fun _ _ _ => propext switch_mem_component_iff) (cellOf_two_of_corner_eq _ _
        (Subtype.ext (Prod.ext h ((h0 F).trans (h0 G).symm))))).mpr hG
  refine ⟨F₀, Set.eq_univ_of_forall fun F => ?_⟩
  have h : F.1.1 = 0 ∨ F.1.1 = (L.switch 2 F₀).1.1 := by
    generalize F.1.1 = t
    revert t
    decide
  exact h.elim (fun h => key F F₀ h (MulAction.mem_orbit_self _)) fun h =>
    key F (L.switch 2 F₀) h (switch_mem_component_iff.2 (MulAction.mem_orbit_self _))

end DoubledTetrahedron

section FigureEight

open TetrahedralGluing.Sanity

/-- The end of an edge of the figure-eight gluing that a flag lies at: `0` and `2` for the two ends
of one edge, `1` and `3` for those of the other. -/
def edgeEnd (F : GluingFlag.Flag (Fin 2)) : Fin 4 :=
  (![![![0, 0, 1, 1], ![2, 0, 2, 1], ![3, 0, 0, 0], ![3, 3, 2, 0]],
    ![![0, 3, 3, 0], ![1, 0, 0, 0], ![1, 2, 0, 1], ![2, 2, 3, 0]]] : Fin 2 → Fin 4 → Fin 4 → Fin 4)
    F.1 (F.2 0) (F.2 1)

/-- A flag at each end of an edge of the figure-eight gluing. -/
def edgeEndFlag : Fin 4 → GluingFlag.Flag (Fin 2) :=
  ![(0, 1), (0, swap 1 2), (0, swap 0 1), (0, swap 0 2 * swap 1 2)]

/-- The link of the vertex of the figure-eight gluing has four vertices. -/
theorem card_vertices_figureEight :
    Nat.card ((link figureEightGluing (figureEightGluing.vertex 0 0)).Cell 0) = 4 := by
  have hs : ∀ x, edgeEnd (edgeEndFlag x) = x := by decide
  have h2 : ∀ F, edgeEnd (GluingFlag.adjacent figureEightGluing 2 F) = edgeEnd F := by
    decide +kernel
  have h3 : ∀ F, edgeEnd (GluingFlag.adjacent figureEightGluing 3 F) = edgeEnd F := by
    decide +kernel
  have h : ∀ F, ∃ k < 12, walkFlag figureEightGluing F k = edgeEndFlag (edgeEnd F) := by
    decide +kernel
  rw [card_vertices (fun F => edgeEnd F.1)
    (fun x => ⟨edgeEndFlag x, figureEightGluing_vertex_eq _ _ _ _⟩) hs (fun F => h2 F.1)
    (fun F => h3 F.1) fun F => (h F.1).imp fun k h => h.2, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The link of the vertex of the figure-eight gluing has Euler characteristic zero, as the torus
around the figure-eight knot has. -/
theorem eulerChar_figureEight :
    (link figureEightGluing (figureEightGluing.vertex 0 0)).eulerChar = 0 := by
  have hC : Nat.card (CornerAt figureEightGluing (figureEightGluing.vertex 0 0)) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun c => figureEightGluing_vertex_eq _ _ _ _),
      Nat.card_eq_fintype_card]
    rfl
  have := two_mul_eulerChar figureEightGluing (figureEightGluing.vertex 0 0)
  rw [card_vertices_figureEight, hC] at this
  omega

end FigureEight

section Material

variable {τ : Type} (g : TetrahedralGluing τ)

/-- Flags with the same end of an edge lie in one orbit of the steps that keep it. -/
theorem endPair_eq_iff {F G : GluingFlag.Flag τ} :
    g.endPair (F.1, F.2 0, F.2 1) = g.endPair (G.1, G.2 0, G.2 1) ↔
      GluingFlag.Cell.mk g {2, 3} F = GluingFlag.Cell.mk g {2, 3} G := by
  refine GluingFlag.quot_mk_eq_iff (r := g.PairGlued) (p := fun F => (F.1, F.2 0, F.2 1))
    (fun F G h => ?_) (fun j hj F => ?_) (fun x y h => ?_) ?_
  · obtain ⟨t, σ⟩ := F
    obtain ⟨u, ρ⟩ := G
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    have key : ∀ π : Perm (Fin 4), π 0 = 0 → π 1 = 1 → π = 1 ∨ π = swap 2 3 := by decide
    obtain ⟨π, rfl⟩ : ∃ π, σ = ρ * π := ⟨ρ⁻¹ * σ, (mul_inv_cancel_left ρ σ).symm⟩
    rcases key π (ρ.injective h0) (ρ.injective h1) with rfl | rfl
    · rw [mul_one]
    · exact GluingFlag.Cell.mk_swap (by simp) (by decide) t ρ
  · obtain rfl | rfl := hj
    · rfl
    · exact g.endPair_map (F.2.injective.ne (by decide)) (F.2.injective.ne (by decide))
  · obtain ⟨t, i, j⟩ := x
    obtain ⟨a, hi, hj, rfl⟩ := h
    have hp : ((g.partner (t, a)).1, g.vertexMap (t, a) a) = g.partner (t, a) :=
      Prod.ext rfl (g.vertexMap_self (t, a))
    refine ⟨g.vertexMap (t, a) a, (g.vertexMap _).injective.ne hi,
      (g.vertexMap _).injective.ne hj, ?_⟩
    simp [hp, g.partner_partner, g.vertexMap_partner]
  · rintro ⟨t, σ⟩ _ ⟨a, h0, h1, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective a
    have hi : i = 2 ∨ i = 3 := by
      have h0 : i ≠ 0 := fun h => h0 (congrArg σ h)
      have h1 : i ≠ 1 := fun h => h1 (congrArg σ h)
      clear * - h0 h1
      decide +revert
    refine ⟨((g.partner (t, σ i)).1, g.vertexMap (t, σ i) * σ), rfl,
      GluingFlag.Cell.mk_cross (by simp) (fun t σ => ?_) t σ⟩
    obtain rfl | rfl := hi
    · exact GluingFlag.Cell.mk_swap (by simp) (by decide) t σ
    · rw [swap_self]
      rfl

/-- Two flags at a vertex belong to one vertex of the link exactly when they have the same end of an
edge. -/
theorem cellOf_zero_eq_iff {v : g.space} (F G : FlagAt g v) :
    (link g v).cellOf 0 F = (link g v).cellOf 0 G ↔
      g.endPair (F.1.1, F.1.2 0, F.1.2 1) = g.endPair (G.1.1, G.1.2 0, G.1.2 1) := by
  rw [endPair_eq_iff]
  constructor
  · refine eq_of_cellOf_eq (f := fun F : FlagAt g v => GluingFlag.Cell.mk g {2, 3} F.1)
      fun j hj F => ?_
    obtain rfl | rfl : j = 1 ∨ j = 2 := by revert hj; revert j; decide
    · exact GluingFlag.Cell.mk_adjacent (by simp) F.1
    · exact GluingFlag.Cell.mk_adjacent (by simp) F.1
  · intro h
    have key := GluingFlag.eq_of_mk_eq (f := fun F : GluingFlag.Flag τ =>
      {c : (link g v).Cell 0 | ∃ h : g.vertex F.1 (F.2 0) = v, (link g v).cellOf 0 ⟨F, h⟩ = c})
      (fun j hj F => ?_) h
    · obtain ⟨_, h⟩ := (Set.ext_iff.1 key ((link g v).cellOf 0 F)).1 ⟨F.2, rfl⟩
      exact h.symm
    · obtain ⟨i, hi, rfl⟩ : ∃ i : Fin 3, i ≠ 0 ∧ i.succ = j := by
        obtain rfl | rfl := hj
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩]
      have hv : g.vertex (GluingFlag.adjacent g i.succ F).1 ((GluingFlag.adjacent g i.succ F).2 0) =
          g.vertex F.1 (F.2 0) :=
        GluingFlag.vertex_eq_iff.2 (GluingFlag.Cell.mk_adjacent (Fin.succ_ne_zero i) F)
      ext c
      have key (h : g.vertex F.1 (F.2 0) = v) := cellOf_switch (S := link g v) hi ⟨F, h⟩
      exact ⟨fun ⟨h, hc⟩ => ⟨hv.symm.trans h, (key _).symm.trans hc⟩,
        fun ⟨h, hc⟩ => ⟨hv.trans h, (key h).trans hc⟩⟩

/-- The vertices of the link are the ends of edges at the vertex. -/
theorem card_vertices_eq (t : τ) (a : Fin 4) :
    Nat.card ((link g (g.vertex t a)).Cell 0) = Nat.card (g.EdgeFrom (g.cornerClass (t, a))) := by
  let κ (F : FlagAt g (g.vertex t a)) : g.EdgeFrom (g.cornerClass (t, a)) :=
    ⟨g.endPair (F.1.1, F.1.2 0, F.1.2 1), (g.vertex_eq_vertex_iff (F.1.1, F.1.2 0) (t, a)).1 F.2,
      fun h => absurd (F.1.2.injective ((g.isVertexPair_iff_of_eq h).2 rfl)) (by decide)⟩
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift κ fun F G h =>
    Subtype.ext ((cellOf_zero_eq_iff g F G).1 (Quotient.sound h))) ⟨?_, ?_⟩)
  · exact fun x y => Quotient.inductionOn₂ x y fun F G h =>
      (cellOf_zero_eq_iff g F G).2 (congrArg Subtype.val h)
  · rintro ⟨e, he, hne⟩
    obtain ⟨⟨u, i, j⟩, rfl⟩ := g.exists_endPair e
    have hij : i ≠ j := by
      rintro rfl
      exact hne he
    obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      clear * - hij
      decide +revert
    exact ⟨Quotient.mk'' ⟨(u, σ), (g.vertex_eq_vertex_iff (u, σ 0) (t, a)).2 he⟩, rfl⟩

open NormalSurface NormalSurfaces TetrahedralGluing in
/-- A surface in the glued space that cuts off a vertex is made of the triangles of the link: it has
one point on the edges of the triangulation for each vertex of the link. -/
theorem surfaceWeight_eq_card_vertices [Finite τ] {t : τ} {a : Fin 4} {S : Set g.space}
    (h : g.IsVertexLink (g.vertex t a) S) :
    g.surfaceWeight S = Nat.card ((link g (g.vertex t a)).Cell 0) := by
  classical
  let := Fintype.ofFinite g.EdgeClass
  let first (C : g.EdgeClass) : ℕ := if g.tail C.1 = g.cornerClass (t, a) then 1 else 0
  have hcard : Nat.card ((link g (g.vertex t a)).Cell 0) = ∑ C, first C := by
    rw [card_vertices_eq, Finset.sum_boole, Nat.cast_id, ← Nat.subtype_card
      (p := fun C : g.EdgeClass => g.tail C.1 = g.cornerClass (t, a)) _ (fun C => by simp)]
    exact Nat.card_congr
      { toFun := fun e => ⟨⟨e.1, fun hh => e.2.2 (hh.symm.trans e.2.1)⟩, e.2.1⟩
        invFun := fun C => ⟨C.1.1, C.2, fun hh => C.1.2 (C.2.trans hh.symm)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hinv : Function.Involutive g.reverseClass := fun C => by
    obtain ⟨o, rfl⟩ := g.exists_edgeClass C
    rfl
  have key := h.hasPieceCoordinates.two_mul_surfaceWeight
    (fun C => first C + first (g.reverseClass C)) fun o => by
      rw [edgeCount, arcSum_linkCoordinates_eq, arcSum_linkCoordinates_eq]
      simp only [first, reverseClass_edgeClass, ne_eq, (thirdCorner_ne o.1.2.1 o.1.2.2).1,
        (thirdCorner_ne o.1.2.1 o.1.2.2).2, not_false_iff, true_and]
      congr 1 <;> exact if_congr (g.vertex_eq_vertex_iff (o.1.1, _) (t, a)).symm rfl rfl
  have hsum : ∑ C, (first C + first (g.reverseClass C) + if g.reverseClass C = C then
      (first C + first (g.reverseClass C)) % 2 else 0) = 2 * ∑ C, first C := by
    rw [two_mul]
    nth_rw 2 [← Equiv.sum_comp (hinv.toPerm _) first]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs with hC
    · rw [Function.Involutive.coe_toPerm, hC]
      omega
    · rfl
  rw [hsum, ← hcard] at key
  cases hw : g.surfaceWeight S with
  | top =>
    rw [hw] at key
    norm_cast at key
  | coe w =>
    rw [hw] at key
    norm_cast at key ⊢
    omega

end Material

end Published2.VertexLink.Sanity
