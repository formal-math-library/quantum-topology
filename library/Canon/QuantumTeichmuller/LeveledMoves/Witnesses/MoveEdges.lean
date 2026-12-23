import Canon.QuantumTeichmuller.LeveledMoves

/-!
# The edges of the two sides of a 3-2 move

The five tetrahedra of a 3-2 move have their vertices among five points, so an edge of one of them
is a pair of points.  Two edges of tetrahedra of the one triangulation that have the same places as
two of the other are identified in both triangulations or in none, however the faces of the
bipyramid are glued.

## Main results

* `MoveEdges.edge_eq_of_edge_eq`: corresponding edges are identified together.
* `MoveEdges.weight_eq`: corresponding edges have equal weights.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation.MoveEdges

variable {X Y : OrderedTriangulation} {Rest : Type} {P Q : Fin 5 → Prop}

/-- The place of an edge of a tetrahedron: a pair of the five points, or an edge of a tetrahedron
outside the bipyramid. -/
def place {T : Type} (u : {a // P a} ⊕ Rest ≃ T) (x : T × TetEdge) :
    Finset (Fin 5) ⊕ Rest × TetEdge :=
  Sum.map (fun r => x.2.1.image r.1.succAbove) (fun o => (o, x.2)) (u.symm x.1)

@[simp]
theorem place_inl {T : Type} (u : {a // P a} ⊕ Rest ≃ T) (r : {a // P a}) (s : TetEdge) :
    place u (u (.inl r), s) = .inl (s.1.image r.1.succAbove) := by
  simp [place]

@[simp]
theorem place_inr {T : Type} (u : {a // P a} ⊕ Rest ≃ T) (o : Rest) (s : TetEdge) :
    place u (u (.inr o), s) = .inr (o, s) := by
  simp [place]

/-- The tetrahedra that omit two of the points are glued along their common face. -/
def Glued (u : {a // P a} ⊕ Rest ≃ X.Tet) : Prop :=
  ∀ (r r' : {a // P a}) (k l : Fin 4), r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
    X.partner (u (.inl r), k) = (u (.inl r'), l)

/-- The sides `s` and `s'` are the same triangle of the five points, or the same side of a
tetrahedron outside the bipyramid. -/
def Outer (u : {a // P a} ⊕ Rest ≃ X.Tet) (v : {a // Q a} ⊕ Rest ≃ Y.Tet) (s : X.Tet × Fin 4)
    (s' : Y.Tet × Fin 4) : Prop :=
  (∃ (r : {a // P a}) (a : {a // Q a}) (k l : Fin 4),
    r.1.succAbove k = a.1 ∧ a.1.succAbove l = r.1 ∧ s = (u (.inl r), k) ∧ s' = (v (.inl a), l)) ∨
    ∃ (o : Rest) (i : Fin 4), s = (u (.inr o), i) ∧ s' = (v (.inr o), i)

theorem Outer.symm {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4} (h : Outer u v s s') : Outer v u s' s := by
  rcases h with ⟨r, a, k, l, h1, h2, hs, hs'⟩ | ⟨o, i, hs, hs'⟩
  exacts [Or.inl ⟨a, r, l, k, h2, h1, hs', hs⟩, Or.inr ⟨o, i, hs', hs⟩]

theorem Outer.right_unique {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    {s : X.Tet × Fin 4} {s' t' : Y.Tet × Fin 4} (h : Outer u v s s') (h' : Outer u v s t') :
    s' = t' := by
  rcases h with ⟨r, a, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩ <;>
    rcases h' with ⟨r', a', k', l', hk', hl', e, rfl⟩ | ⟨o', i', e, rfl⟩ <;>
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at e
  · obtain ⟨rfl, rfl⟩ := e
    obtain rfl : a = a' := Subtype.ext (hk.symm.trans hk')
    rw [Fin.succAbove_right_injective (hl.trans hl'.symm)]
  · rw [e.1, e.2]

theorem succAbove_succAbove_eq : ∀ (r r' : Fin 5) (k l : Fin 4) (j : Fin 3),
    r.succAbove k = r' → r'.succAbove l = r →
      r.succAbove (k.succAbove j) = r'.succAbove (l.succAbove j) := by
  decide +kernel

theorem exists_common_side : ∀ (r r' : Fin 5) (s s' : TetEdge), r ≠ r' →
    s.1.image r.succAbove = s'.1.image r'.succAbove →
      ∃ k l : Fin 4, (r.succAbove k = r' ∧ r'.succAbove l = r) ∧ ∃ i j : Fin 3,
        s.1 = {k.succAbove i, k.succAbove j} ∧ s'.1 = {l.succAbove i, l.succAbove j} := by
  decide +kernel

/-- Edges of tetrahedra of the same place are the same edge of the triangulation. -/
theorem edge_eq_of_place {u : {a // P a} ⊕ Rest ≃ X.Tet} (h : Glued u) {x x' : X.Tet × TetEdge}
    (hx : place u x = place u x') : X.edge x.1 x.2 = X.edge x'.1 x'.2 := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := x'
  obtain ⟨z, rfl⟩ := u.surjective t
  obtain ⟨z', rfl⟩ := u.surjective t'
  rcases z with r | o <;> rcases z' with r' | o'
  · rw [place_inl, place_inl] at hx
    have hx := Sum.inl_injective hx
    by_cases hr : r = r'
    · subst hr
      rw [Subtype.ext (Finset.image_injective Fin.succAbove_right_injective hx)]
    · obtain ⟨k, l, ⟨hk, hl⟩, i, j, hs, hs'⟩ :=
        exists_common_side r.1 r'.1 s s' (fun e => hr (Subtype.ext e)) hx
      have hp := h r r' k l hk hl
      refine Quot.sound ⟨k, i, j, ?_, ?_, hs, ?_⟩
      · rw [hp]
        intro e
        exact hr (Sum.inl_injective (u.injective (congrArg Prod.fst e))).symm
      · exact (congrArg Prod.fst hp).symm
      · rw [hp]
        exact hs'
  · simp at hx
  · simp at hx
  · rw [place_inr, place_inr] at hx
    have hx := Prod.ext_iff.1 (Sum.inr_injective hx)
    obtain ⟨rfl, rfl⟩ : o = o' ∧ s = s' := hx
    rfl

/-- The edge from the `i`-th to the `j`-th vertex of a side has the same place on both sides. -/
theorem place_eq_of_outer {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4} (h : Outer u v s s') {x y : TetEdge} {i j : Fin 3}
    (hx : x.1 = {s.2.succAbove i, s.2.succAbove j})
    (hy : y.1 = {s'.2.succAbove i, s'.2.succAbove j}) : place v (s'.1, y) = place u (s.1, x) := by
  rcases h with ⟨r, a, k, l, hk, hl, rfl, rfl⟩ | ⟨o, k, rfl, rfl⟩
  · rw [place_inl, place_inl, hx, hy]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [succAbove_succAbove_eq _ _ k l i hk hl, succAbove_succAbove_eq _ _ k l j hk hl]
  · rw [place_inr, place_inr, Subtype.ext (hx.trans hy.symm)]

/-- The edges of `Y` formed by edges of tetrahedra of a given place: one or none. -/
def edgesAt (v : {a // Q a} ⊕ Rest ≃ Y.Tet) (z : Finset (Fin 5) ⊕ Rest × TetEdge) : Set Y.Edge :=
  {E | ∃ y, place v y = z ∧ Y.edge y.1 y.2 = E}

/-- Edges of tetrahedra that are identified in the one triangulation have the places of the same
edge of the other, or both of none. -/
theorem edgesAt_eq {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    (hPQ : ∀ a, P a ∨ Q a) (hu : Glued u) (hv : Glued v)
    (h : ∀ s s', Outer u v s s' → X.partner s ≠ s →
      Y.partner s' ≠ s' ∧ Outer u v (X.partner s) (Y.partner s'))
    {x x' : X.Tet × TetEdge} (he : X.edge x.1 x.2 = X.edge x'.1 x'.2) :
    edgesAt v (place u x) = edgesAt v (place u x') := by
  refine congrArg (Quot.lift (fun x => edgesAt v (place u x)) ?_) he
  rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨i, j, k, hp, ht', hs, hs'⟩
  dsimp only at hp ht' hs hs'
  have hjk : j ≠ k := by
    rintro rfl
    have := s.2
    rw [hs] at this
    simp at this
  have key : ∀ w, Outer u v (t, i) w →
      edgesAt v (place u (t, s)) = edgesAt v (place u (t', s')) := by
    intro w hw
    obtain ⟨hwp, hw'⟩ := h _ _ hw hp
    let y₀ : Y.Tet × TetEdge := (w.1, ⟨{w.2.succAbove j, w.2.succAbove k},
      Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩)
    let y₁ : Y.Tet × TetEdge := ((Y.partner w).1,
      ⟨{(Y.partner w).2.succAbove j, (Y.partner w).2.succAbove k},
      Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩)
    have h0 : place v y₀ = place u (t, s) := place_eq_of_outer hw hs rfl
    have h1 : place v y₁ = place u (t', s') := by
      rw [ht']
      exact place_eq_of_outer hw' hs' rfl
    have h01 : Y.edge y₀.1 y₀.2 = Y.edge y₁.1 y₁.2 :=
      Quot.sound ⟨w.2, j, k, hwp, rfl, rfl, rfl⟩
    ext E
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y₁, h1, h01.symm.trans (edge_eq_of_place hv (h0.trans hy.symm))⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y₀, h0, h01.trans (edge_eq_of_place hv (h1.trans hy.symm))⟩
  obtain ⟨r | o, rfl⟩ := u.surjective t
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne r.1 i).symm
    by_cases hc : P (r.1.succAbove i)
    · have e := hu r ⟨_, hc⟩ i l rfl hl
      rw [ht', e, place_inl, place_inl, hs, hs', e]
      simp only [Finset.image_insert, Finset.image_singleton]
      rw [succAbove_succAbove_eq _ _ i l j rfl hl, succAbove_succAbove_eq _ _ i l k rfl hl]
    · exact key _ (Or.inl ⟨r, ⟨_, (hPQ _).resolve_left hc⟩, i, l, rfl, hl, rfl, rfl⟩)
  · exact key _ (Or.inr ⟨o, i, rfl, rfl⟩)

/-- Edges of tetrahedra that are identified in the one triangulation are so in the other. -/
theorem edge_eq_of_edge_eq {u : {a // P a} ⊕ Rest ≃ X.Tet} {v : {a // Q a} ⊕ Rest ≃ Y.Tet}
    (hPQ : ∀ a, P a ∨ Q a) (hu : Glued u) (hv : Glued v)
    (h : ∀ s s', Outer u v s s' → X.partner s ≠ s →
      Y.partner s' ≠ s' ∧ Outer u v (X.partner s) (Y.partner s'))
    {x x' : X.Tet × TetEdge} {y y' : Y.Tet × TetEdge} (hy : place v y = place u x)
    (hy' : place v y' = place u x') (he : X.edge x.1 x.2 = X.edge x'.1 x'.2) :
    Y.edge y.1 y.2 = Y.edge y'.1 y'.2 := by
  obtain ⟨y₁, h1, h2⟩ : Y.edge y.1 y.2 ∈ edgesAt v (place u x') :=
    edgesAt_eq hPQ hu hv h he ▸ ⟨y, hy, rfl⟩
  exact h2.symm.trans (edge_eq_of_place hv (h1.trans hy'.symm))

open Classical in
/-- The weight of an edge, sorted by the places of the edges of tetrahedra that form it. -/
theorem weight_eq_sum_places [Fintype {a // P a}] [Fintype Rest] (u : {a // P a} ⊕ Rest ≃ X.Tet)
    (α : X.Shape) {E : X.Edge} {W : Finset (Fin 5) ⊕ Rest × TetEdge → Prop}
    (hW : ∀ x : X.Tet × TetEdge, X.edge x.1 x.2 = E ↔ W (place u x)) :
    α.weight E =
      (∑ w : Finset (Fin 5), if W (.inl w) then ∑ r : {a // P a}, ∑ s : TetEdge,
        if s.1.image r.1.succAbove = w then α.angle (u (.inl r)) s.parameterIndex else 0 else 0) +
      ∑ o : Rest, ∑ s : TetEdge,
        if W (.inr (o, s)) then α.angle (u (.inr o)) s.parameterIndex else 0 := by
  have hW' : ∀ t s, X.edge t s = E ↔ W (place u (t, s)) := fun t s => hW (t, s)
  rw [Shape.weight, Fintype.sum_prod_type, ← u.sum_comp, Fintype.sum_sum_type]
  simp only [hW', place_inl, place_inr]
  congr 1
  have hw : ∀ w : Finset (Fin 5), (if W (.inl w) then ∑ r : {a // P a}, ∑ s : TetEdge,
      if s.1.image r.1.succAbove = w then α.angle (u (.inl r)) s.parameterIndex else 0 else 0) =
      ∑ r : {a // P a}, ∑ s : TetEdge, if s.1.image r.1.succAbove = w then
        if W (.inl w) then α.angle (u (.inl r)) s.parameterIndex else 0 else 0 := fun w => by
    by_cases h : W (.inl w) <;> simp [h]
  simp only [hw]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end QuantumTeichmuller.OrderedTriangulation.MoveEdges

end
