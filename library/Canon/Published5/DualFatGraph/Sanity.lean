/-
Tests for the fat graph dual to an ideal triangulation.
-/
import Canon.Lemmas.Published5.DualFatGraph
import Canon.Lemmas.Published5.TriangulatedTorus
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealVertex
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# Tests for the fat graph dual to an ideal triangulation

The graph has a trivalent vertex in every triangle and a univalent one on every boundary edge.  Its
edges correspond to the edges of the triangulation and, if there is no boundary, the boundary
circles of its thickening to the ideal vertices.  Examples: the once-punctured torus, whose dual fat
graph has one boundary circle, and the sphere with three punctures, whose dual fat graph has three;
the two graphs differ only in their cyclic orders.  The dual fat graph of a once-punctured disc cut
along one arc has a loop and an external edge.
-/

namespace Published5

namespace DualFatGraphSanity

open Surface Surface.IdealRealization

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)
  (hT : ∀ e, T.IsInteriorEdge e)

/-- A function that a permutation preserves is constant on its cycles. -/
theorem eq_of_sameCycle {α β : Type*} [Finite α] {p : Equiv.Perm α} {V : α → β}
    (hV : ∀ a, V (p a) = V a) {a b : α} (h : p.SameCycle a b) : V a = V b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hV, ← ih ⟨n, rfl⟩]

/-! ### The vertices -/

/-- Around the vertex in a triangle the half-edges cross its sides in counterclockwise order. -/
theorem rot_inl (f : F) (k : Fin 3) : (dualFatGraph T).rot (.inl (f, k)) = .inl (f, k + 1) :=
  rfl

/-- Two half-edges have the same vertex exactly when they start in the same triangle, and the end of
an external edge on the boundary has a vertex of its own. -/
theorem sameCycle_rot_iff (a b : (dualFatGraph T).H) : (dualFatGraph T).rot.SameCycle a b ↔
    a = b ∨ ∃ f k l, a = .inl (f, k) ∧ b = .inl (f, l) := by
  have := T.finite_faces
  constructor
  · intro h
    have h1 := eq_of_sameCycle (V := Sum.map Prod.fst id) (fun a => by cases a <;> rfl) h
    rcases a with ⟨f, k⟩ | a <;> rcases b with ⟨g, l⟩ | b
    · obtain rfl := Sum.inl_injective h1
      exact Or.inr ⟨f, k, l, rfl, rfl⟩
    · exact absurd h1 Sum.inl_ne_inr
    · exact absurd h1 Sum.inr_ne_inl
    · exact Or.inl (congrArg _ (Sum.inr_injective h1))
  · rintro (rfl | ⟨f, k, l, rfl, rfl⟩)
    · exact .refl _ _
    have h1 : (dualFatGraph T).rot.SameCycle (.inl (f, k)) (.inl (f, k + 1)) :=
      Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    have h2 : (dualFatGraph T).rot.SameCycle (.inl (f, k)) (.inl (f, k + 1 + 1)) :=
      Equiv.Perm.sameCycle_apply_right.2 h1
    obtain rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ l = k + 1 + 1 := by
      fin_cases k <;> fin_cases l <;> simp
    exacts [.refl _ _, h1, h2]

/-! ### The edges -/

/-- The edge of the triangulation that a half-edge crosses. -/
def label : (dualFatGraph T).H → E
  | .inl h => T.side h.1 h.2
  | .inr h => T.side h.1.1 h.1.2

/-- Two different half-edges form an edge exactly when they cross the same edge of the
triangulation. -/
theorem opp_eq_iff (a b : (dualFatGraph T).H) :
    (dualFatGraph T).opp a = b ↔ b ≠ a ∧ label T b = label T a := by
  have h1 (a : (dualFatGraph T).H) : label T ((dualFatGraph T).opp a) = label T a := by
    rcases a with h | h
    · by_cases hb : IsBoundarySide T.side h.1 h.2
      · exact (congrArg (label T) (dualFatGraph.opposite_inl_of_isBoundarySide hb)).trans rfl
      · exact (congrArg (label T) (dualFatGraph.opposite_inl hb)).trans (partner_spec hb).2
    · rfl
  refine ⟨?_, fun ⟨hne, hl⟩ => ?_⟩
  · rintro rfl
    exact ⟨(dualFatGraph T).opp_ne a, h1 a⟩
  · rcases a with h | h <;> rcases b with h' | h'
    · have hne' : h' ≠ h := fun e => hne (congrArg _ e)
      refine (dualFatGraph.opposite_inl fun hb => hne' (hb h' hl)).trans ?_
      exact congrArg _ (eq_partner T.sideLeTwo (g := h'.1) (j := h'.2) hne' hl).symm
    · obtain rfl : h = h'.1 := h'.2 h hl.symm
      exact dualFatGraph.opposite_inl_of_isBoundarySide h'.2
    · exact congrArg Sum.inl (h.2 h' hl).symm
    · exact absurd (congrArg Sum.inr (Subtype.ext (h.2 h'.1 hl))) hne

/-- The edges of the dual fat graph correspond to the edges of the triangulation. -/
theorem edge_eq_iff (a b : (dualFatGraph T).H) :
    (dualFatGraph T).edge a = (dualFatGraph T).edge b ↔ label T a = label T b := by
  refine Quotient.eq.trans ⟨eq_of_sameCycle fun a => ((opp_eq_iff T a _).1 rfl).2, fun hs => ?_⟩
  by_cases hh : b = a
  · exact hh ▸ .refl _ _
  · rw [← (opp_eq_iff T a b).2 ⟨hh, hs.symm⟩]
    exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

/-- So the graph has as many edges as the triangulation, and a folded arc gives only one. -/
theorem card_edge : Nat.card (dualFatGraph T).Edge = Nat.card E := by
  refine Nat.card_congr (.ofBijective (Quotient.lift (label T) fun a b h =>
    (edge_eq_iff T a b).1 (Quotient.sound h)) ⟨?_, fun e => ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact (edge_eq_iff T a b).2 h
  · obtain ⟨f, k, rfl⟩ := T.side_surjective e
    exact ⟨(dualFatGraph T).edge (.inl (f, k)), rfl⟩

/-- The edge across a boundary edge is external: it ends on the boundary. -/
theorem isBoundaryEdge_iff (h : F × Fin 3) : T.IsBoundaryEdge (T.side h.1 h.2) ↔
    ∃ b, (dualFatGraph T).opp (.inl h) = .inr b := by
  constructor
  · rintro ⟨p, -, hp⟩
    have hb : IsBoundarySide T.side h.1 h.2 := fun q hq => (hp q hq).trans (hp h rfl).symm
    exact ⟨⟨h, hb⟩, dualFatGraph.opposite_inl_of_isBoundarySide hb⟩
  · rintro ⟨b, hb⟩
    obtain rfl : h = b.1 := Sum.inl_injective
      (((dualFatGraph T).opp_opp _).symm.trans (congrArg (dualFatGraph T).opp hb))
    exact ⟨b.1, rfl, fun q hq => b.2 q hq⟩

/-- The dual fat graph has the cyclic orders and the edges of the one that
`CombinatorialTriangulation.dualFatGraph` reads off the gluing pattern of the triangulation, where
the external edges are the fixed points of the pairing. -/
theorem eq_dualFatGraph_combinatorialTriangulation (Δ : CombinatorialTriangulation)
    (T : IdealTriangulation S Δ.Face Δ.Edge) (hs : T.side = Δ.side) (h : Δ.Face × Fin 3) :
    (dualFatGraph T).rot (.inl h) = .inl (Δ.dualFatGraph.2.1 h) ∧
      ((dualFatGraph T).opp (.inl h) = .inl (Δ.dualFatGraph.2.2 h) ∨
        Δ.dualFatGraph.2.2 h = h ∧ ∃ b, (dualFatGraph T).opp (.inl h) = .inr b) := by
  refine ⟨rfl, ?_⟩
  by_cases he : ∃ q, q ≠ h ∧ Δ.side q.1 q.2 = Δ.side h.1 h.2
  · have hc : Δ.dualFatGraph.2.2 h = he.choose := dif_pos he
    have h1 := he.choose_spec
    rw [← hc, ← hs] at h1
    exact Or.inl ((opp_eq_iff T _ _).2 ⟨fun e => h1.1 (Sum.inl_injective e), h1.2⟩)
  · have hb : IsBoundarySide T.side h.1 h.2 := fun p hp =>
      of_not_not fun hne => he ⟨p, hne, hs ▸ hp⟩
    exact Or.inr ⟨dif_neg he, ⟨h, hb⟩, dualFatGraph.opposite_inl_of_isBoundarySide hb⟩

/-! ### The boundary circles -/

include hT in
/-- If the surface has no boundary, the boundary circles of the thickened dual fat graph correspond
to the ideal vertices: two half-edges have the same circle on their left exactly when the vertices
on their left agree. -/
theorem sameCycle_facePerm_iff (h h' : F × Fin 3) :
    (dualFatGraph T).facePerm.SameCycle (.inl h) (.inl h') ↔
      T.vertex h.1 (h.2 + 1) = T.vertex h'.1 (h'.2 + 1) := by
  have := T.finite_faces
  refine ⟨fun hc => ?_, fun hv => ?_⟩
  · refine Sum.inl_injective (β := Unit) (eq_of_sameCycle
      (V := Sum.map (fun h : F × Fin 3 => T.vertex h.1 (h.2 + 1)) fun _ => ()) (fun a => ?_) hc)
    rcases a with h | h
    · have hp := partner_spec (not_isBoundarySide T hT h.1 h.2)
      refine (congrArg (Sum.map _ _) (dualFatGraph.facePerm_inl T hT h)).trans
        (congrArg Sum.inl ?_)
      change T.vertex _ ((partner T.side h.1 h.2).2 - 1 + 1) = _
      rw [sub_add_cancel]
      exact (IdealTriangulation.vertex_eq_of_side_eq T hp.2.symm hp.1.symm).2.symm
    · exact (not_isBoundarySide T hT _ _ h.2).elim
  · have key : ∀ p q : F × Fin 3, Relation.EqvGen (CornerGlued T.side) p q →
        (dualFatGraph T).facePerm.SameCycle (.inl (p.1, p.2 - 1)) (.inl (q.1, q.2 - 1)) := by
      intro p q hpq
      induction hpq with
      | rel p q h =>
        have h2 : q.2 - 1 = q.2 + 2 := by
          generalize q.2 = k
          fin_cases k <;> rfl
        have hp : p = partner T.side q.1 (q.2 - 1) := h2 ▸ eq_partner T.sideLeTwo h.1 h.2
        have hf := dualFatGraph.facePerm_inl T hT (q.1, q.2 - 1)
        rw [← hp] at hf
        exact hf ▸ (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).symm
      | refl p => exact .refl _ _
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih1 ih2 => exact ih1.trans ih2
    simpa using key _ _ (Quot.eqvGen_exact hv)

/-! ### The once-punctured torus and the sphere with three punctures -/

/-- Two triangles glued along their sides, the second one with its sides in the opposite order: the
sphere with three punctures. -/
def sphereSide : Fin 2 → Fin 3 → Fin 3 := fun f k => if f = 0 then k else -k

/-- The sphere with three punctures with its two triangles. -/
def sphere : IdealTriangulation (IdealRealization sphereSide) (Fin 2) (Fin 3) :=
  .ofSide sphereSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

theorem sphere_isInteriorEdge (e : Fin 3) : sphere.IsInteriorEdge e := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, sphereSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

/-- The fat graph dual to the triangulation of the once-punctured torus has one boundary circle,
which runs along all six half-edges. -/
theorem torus_sameCycle (h h' : Fin 2 × Fin 3) :
    (dualFatGraph triangulatedTorus).facePerm.SameCycle (.inl h) (.inl h') := by
  have h1 : triangulatedTorus.vertex 0 0 = triangulatedTorus.vertex 1 1 :=
    Quot.sound (by unfold CornerGlued; decide)
  have h2 : triangulatedTorus.vertex 1 1 = triangulatedTorus.vertex 0 2 :=
    Quot.sound (by unfold CornerGlued; decide)
  have h3 : triangulatedTorus.vertex 0 2 = triangulatedTorus.vertex 1 0 :=
    Quot.sound (by unfold CornerGlued; decide)
  have h4 : triangulatedTorus.vertex 1 0 = triangulatedTorus.vertex 0 1 :=
    Quot.sound (by unfold CornerGlued; decide)
  have h5 : triangulatedTorus.vertex 0 1 = triangulatedTorus.vertex 1 2 :=
    Quot.sound (by unfold CornerGlued; decide)
  have key (p : Fin 2 × Fin 3) :
      triangulatedTorus.vertex p.1 p.2 = triangulatedTorus.vertex 0 0 := by
    obtain ⟨f, k⟩ := p
    fin_cases f <;> fin_cases k <;> simp [h1, h2, h3, h4, h5]
  exact (sameCycle_facePerm_iff triangulatedTorus triangulatedTorus_isInteriorEdge h h').2
    ((key (h.1, h.2 + 1)).trans (key (h'.1, h'.2 + 1)).symm)

/-- The fat graph dual to the triangulation of the sphere with three punctures has three boundary
circles, each of which runs along one half-edge in each triangle. -/
theorem sphere_sameCycle_iff (h h' : Fin 2 × Fin 3) :
    (dualFatGraph sphere).facePerm.SameCycle (.inl h) (.inl h') ↔
      (if h.1 = 0 then h.2 + 1 else -h.2) = if h'.1 = 0 then h'.2 + 1 else -h'.2 := by
  have h1 (k : Fin 3) : sphere.vertex 1 (k + 1) = sphere.vertex 0 (-k) := by
    refine (IdealTriangulation.vertex_eq_of_side_eq sphere (f := 1) (g := 0) (k := k) (l := -k)
      rfl (by simp)).2
  have key (p : Fin 2 × Fin 3) : sphere.vertex p.1 (p.2 + 1) =
      sphere.vertex 0 (if p.1 = 0 then p.2 + 1 else -p.2) := by
    obtain ⟨f, k⟩ := p
    fin_cases f
    · rfl
    · exact h1 k
  rw [sameCycle_facePerm_iff _ sphere_isInteriorEdge, key h, key h']
  refine ⟨fun hv => ?_, congrArg _⟩
  exact congrArg (Quot.lift (fun p : Fin 2 × Fin 3 => if p.1 = 0 then p.2 else 1 - p.2)
    (by unfold CornerGlued; decide)) hv

/-! ### The once-punctured disc -/

/-- A triangle with two of its sides glued together: a disc with a puncture inside and another one
on its boundary. -/
def discSide : Fin 1 → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- The once-punctured disc with its one triangle, which is self-folded. -/
def disc : IdealTriangulation (IdealRealization discSide) (Fin 1) (Fin 2) :=
  .ofSide discSide (by decide) (by unfold SideLeTwo; decide)

/-- The dual fat graph of the once-punctured disc has one loop and one external edge. -/
theorem disc_opp : (dualFatGraph disc).opp (.inl (0, 0)) = .inl (0, 1) ∧
    ∃ b, (dualFatGraph disc).opp (.inl (0, 2)) = .inr b := by
  refine ⟨(opp_eq_iff disc _ _).2 ⟨fun e => absurd (Sum.inl_injective e) (by decide), rfl⟩,
    (isBoundaryEdge_iff disc (0, 2)).1 ?_⟩
  have key : ∃! p : Fin 1 × Fin 3, discSide p.1 p.2 = 1 := by
    unfold ExistsUnique
    decide
  exact key

end DualFatGraphSanity

end Published5
