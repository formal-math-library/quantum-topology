import Canon.Lemmas.Links3.Triangulation.SimplexBoundary
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.SpineCalculus.QuasiRegular.OuterSides
import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Canon.Published3.Triangulation.BubbleMove
import Canon.SpineCalculus.HMoves
import Mathlib.Tactic.FinCases

/-!
# Tests of the bubble move on gluings with a link
-/

namespace Published3.LinkedGluing

open Equiv TuraevViro

universe u

variable {τ : Type u}

/-! ### Helpers: the edges before and after the move -/

/-- The edge of a tetrahedron carried along a renumbering of the vertices. -/
private def mapEdge (π : Perm (Fin 4)) (s : TetrahedronEdge) : TetrahedronEdge :=
  ⟨(s : Sym2 (Fin 4)).map π, by
    rw [Sym2.isDiag_map π.injective]
    exact s.2⟩

private theorem mapEdge_mapEdge (π ρ : Perm (Fin 4)) (s : TetrahedronEdge) :
    mapEdge π (mapEdge ρ s) = mapEdge (π * ρ) s :=
  Subtype.ext (Sym2.map_map _)

private theorem mapEdge_one (s : TetrahedronEdge) : mapEdge 1 s = s :=
  Subtype.ext (congrFun Sym2.map_id' (s : Sym2 (Fin 4)))

private theorem mem_mapEdge {π : Perm (Fin 4)} {s : TetrahedronEdge} {a : Fin 4} :
    a ∈ (mapEdge π s : Sym2 (Fin 4)) ↔ π⁻¹ a ∈ (s : Sym2 (Fin 4)) := by
  simp [mapEdge, Sym2.mem_map, Perm.inv_def, ← Equiv.eq_symm_apply]

private theorem edge_glue (g : TetrahedralGluing τ) (f : τ × Fin 4) (s : TetrahedronEdge)
    (h : f.2 ∉ (s : Sym2 (Fin 4))) :
    (Quot.mk g.EdgeGlued (f.1, s) : g.Edge) =
      Quot.mk _ ((g.partner f).1, mapEdge (g.vertexMap f) s) :=
  Quot.sound ⟨f.2, h, rfl, rfl⟩

private theorem exists_side (s : TetrahedronEdge) (h : (3 : Fin 4) ∉ (s : Sym2 (Fin 4))) :
    ∃ a : Fin 4, a ≠ 3 ∧ a ∉ (s : Sym2 (Fin 4)) := by
  revert s
  decide

private theorem lift_sound {α : Type*} (g : TetrahedralGluing τ) (φ : τ × TetrahedronEdge → α)
    (h : ∀ (f : τ × Fin 4) (s : TetrahedronEdge), f.2 ∉ (s : Sym2 (Fin 4)) →
      φ (f.1, s) = φ ((g.partner f).1, mapEdge (g.vertexMap f) s)) :
    ∀ x y, g.EdgeGlued x y → φ x = φ y := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨a, ha, ht, hs⟩
  obtain rfl := ht
  obtain rfl : s' = mapEdge (g.vertexMap (t, a)) s := Subtype.ext hs
  exact h (t, a) s ha

namespace BubblePlace

variable {K : Data τ} (P : BubblePlace K) [DecidableEq τ]

private theorem glue_face : P.gluing.partner (.inl P.face.1, P.face.2) = (.inr 0, 3) ∧
    P.gluing.vertexMap (.inl P.face.1, P.face.2) = P.names⁻¹ :=
  ⟨if_pos rfl, if_pos rfl⟩

private theorem glue_other :
    P.gluing.partner (.inl (K.1.partner P.face).1, (K.1.partner P.face).2) = (.inr 1, 3) ∧
      P.gluing.vertexMap (.inl (K.1.partner P.face).1, (K.1.partner P.face).2) =
        P.names⁻¹ * K.1.vertexMap (K.1.partner P.face) :=
  ⟨(if_neg (K.1.partner_ne _)).trans (if_pos rfl), (if_neg (K.1.partner_ne _)).trans (if_pos rfl)⟩

private theorem glue_keep {f : τ × Fin 4} (h : f ≠ P.face) (h' : f ≠ K.1.partner P.face) :
    P.gluing.partner (.inl f.1, f.2) = (.inl (K.1.partner f).1, (K.1.partner f).2) ∧
      P.gluing.vertexMap (.inl f.1, f.2) = K.1.vertexMap f :=
  ⟨(if_neg h).trans (if_neg h'), (if_neg h).trans (if_neg h')⟩

private theorem glue_inner {i : Fin 2} {a : Fin 4} (h : a ≠ 3) :
    P.gluing.partner (.inr i, a) = (.inr (1 - i), a) ∧ P.gluing.vertexMap (.inr i, a) = 1 :=
  ⟨if_pos h, if_pos h⟩

private theorem glue_outer_zero : P.gluing.partner (.inr 0, 3) = (.inl P.face.1, P.face.2) ∧
    P.gluing.vertexMap (.inr 0, 3) = P.names :=
  ⟨rfl, rfl⟩

private theorem glue_outer_one :
    P.gluing.partner (.inr 1, 3) = (.inl (K.1.partner P.face).1, (K.1.partner P.face).2) ∧
      P.gluing.vertexMap (.inr 1, 3) = K.1.vertexMap P.face * P.names :=
  ⟨rfl, rfl⟩

/-- The edge of the old gluing at an edge after the move, or the new edge that it is. -/
private def toOld : P.gluing.Edge → K.1.Edge ⊕ TetrahedronEdge :=
  Quot.lift (fun x => match x with
    | (.inl t, s) => .inl (Quot.mk _ (t, s))
    | (.inr _, s) => if (3 : Fin 4) ∈ (s : Sym2 (Fin 4)) then .inr s
        else .inl (Quot.mk _ (P.tet, mapEdge P.names s))) (lift_sound _ _ (by
    rintro ⟨t | i, a⟩ s ha
    · by_cases h : (t, a) = P.face
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        have h3 : (3 : Fin 4) ∉ (mapEdge P.names⁻¹ s : Sym2 (Fin 4)) := by
          rw [mem_mapEdge, inv_inv]
          exact ha
        rw [P.glue_face.1, P.glue_face.2]
        simp only [if_neg h3, mapEdge_mapEdge, mul_inv_cancel, mapEdge_one]
        rfl
      · by_cases h' : (t, a) = K.1.partner P.face
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
          have h3 : (3 : Fin 4) ∉
              (mapEdge (P.names⁻¹ * K.1.vertexMap (K.1.partner P.face)) s : Sym2 (Fin 4)) := by
            rw [mem_mapEdge, mul_inv_rev, inv_inv, K.1.vertexMap_partner, inv_inv, Perm.mul_apply]
            rwa [show P.names 3 = P.face.2 from rfl, K.1.vertexMap_self]
          rw [P.glue_other.1, P.glue_other.2]
          simp only [if_neg h3, mapEdge_mapEdge, mul_inv_cancel_left]
          have := edge_glue K.1 (K.1.partner P.face) s ha
          rw [K.1.partner_partner] at this
          exact congrArg _ this
        · rw [(P.glue_keep h h').1, (P.glue_keep h h').2]
          exact congrArg _ (edge_glue K.1 (t, a) s ha)
    · by_cases h3 : a = 3
      · subst h3
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · rw [P.glue_outer_zero.1, P.glue_outer_zero.2]
          simp only [if_neg ha]
          rfl
        · rw [P.glue_outer_one.1, P.glue_outer_one.2]
          simp only [if_neg ha, ← mapEdge_mapEdge]
          refine congrArg _ (edge_glue K.1 P.face (mapEdge P.names s) ?_)
          rw [mem_mapEdge]
          simpa [face] using ha
      · rw [(P.glue_inner h3).1, (P.glue_inner h3).2, mapEdge_one]))

/-- The edge after the move at an edge of the old gluing. -/
private def ofOld : K.1.Edge → P.gluing.Edge :=
  Quot.lift (fun x => Quot.mk _ (.inl x.1, x.2)) (lift_sound _ _ (by
    rintro f s ha
    by_cases h : f = P.face
    · subst h
      have h3 : (3 : Fin 4) ∉ (mapEdge P.names⁻¹ s : Sym2 (Fin 4)) := by
        rw [mem_mapEdge, inv_inv]
        exact ha
      obtain ⟨a, ha3, has⟩ := exists_side _ h3
      have e1 := edge_glue P.gluing (.inl P.face.1, P.face.2) s ha
      have e2 := edge_glue P.gluing (.inr 0, a) _ has
      have e3 := edge_glue P.gluing (.inr 1, 3) _ h3
      rw [P.glue_face.1, P.glue_face.2] at e1
      rw [(P.glue_inner ha3).1, (P.glue_inner ha3).2, mapEdge_one] at e2
      rw [P.glue_outer_one.1, P.glue_outer_one.2, mapEdge_mapEdge, mul_inv_cancel_right] at e3
      exact e1.trans (e2.trans e3)
    · by_cases h' : f = K.1.partner P.face
      · subst h'
        have h3 : (3 : Fin 4) ∉
            (mapEdge (P.names⁻¹ * K.1.vertexMap (K.1.partner P.face)) s : Sym2 (Fin 4)) := by
          rw [mem_mapEdge, mul_inv_rev, inv_inv, K.1.vertexMap_partner, inv_inv, Perm.mul_apply]
          rwa [show P.names 3 = P.face.2 from rfl, K.1.vertexMap_self]
        obtain ⟨a, ha3, has⟩ := exists_side _ h3
        have e1 := edge_glue P.gluing (.inl (K.1.partner P.face).1, (K.1.partner P.face).2) s ha
        have e2 := edge_glue P.gluing (.inr 1, a) _ has
        have e3 := edge_glue P.gluing (.inr 0, 3) _ h3
        rw [P.glue_other.1, P.glue_other.2] at e1
        rw [(P.glue_inner ha3).1, (P.glue_inner ha3).2, mapEdge_one] at e2
        rw [P.glue_outer_zero.1, P.glue_outer_zero.2, mapEdge_mapEdge, mul_inv_cancel_left] at e3
        rw [K.1.partner_partner]
        exact e1.trans (e2.trans e3)
      · have e1 := edge_glue P.gluing (.inl f.1, f.2) s ha
        rwa [(P.glue_keep h h').1, (P.glue_keep h h').2] at e1))

private theorem toOld_ofOld (e : K.1.Edge) : P.toOld (P.ofOld e) = .inl e := by
  induction e using Quot.ind
  rfl

/-! ### The link after the move -/

/-- An old edge is in the new link exactly when it was in the link and is not `v₂v₃`. -/
theorem edge_inl_mem_link_iff (t : τ) (k l : Fin 4) (h : k ≠ l) :
    P.gluing.edge (.inl t) k l h ∈ P.result.2 ↔
      K.1.edge t k l h ∈ K.2 ∧ K.1.edge t k l h ≠
        K.1.edge P.tet (P.names 1) (P.names 2) (P.names.injective.ne (by decide)) := by
  refine ⟨?_, fun ⟨h1, h2⟩ => .inl ⟨t, k, l, h, h1, h2, rfl⟩⟩
  rintro (⟨t', k', l', h', h1, h2, h3⟩ | h3 | h3)
  · have e : K.1.edge t' k' l' h' = K.1.edge t k l h := Sum.inl_injective (congrArg P.toOld h3)
    exact ⟨e ▸ h1, e ▸ h2⟩
  · exact absurd (congrArg P.toOld h3) Sum.inl_ne_inr
  · exact absurd (congrArg P.toOld h3) Sum.inl_ne_inr

private theorem toOld_new (i : Fin 2) (k : Fin 4) (h : (3 : Fin 4) ≠ k) :
    P.toOld (P.gluing.edge (.inr i) 3 k h) = .inr (tetrahedronEdge 3 k h) := by
  have h3 : (3 : Fin 4) ∈ (tetrahedronEdge 3 k h : Sym2 (Fin 4)) := Sym2.mem_mk_left 3 k
  change (if (3 : Fin 4) ∈ (tetrahedronEdge 3 k h : Sym2 (Fin 4)) then
    Sum.inr (tetrahedronEdge 3 k h) else
      Sum.inl (Quot.mk _ (P.tet, mapEdge P.names (tetrahedronEdge 3 k h)))) = _
  exact if_pos h3

private theorem edge_new (i : Fin 2) (k : Fin 4) (h : (3 : Fin 4) ≠ k) :
    P.gluing.edge (.inr i) 3 k h = P.gluing.edge (.inr 0) 3 k h := by
  have hi : i = 0 ∨ i = 1 := by omega
  obtain rfl | rfl := hi
  · rfl
  · obtain ⟨a, ha, ha'⟩ : ∃ a : Fin 4, a ≠ 3 ∧ a ∉ (tetrahedronEdge 3 k h : Sym2 (Fin 4)) := by
      revert k
      decide
    have := edge_glue P.gluing (.inr 1, a) _ ha'
    rwa [(P.glue_inner ha).1, (P.glue_inner ha).2, mapEdge_one] at this

/-- At the new vertex the link has the two edges to `v₂` and `v₃`, in both new tetrahedra. -/
theorem edge_inr_mem_link_iff (i : Fin 2) (k : Fin 4) (h : (3 : Fin 4) ≠ k) :
    P.gluing.edge (.inr i) 3 k h ∈ P.result.2 ↔ k = 1 ∨ k = 2 := by
  have eq_of : ∀ k' (h' : (3 : Fin 4) ≠ k'),
      P.gluing.edge (.inr i) 3 k h = P.gluing.edge (.inr 0) 3 k' h' → k = k' := fun k' h' e => by
    have := congrArg P.toOld e
    rw [toOld_new, toOld_new] at this
    have := congrArg Subtype.val (Sum.inr_injective this)
    simp only [tetrahedronEdge, Sym2.eq_iff] at this
    omega
  constructor
  · rintro (⟨t', k', l', h', -, -, h3⟩ | h3 | h3)
    · exact absurd (congrArg P.toOld h3) (by rw [toOld_new]; exact Sum.inl_ne_inr)
    · exact .inl (eq_of _ _ h3)
    · exact .inr (eq_of _ _ h3)
  · rintro (rfl | rfl)
    · exact .inr (.inl (P.edge_new i 1 h))
    · exact .inr (.inr (P.edge_new i 2 h))

/-- The gluing after the move comes from the old one by a 0–2 move at the face. -/
theorem isMove02_gluing : TetrahedralGluing.IsMove02 K.1 P.gluing :=
  ⟨P.face, 3, fun k hk => ⟨(P.glue_inner hk).1, (P.glue_inner hk).2⟩, P.glue_face.1,
    P.glue_other.1, by rw [P.glue_other.2, P.glue_face.2, K.1.vertexMap_partner],
    fun _ h h' => P.glue_keep h h'⟩

/-- The edge `v₂v₃` of the face is in the link before the move and not after it. -/
theorem oldEdge_leaves_link :
    K.1.edge P.tet (P.names 1) (P.names 2) (P.names.injective.ne (by decide)) ∈ K.2 ∧
      P.gluing.edge (.inl P.tet) (P.names 1) (P.names 2) (P.names.injective.ne (by decide)) ∉
        P.result.2 :=
  ⟨P.mem_link, fun h => ((P.edge_inl_mem_link_iff _ _ _ _).1 h).2 rfl⟩

private theorem exists_eq (e : P.gluing.Edge) :
    (∃ e', P.ofOld e' = e) ∨ ∃ k h, P.gluing.edge (.inr 0) 3 k h = e := by
  obtain ⟨⟨t | i, s⟩, rfl⟩ := Quot.exists_rep e
  · exact .inl ⟨Quot.mk _ (t, s), rfl⟩
  · by_cases h3 : (3 : Fin 4) ∈ (s : Sym2 (Fin 4))
    · obtain ⟨k, hk⟩ := h3
      have h : (3 : Fin 4) ≠ k := fun e => s.2 (by rw [hk, e]; rfl)
      obtain rfl : s = tetrahedronEdge 3 k h := Subtype.ext hk
      exact .inr ⟨k, h, (P.edge_new i k h).symm⟩
    · have hi : i = 0 ∨ i = 1 := by omega
      have := edge_glue P.gluing (.inr i, 3) s h3
      obtain rfl | rfl := hi
      · rw [P.glue_outer_zero.1, P.glue_outer_zero.2] at this
        exact .inl ⟨Quot.mk _ (P.face.1, _), this.symm⟩
      · rw [P.glue_outer_one.1, P.glue_outer_one.2] at this
        exact .inl ⟨Quot.mk _ ((K.1.partner P.face).1, _), this.symm⟩

/-- The move adds three edges. -/
theorem card_edge_gluing [Finite τ] : Nat.card P.gluing.Edge = Nat.card K.1.Edge + 3 := by
  have : Finite K.1.Edge := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  let f : K.1.Edge ⊕ {k : Fin 4 // (3 : Fin 4) ≠ k} → P.gluing.Edge :=
    Sum.elim P.ofOld fun k => P.gluing.edge (.inr 0) 3 k.1 k.2
  have hf : Function.Bijective f := by
    refine ⟨?_, fun e => ?_⟩
    · have key : ∀ x, P.toOld (f x) =
          Sum.map id (fun k : {k : Fin 4 // (3 : Fin 4) ≠ k} => tetrahedronEdge 3 k.1 k.2) x := by
        rintro (e | k)
        · exact P.toOld_ofOld e
        · exact P.toOld_new 0 k.1 k.2
      intro x y h
      refine Sum.map_injective.2 ⟨Function.injective_id, ?_⟩ ((key x).symm.trans
        ((congrArg P.toOld h).trans (key y)))
      decide
    · obtain ⟨e', rfl⟩ | ⟨k, h, rfl⟩ := P.exists_eq e
      · exact ⟨.inl e', rfl⟩
      · exact ⟨.inr ⟨k, h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]
  congr 1
  rw [Nat.card_eq_fintype_card]
  decide

end BubblePlace

/-! ### H-triangulations -/

/-- The ends of an edge of a gluing are known from the edge. -/
private theorem ends_eq (g : TetrahedralGluing τ) {t t' : τ} {k l k' l' : Fin 4} {h : k ≠ l}
    {h' : k' ≠ l'} (e : g.edge t k l h = g.edge t' k' l' h') :
    s(g.vertex t k, g.vertex t l) = s(g.vertex t' k', g.vertex t' l') :=
  congrArg (Quot.lift (fun x : τ × TetrahedronEdge => (x.2 : Sym2 (Fin 4)).map (g.vertex x.1)) (by
    rintro ⟨s, x⟩ ⟨_, y⟩ ⟨b, hb, rfl, hy⟩
    change Sym2.map _ _ = Sym2.map _ (y : Sym2 (Fin 4))
    rw [hy, Sym2.map_map]
    refine Sym2.map_congr fun c hc => (g.vertex_vertexMap (s, b) (c := c) ?_).symm
    rintro rfl
    exact hb hc)) e

/-- The ends of an edge. -/
private theorem exists_edge_iff (g : TetrahedralGluing τ) {t : τ} {a b : Fin 4} (h : a ≠ b)
    (v : g.space) : (∃ s k l h', g.edge s k l h' = g.edge t a b h ∧ g.vertex s k = v) ↔
      g.vertex t a = v ∨ g.vertex t b = v := by
  constructor
  · rintro ⟨s, k, l, h', e, rfl⟩
    have := ends_eq g e ▸ Sym2.mem_mk_left (g.vertex s k) (g.vertex s l)
    exact (Sym2.mem_iff.1 this).imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    · exact ⟨t, a, b, h, rfl, rfl⟩
    · exact ⟨t, b, a, h.symm, congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap)), rfl⟩

/-- The two laws of an H-triangulation. -/
private def IsHTriangulation (K : Data τ) : Prop :=
  (∀ t, Function.Injective (K.1.vertex t)) ∧ ∀ t a,
    {e ∈ K.2 | ∃ s k l h, K.1.edge s k l h = e ∧ K.1.vertex s k = K.1.vertex t a}.ncard = 2

namespace BubblePlace

variable {K : Data τ} (P : BubblePlace K) [DecidableEq τ]

private theorem vertex_inr (i : Fin 2) {a : Fin 4} (ha : a ≠ 3) :
    P.gluing.vertex (.inr i) a = P.gluing.vertex (.inl P.tet) (P.names a) := by
  have h0 : P.gluing.vertex (.inr 0) a = P.gluing.vertex (.inl P.tet) (P.names a) := by
    have := P.gluing.vertex_vertexMap (.inr 0, 3) (c := a) ha
    rw [P.glue_outer_zero.1, P.glue_outer_zero.2] at this
    exact this.symm
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact h0
  · obtain ⟨b, hb, hab⟩ := (by decide : ∀ a : Fin 4, ∃ b, b ≠ 3 ∧ a ≠ b) a
    have := P.gluing.vertex_vertexMap (.inr 1, b) (c := a) hab
    rw [(P.glue_inner hb).1, (P.glue_inner hb).2] at this
    exact this.symm.trans h0

/-- The old vertex at a corner after the move, if there is one. -/
private def oldVertex : τ ⊕ Fin 2 → Fin 4 → Option K.1.space :=
  Sum.elim (fun t a => some (K.1.vertex t a))
    fun _ a => if a = 3 then none else some (K.1.vertex P.tet (P.names a))

private theorem oldVertex_vertexMap (f : (τ ⊕ Fin 2) × Fin 4) (c : Fin 4) (hc : c ≠ f.2) :
    P.oldVertex (P.gluing.partner f).1 (P.gluing.vertexMap f c) = P.oldVertex f.1 c := by
  have hn (g : τ × Fin 4) {c} (hc : c ≠ g.2) := K.1.vertex_vertexMap g hc
  obtain ⟨t | i, b⟩ := f
  · by_cases h : (t, b) = P.face
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have h3 : P.names⁻¹ c ≠ 3 := fun e => hc (Perm.inv_eq_iff_eq.1 e)
      rw [P.glue_face.1, P.glue_face.2]
      refine (if_neg h3).trans (congrArg some (congrArg (K.1.vertex P.tet) ?_))
      exact P.names.apply_symm_apply c
    · by_cases h' : (t, b) = K.1.partner P.face
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        have h3 : (P.names⁻¹ * K.1.vertexMap (K.1.partner P.face)) c ≠ 3 := fun e => hc <| by
          refine (K.1.vertexMap (K.1.partner P.face)).injective ?_
          rw [K.1.vertexMap_self, K.1.partner_partner]
          exact Perm.inv_eq_iff_eq.1 e
        have := hn (K.1.partner P.face) hc
        rw [K.1.partner_partner] at this
        rw [P.glue_other.1, P.glue_other.2]
        refine (if_neg h3).trans (congrArg some (Eq.trans (congrArg (K.1.vertex P.tet) ?_) this))
        exact P.names.apply_symm_apply _
      · rw [(P.glue_keep h h').1, (P.glue_keep h h').2]
        exact congrArg some (hn (t, b) hc)
  · by_cases h3 : b = 3
    · subst h3
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [P.glue_outer_zero.1, P.glue_outer_zero.2]
        exact (if_neg hc).symm
      · rw [P.glue_outer_one.1, P.glue_outer_one.2]
        refine Eq.trans ?_ (if_neg hc).symm
        exact congrArg some (hn P.face (c := P.names c) (P.names.injective.ne hc))
    · rw [(P.glue_inner h3).1, (P.glue_inner h3).2]
      rfl

/-- Old corners are at one vertex after the move exactly when they were before. -/
private theorem vertex_inl_eq_iff (t t' : τ) (a a' : Fin 4) :
    P.gluing.vertex (.inl t) a = P.gluing.vertex (.inl t') a' ↔
      K.1.vertex t a = K.1.vertex t' a' := by
  refine ⟨fun h => Option.some_injective _ (P.gluing.names_eq_of_vertex_eq P.oldVertex_vertexMap h),
    K.1.names_eq_of_vertex_eq (n := fun t => P.gluing.vertex (.inl t)) fun f c hc => ?_⟩
  have key (c : Fin 4) (hc : c ≠ P.face.2) : P.gluing.vertex (.inl (K.1.partner P.face).1)
      (K.1.vertexMap P.face c) = P.gluing.vertex (.inl P.face.1) c := by
    have h3 : P.names⁻¹ c ≠ 3 := fun e => hc (Perm.inv_eq_iff_eq.1 e)
    have h1 := P.gluing.vertex_vertexMap (.inr 1, 3) h3
    have h2 := P.vertex_inr 1 h3
    have h4 : P.names (P.names⁻¹ c) = c := P.names.apply_symm_apply c
    rw [P.glue_outer_one.1, P.glue_outer_one.2, Perm.mul_apply, h4] at h1
    rw [h4] at h2
    exact h1.trans h2
  by_cases h : f = P.face
  · subst h
    exact key c hc
  by_cases h' : f = K.1.partner P.face
  · subst h'
    have h1 : K.1.vertexMap P.face (K.1.vertexMap (K.1.partner P.face) c) = c := by
      rw [K.1.vertexMap_partner]
      exact (K.1.vertexMap P.face).apply_symm_apply c
    have h2 := key (K.1.vertexMap (K.1.partner P.face) c) fun e => hc <| by
      rw [← h1, e, K.1.vertexMap_self]
    rw [h1] at h2
    rw [K.1.partner_partner]
    exact h2.symm
  · have := P.gluing.vertex_vertexMap (.inl f.1, f.2) hc
    rwa [(P.glue_keep h h').1, (P.glue_keep h h').2] at this

/-- The new vertex is different from the old ones. -/
private theorem vertex_new_ne (i : Fin 2) (t : τ) (a : Fin 4) :
    P.gluing.vertex (.inr i) 3 ≠ P.gluing.vertex (.inl t) a := fun h =>
  Option.some_ne_none _ (P.gluing.names_eq_of_vertex_eq P.oldVertex_vertexMap h).symm

private theorem vertex_new (i : Fin 2) :
    P.gluing.vertex (.inr i) 3 = P.gluing.vertex (.inr 0) 3 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · have := P.gluing.vertex_vertexMap (.inr 1, 0) (show (3 : Fin 4) ≠ 0 by decide)
    rw [(P.glue_inner (by decide)).1, (P.glue_inner (by decide)).2] at this
    exact this.symm

open Classical in
private theorem isHTriangulation_result (hK : IsHTriangulation K) : IsHTriangulation P.result := by
  have hnew (a : Fin 4) (ha : (3 : Fin 4) ≠ a) (v : P.gluing.space) :
      (∃ s k l h, P.gluing.edge s k l h = P.gluing.edge (.inr 0) 3 a ha ∧ P.gluing.vertex s k = v) ↔
        P.gluing.vertex (.inr 0) 3 = v ∨ P.gluing.vertex (.inl P.tet) (P.names a) = v := by
    rw [exists_edge_iff, P.vertex_inr 0 ha.symm]
  have hold (t : τ) (a : Fin 4) : {e : P.gluing.Edge | e ∈ P.result.2 ∧ ∃ s k l h,
      P.gluing.edge s k l h = e ∧ P.gluing.vertex s k = P.gluing.vertex (.inl t) a}.ncard = 2 := by
    have hv (s : τ) (k : Fin 4) := P.vertex_inl_eq_iff s t k a
    refine Eq.trans (Set.ncard_congr (fun e _ => if e = P.oldEdge then
      if K.1.vertex P.tet (P.names 1) = K.1.vertex t a then P.gluing.edge (.inr 0) 3 1
      else P.gluing.edge (.inr 0) 3 2 else P.ofOld e) ?_ ?_ ?_).symm (hK.2 t a)
    · rintro _ ⟨he, s, k, l, h, rfl, hw⟩
      by_cases ho : K.1.edge s k l h = P.oldEdge
      · have h1 := (exists_edge_iff K.1 _ _).1 ⟨s, k, l, h, ho, hw⟩
        rw [if_pos ho]
        split_ifs with h2
        · exact ⟨.inr (.inl rfl), (hnew 1 _ _).2 (.inr ((hv _ _).2 h2))⟩
        · exact ⟨.inr (.inr rfl), (hnew 2 _ _).2 (.inr ((hv _ _).2 (h1.resolve_left h2)))⟩
      · rw [if_neg ho]
        exact ⟨.inl ⟨s, k, l, h, he, ho, rfl⟩, .inl s, k, l, h, rfl, (hv _ _).2 hw⟩
    · intro e e' _ _ h
      have hne (k : Fin 4) (hk : (3 : Fin 4) ≠ k) (e : K.1.Edge) :
          P.gluing.edge (.inr 0) 3 k hk ≠ P.ofOld e := fun h => by
        have := congrArg P.toOld h
        rw [toOld_new, toOld_ofOld] at this
        cases this
      by_cases h1 : e = P.oldEdge <;> by_cases h2 : e' = P.oldEdge
      · rw [h1, h2]
      · simp only [if_pos h1, if_neg h2] at h
        split_ifs at h
        exacts [absurd h (hne _ _ _), absurd h (hne _ _ _)]
      · simp only [if_neg h1, if_pos h2] at h
        split_ifs at h
        exacts [absurd h.symm (hne _ _ _), absurd h.symm (hne _ _ _)]
      · simp only [if_neg h1, if_neg h2] at h
        have := congrArg P.toOld h
        rw [toOld_ofOld, toOld_ofOld] at this
        exact Sum.inl_injective this
    · have hend := exists_edge_iff K.1 (P.names.injective.ne (by decide : (1 : Fin 4) ≠ 2))
        (t := P.tet) (K.1.vertex t a)
      rintro _ ⟨⟨s, k, l, h, h1, h2, rfl⟩ | rfl | rfl, hy⟩
      · rw [exists_edge_iff, hv, hv] at hy
        exact ⟨_, ⟨h1, (exists_edge_iff K.1 h _).2 hy⟩, if_neg h2⟩
      · have h1 := (hv _ _).1 (((hnew 1 _ _).1 hy).resolve_left (P.vertex_new_ne _ _ _))
        exact ⟨_, ⟨P.mem_link, hend.2 (.inl h1)⟩, (if_pos rfl).trans (if_pos h1)⟩
      · have h1 := (hv _ _).1 (((hnew 2 _ _).1 hy).resolve_left (P.vertex_new_ne _ _ _))
        exact ⟨_, ⟨P.mem_link, hend.2 (.inr h1)⟩, (if_pos rfl).trans (if_neg fun h2 =>
          absurd (P.names.injective (hK.1 _ (h2.trans h1.symm))) (by decide))⟩
  refine ⟨?_, ?_⟩
  · rintro (t | i) a b h
    · exact hK.1 t ((P.vertex_inl_eq_iff _ _ _ _).1 h)
    · change P.gluing.vertex _ _ = P.gluing.vertex _ _ at h
      by_cases ha : a = 3 <;> by_cases hb : b = 3
      · rw [ha, hb]
      · rw [ha, P.vertex_inr i hb] at h
        exact absurd h (P.vertex_new_ne _ _ _)
      · rw [hb, P.vertex_inr i ha] at h
        exact absurd h.symm (P.vertex_new_ne _ _ _)
      · rw [P.vertex_inr i ha, P.vertex_inr i hb, P.vertex_inl_eq_iff] at h
        exact P.names.injective (hK.1 _ h)
  · rintro (t | i) a
    · exact hold t a
    · by_cases ha : a = 3
      · subst ha
        refine Eq.trans (congrArg Set.ncard (Set.ext fun e => ?_))
          (Set.ncard_pair (a := P.gluing.edge (.inr 0) 3 1) (b := P.gluing.edge (.inr 0) 3 2)
            fun h => ?_)
        · change (e ∈ P.result.2 ∧ ∃ s k l h, P.gluing.edge s k l h = e ∧
            P.gluing.vertex s k = P.gluing.vertex (.inr i) 3) ↔ _
          rw [P.vertex_new i]
          constructor
          · rintro ⟨⟨s, k, l, h, -, -, rfl⟩ | he, hy⟩
            · rw [exists_edge_iff] at hy
              exact (hy.elim (fun h => P.vertex_new_ne _ _ _ h.symm)
                fun h => P.vertex_new_ne _ _ _ h.symm).elim
            · exact he
          · rintro (rfl | rfl)
            · exact ⟨.inr (.inl rfl), (hnew 1 _ _).2 (.inl rfl)⟩
            · exact ⟨.inr (.inr rfl), (hnew 2 _ _).2 (.inl rfl)⟩
        · have := congrArg P.toOld h
          rw [toOld_new, toOld_new] at this
          exact absurd (Sum.inr_injective this) (by decide)
      · have := hold P.tet (P.names a)
        rwa [← P.vertex_inr i ha] at this

end BubblePlace

open Classical in
/-- A bubble move leads from an H-triangulation to an H-triangulation. -/
theorem exists_data_eq_result (K : LinkedGluing τ) (P : BubblePlace K.data) :
    ∃ L : LinkedGluing (τ ⊕ Fin 2), L.data = P.result :=
  have h := P.isHTriangulation_result ⟨K.vertex_injective, K.ncard_link⟩
  ⟨⟨P.result.1, P.result.2, h.1, h.2⟩, rfl⟩

/-- The ends of the edges of an H-triangulation are different. -/
theorem vertex_ne (K : LinkedGluing τ) (t : τ) {k l : Fin 4} (h : k ≠ l) :
    K.vertex t k ≠ K.vertex t l :=
  (K.vertex_injective t).ne h

/-- The link of an H-triangulation is not empty. -/
theorem link_nonempty (K : LinkedGluing τ) (t : τ) : K.link.Nonempty := by
  obtain ⟨e, he, -⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [K.ncard_link t 0]; decide : Set.ncard _ ≠ 0)
  exact ⟨e, he⟩

/-- Without a link there is no place for a bubble move. -/
theorem isEmpty_bubblePlace (K : Data τ) (h : K.2 = ∅) : IsEmpty (BubblePlace K) :=
  ⟨fun P => by simpa [h] using P.mem_link⟩

/-- Every edge of the link in a tetrahedron lies on a face where a bubble move can be made. -/
theorem exists_bubblePlace (K : Data τ) (t : τ) (k l a : Fin 4) (h : k ≠ l) (hk : a ≠ k)
    (hl : a ≠ l) (hL : K.1.edge t k l h ∈ K.2) : ∃ P : BubblePlace K, P.face = (t, a) := by
  obtain ⟨π, rfl, rfl, rfl⟩ : ∃ π : Perm (Fin 4), π 1 = k ∧ π 2 = l ∧ π 3 = a := by
    clear hL
    revert k l a
    decide
  exact ⟨⟨t, π, hL⟩, rfl⟩

/-- A bubble move adds two tetrahedra, so it does not lead from a finite gluing to itself. -/
theorem Data.IsBubbleMove.card_eq {σ : Type u} [Finite τ] {K : Data τ} {L : Data σ}
    (h : K.IsBubbleMove L) : Nat.card σ = Nat.card τ + 2 := by
  obtain ⟨P, e, -⟩ := h
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_fin]

/-- After a bubble move the link is not empty. -/
theorem Data.IsBubbleMove.link_nonempty {σ : Type u} {K : Data τ} {L : Data σ}
    (h : K.IsBubbleMove L) : L.2.Nonempty := by
  classical
  obtain ⟨P, e, π, -, h⟩ := h
  exact ⟨_, (h (.inr 0) 3 1 (by decide)).2 (.inr (.inl rfl))⟩

/-! ### The doubled tetrahedron, a 3-sphere, with a link through its four vertices -/

section Doubled

open TruncatedDouble

/-- Two tetrahedra with equal boundaries and the link with the edges `01`, `12`, `23`, `30`. -/
private def doubled : Data (Fin 2) :=
  ⟨faceSwap, {faceSwap.edge 0 0 1, faceSwap.edge 0 1 2, faceSwap.edge 0 2 3,
    faceSwap.edge 0 3 0}⟩

private theorem edge_doubled (t : Fin 2) (k l : Fin 4) (h : k ≠ l) :
    faceSwap.edge t k l h = faceSwap.edge 0 k l h := by
  have ht : t = 0 ∨ t = 1 := by omega
  obtain rfl | rfl := ht
  · rfl
  · obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ∉ (tetrahedronEdge k l h : Sym2 (Fin 4)) := by
      revert k l
      decide
    exact (edge_glue faceSwap (1, a) _ ha).trans
      (congrArg (fun s => Quot.mk _ ((0 : Fin 2), s)) (mapEdge_one _))

/-- The edges of the doubled tetrahedron are told apart by their ends. -/
private theorem edge_doubled_eq_iff (t t' : Fin 2) (k l k' l' : Fin 4) (h : k ≠ l) (h' : k' ≠ l') :
    faceSwap.edge t k l h = faceSwap.edge t' k' l' h' ↔
      tetrahedronEdge k l h = tetrahedronEdge k' l' h' := by
  constructor
  · exact congrArg (Quot.lift (fun x : Fin 2 × TetrahedronEdge => x.2)
      (lift_sound faceSwap _ fun _ s _ => (mapEdge_one s).symm))
  · intro e
    rw [edge_doubled t, edge_doubled t', TetrahedralGluing.edge, e]
    rfl

/-- The move on the doubled tetrahedron at the face `012`, whose edge `12` is in the link: the old
edges left in the link are `01`, `23` and `30`. -/
theorem doubled_move :
    ∃ P : BubblePlace doubled, P.face = (0, 3) ∧
      ∀ k l (h : k ≠ l), P.gluing.edge (.inl 1) k l h ∈ P.result.2 ↔
        tetrahedronEdge k l h ∈ ({tetrahedronEdge 0 1, tetrahedronEdge 2 3, tetrahedronEdge 3 0} :
          Set TetrahedronEdge) := by
  refine ⟨⟨0, 1, .inr (.inl rfl)⟩, rfl, fun k l h => (BubblePlace.edge_inl_mem_link_iff _ _ _ _
    _).trans ((and_congr (or_congr (edge_doubled_eq_iff _ _ _ _ _ _ _ _)
      (or_congr (edge_doubled_eq_iff _ _ _ _ _ _ _ _)
        (or_congr (edge_doubled_eq_iff _ _ _ _ _ _ _ _) (edge_doubled_eq_iff _ _ _ _ _ _ _ _))))
    (not_congr (edge_doubled_eq_iff _ _ _ _ _ _ _ _))).trans ?_)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Perm.one_apply]
  revert k l
  decide

private theorem isHTriangulation_doubled : IsHTriangulation doubled := by
  have hv (t t' : Fin 2) (a a' : Fin 4) :
      faceSwap.vertex t a = faceSwap.vertex t' a' ↔ a = a' :=
    faceSwap.vertex_eq_iff_names (n := fun _ a => a) (fun _ _ _ => rfl) (by decide) t a t' a'
  refine ⟨fun t a b h => (hv _ _ _ _).1 h, fun t a => ?_⟩
  refine Eq.trans (congrArg Set.ncard (Set.ext fun e => ?_))
    (Set.ncard_pair (a := faceSwap.edge 0 a (a + 1) (by revert a; decide))
      (b := faceSwap.edge 0 (a - 1) a (by revert a; decide)) ?_)
  · constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hy⟩ <;>
        rcases (exists_edge_iff faceSwap _ _).1 hy with h | h <;>
          obtain rfl := (hv _ _ _ _).1 h <;> first | exact .inl rfl | exact .inr rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, 0, a, a + 1, _, rfl, (hv _ _ _ _).2 rfl⟩
        obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
      · refine ⟨?_, (exists_edge_iff faceSwap _ _).2 (.inr ((hv _ _ _ _).2 rfl))⟩
        obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        exacts [.inr (.inr (.inr rfl)), .inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]
  · rw [Ne, edge_doubled_eq_iff]
    revert a
    decide

/-- The doubled tetrahedron with the closed path `0123` is an H-triangulation, of the 3-sphere. -/
theorem exists_data_eq_doubled : ∃ K : LinkedGluing (Fin 2), K.data = ⟨faceSwap,
    {faceSwap.edge 0 0 1, faceSwap.edge 0 1 2, faceSwap.edge 0 2 3,
      faceSwap.edge 0 3 0}⟩ :=
  ⟨⟨doubled.1, doubled.2, isHTriangulation_doubled.1, isHTriangulation_doubled.2⟩, rfl⟩

end Doubled

/-! ### The bubble move on triangulations of a space -/

section HTriangulation

open SpineCalculus

variable {M : Type*} [TopologicalSpace M]

private def toSet (s : TetrahedronEdge) : TetEdge :=
  ⟨(s : Sym2 (Fin 4)).toFinset, Sym2.card_toFinset_of_not_isDiag _ s.2⟩

private theorem toSet_bijective : Function.Bijective toSet := by
  decide

private theorem toSet_tetrahedronEdge {k l : Fin 4} (h : k ≠ l) :
    toSet (tetrahedronEdge k l h) = ⟨{k, l}, Finset.card_pair h⟩ :=
  Subtype.ext Sym2.toFinset_mk_eq

private theorem toSet_mapEdge (π : Perm (Fin 4)) (s : TetrahedronEdge) :
    (toSet (mapEdge π s)).1 = (toSet s).1.image π := by
  ext a
  simp [toSet, mapEdge, Sym2.mem_map]

private theorem mk_toSet_eq (T : GluedTetrahedra M) :
    ∀ x y : T.Tet × TetrahedronEdge, (pairedGluing T).EdgeGlued x y →
      (Quot.mk T.EdgeStep (x.1, toSet x.2) : T.Edge) = Quot.mk _ (y.1, toSet y.2) := by
  refine lift_sound (pairedGluing T) (fun x => (Quot.mk T.EdgeStep (x.1, toSet x.2) : T.Edge))
    fun f s hs => ?_
  change _ = Quot.mk _ ((otherSide T f).1, toSet (mapEdge (sideGluing T f) s))
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T f
  · refine Quot.sound ⟨f, rfl, by simpa [toSet] using hs, by rw [otherSide_first], ?_⟩
    rw [sideGluing_first]
    exact toSet_mapEdge _ _
  · refine (Quot.sound ⟨f, by rw [otherSide_second], ?_, rfl, ?_⟩).symm
    · rw [sideGluing_second]
      simpa [toSet, mem_mapEdge, T.perm_apex] using hs
    · rw [sideGluing_second, toSet_mapEdge, Finset.image_image]
      simp

private theorem edge_eq_iff (T : GluedTetrahedra M) (t t' : T.Tet) (k l k' l' : Fin 4)
    (h : k ≠ l) (h' : k' ≠ l') :
    (pairedGluing T).edge t k l h = (pairedGluing T).edge t' k' l' h' ↔
      T.edge t ⟨{k, l}, Finset.card_pair h⟩ = T.edge t' ⟨{k', l'}, Finset.card_pair h'⟩ := by
  rw [← toSet_tetrahedronEdge h, ← toSet_tetrahedronEdge h']
  constructor
  · exact congrArg (Quot.lift (fun x : T.Tet × TetrahedronEdge =>
      (Quot.mk T.EdgeStep (x.1, toSet x.2) : T.Edge)) (mk_toSet_eq T))
  · let b := Equiv.ofBijective toSet toSet_bijective
    have key : ∀ x y : T.Tet × TetEdge, T.EdgeStep x y →
        (Quot.mk _ (x.1, b.symm x.2) : (pairedGluing T).Edge) = Quot.mk _ (y.1, b.symm y.2) := by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
      obtain ⟨s, rfl⟩ := toSet_bijective.2 s
      obtain ⟨s', rfl⟩ := toSet_bijective.2 s'
      have e : ∀ s, b.symm (toSet s) = s := b.symm_apply_apply
      simp only [e]
      dsimp only at h1 h2 h3 h4
      subst h1 h3
      have := edge_glue (pairedGluing T) (T.side (f, false)) s (by simpa [toSet] using h2)
      rw [pairedGluing_partner_side, pairedGluing_vertexMap_side, sideGluing_first] at this
      rw [this]
      congr 2
      exact toSet_bijective.1 (Subtype.ext ((toSet_mapEdge _ _).trans h4.symm))
    intro e
    have := congrArg (Quot.lift (fun x : T.Tet × TetEdge =>
      (Quot.mk _ (x.1, b.symm x.2) : (pairedGluing T).Edge)) key) e
    have e' : ∀ s, b.symm (toSet s) = s := b.symm_apply_apply
    change (Quot.mk _ (t, b.symm (toSet _)) : (pairedGluing T).Edge) =
      Quot.mk _ (t', b.symm (toSet _)) at this
    rwa [e', e'] at this

/-- Only the corners of the tetrahedra are at a vertex. -/
private theorem exists_eq_one (g : TetrahedralGluing τ) {t t' : τ} {a : Fin 4}
    {x : stdSimplex ℝ (Fin 4)} (h : (Quot.mk g.Glued ⟨t', x⟩ : g.space) = g.vertex t a) :
    ∃ b, (x : Fin 4 → ℝ) b = 1 := by
  have := congrArg (Quot.lift (fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
    ∃ b, (p.2 : Fin 4 → ℝ) b = 1) fun p q ⟨a, _, _, hc⟩ => propext
      ⟨fun ⟨b, hb⟩ => ⟨g.vertexMap (p.1, a) b, (hc b).trans hb⟩,
        fun ⟨b, hb⟩ => ⟨(g.vertexMap (p.1, a)).symm b, by rw [← hc, apply_symm_apply, hb]⟩⟩) h
  exact this.mpr ⟨a, Pi.single_eq_same _ _⟩

/-- The glued tetrahedra of an H-triangulation of a space, with the edges of its link. -/
theorem exists_eq_pairedGluing {L : Set M} (H : HTriangulation M L) :
    ∃ K : LinkedGluing H.tri.Tet, K.toTetrahedralGluing = pairedGluing H.tri ∧ ∀ t k l h,
      K.edge t k l h ∈ K.link ↔ H.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ ∈ H.linkEdges := by
  let g := pairedGluing H.tri
  let F : g.Edge → H.tri.Edge := Quot.lift _ (mk_toSet_eq H.tri)
  have hF (t k l) (h : k ≠ l) : F (g.edge t k l h) = H.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ :=
    congrArg (H.tri.edge t) (toSet_tetrahedronEdge h)
  have hrep (e : g.Edge) : ∃ t k l h, g.edge t k l h = e := by
    obtain ⟨⟨t, ⟨s, hs⟩⟩, rfl⟩ := Quot.exists_rep e
    induction s using Sym2.ind with
    | _ a b => exact ⟨t, a, b, fun h => hs (Sym2.mk_isDiag_iff.2 h), rfl⟩
  have hinj : Function.Injective F := fun e e' he => by
    obtain ⟨t, k, l, h, rfl⟩ := hrep e
    obtain ⟨t', k', l', h', rfl⟩ := hrep e'
    exact (edge_eq_iff H.tri _ _ _ _ _ _ h h').2
      ((hF _ _ _ _).symm.trans (he.trans (hF _ _ _ _)))
  have hv (t t' : H.tri.Tet) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
      (Quot.mk g.Glued ⟨t', x⟩ : g.space) = g.vertex t a ↔
        H.tri.tetrahedronMap t' (simplexPoint H.quasiRegular t' x) =
          cornerPoint H.quasiRegular t a :=
    (pairedMap_bijective H.quasiRegular.1).1.eq_iff.symm
  refine ⟨⟨g, F ⁻¹' H.linkEdges, fun t a b h =>
    cornerPoint_injective H.quasiRegular t ((hv _ _ _ _).1 h), fun t a => ?_⟩, rfl,
    fun t k l h => by rw [← hF]; rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, ← H.two_edges t a (simplexPoint H.quasiRegular t
    ⟨_, single_mem_stdSimplex ℝ a⟩) rfl]
  congr 1
  ext e
  constructor
  · rintro ⟨_, ⟨he, s, k, l, h, rfl, hk⟩, rfl⟩
    refine ⟨he, s, ⟨{k, l}, Finset.card_pair h⟩, simplexPoint H.quasiRegular s
      ⟨_, single_mem_stdSimplex ℝ k⟩, (hF _ _ _ _).symm, fun b hb => ?_, (hv _ _ _ _).1 hk⟩
    exact Pi.single_eq_of_ne (fun h => hb (by rw [h]; exact Finset.mem_insert_self _ _)) _
  · rintro ⟨he, s, σ, x, rfl, hx, hp⟩
    have hm := (hv t s a ⟨x.1, x.2.1⟩).2 hp
    obtain ⟨b, hb : (x : Fin 4 → ℝ) b = 1⟩ := exists_eq_one g hm
    have hσ : b ∈ σ.1 := by_contra fun h => zero_ne_one ((hx b h).symm.trans hb)
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1
      ((Finset.card_erase_of_mem hσ).trans (congrArg (· - 1) σ.2))
    have hbl : b ≠ l := fun h => Finset.notMem_erase b σ.1
      (by rw [hl, h]; exact Finset.mem_singleton_self _)
    have h0 : ∑ i ∈ Finset.univ.erase b, (x : Fin 4 → ℝ) i = 0 := by
      have := Finset.add_sum_erase Finset.univ (x : Fin 4 → ℝ) (Finset.mem_univ b)
      rw [x.2.1.2] at this
      linarith
    have hxb : (x : Fin 4 → ℝ) = Pi.single b 1 := funext fun i => by
      obtain rfl | hi := eq_or_ne i b
      · rw [hb, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => x.2.1.1 j).1 h0 i
          (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    have he' : F (g.edge s b l hbl) = H.tri.edge s σ := (hF _ _ _ _).trans
      (congrArg (H.tri.edge s) (Subtype.ext ((congrArg (insert b) hl.symm).trans
        (Finset.insert_erase hσ))))
    refine ⟨_, ⟨?_, s, b, l, hbl, rfl, ?_⟩, he'⟩
    · rw [Set.mem_preimage, he']
      exact he
    · rw [← hm]
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext hxb.symm)))

/-- The two conditions on an isomorphism at a face. -/
private def Carries {τ σ : Type*} (G : TetrahedralGluing τ) (L : TetrahedralGluing σ) (e : τ → σ)
    (π : τ → Perm (Fin 4)) (f : τ × Fin 4) : Prop :=
  L.partner (e f.1, π f.1 f.2) = (e (G.partner f).1, π (G.partner f).1 (G.partner f).2) ∧
    L.vertexMap (e f.1, π f.1 f.2) = π (G.partner f).1 * G.vertexMap f * (π f.1)⁻¹

private theorem Carries.partner {τ σ : Type*} {G : TetrahedralGluing τ} {L : TetrahedralGluing σ}
    {e : τ → σ} {π : τ → Perm (Fin 4)} {f : τ × Fin 4} (h : Carries G L e π f) :
    Carries G L e π (G.partner f) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← h1, L.partner_partner, G.partner_partner]
  · rw [← h1, L.vertexMap_partner, h2, G.partner_partner, G.vertexMap_partner]
    simp [mul_assoc]

variable {L L' : Set M} {H : HTriangulation M L} {H' : HTriangulation M L'}

private theorem isBubbleMove_data (m : BubbleHMove H H') (K : Data H.tri.Tet)
    (K' : Data H'.tri.Tet) (hK : K.1 = pairedGluing H.tri)
    (hK' : K'.1 = pairedGluing H'.tri)
    (hL : ∀ t k l h, K.1.edge t k l h ∈ K.2 ↔
      H.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ ∈ H.linkEdges)
    (hL' : ∀ t k l h, K'.1.edge t k l h ∈ K'.2 ↔
      H'.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ ∈ H'.linkEdges) :
    K.IsBubbleMove K' := by
  classical
  obtain ⟨K, link⟩ := K
  obtain ⟨K', link'⟩ := K'
  subst hK hK'
  let P : BubblePlace ⟨pairedGluing H.tri, link⟩ :=
    ⟨m.outerSide.1, m.outerMap, (hL _ _ _ _).2 m.old_mem⟩
  have hface : P.face = m.outerSide := Prod.ext rfl m.outerMap_apex
  let e₀ : H.tri.Tet ⊕ Fin 2 → H'.tri.Tet := Sum.elim (fun t => (m.keep t).1) m.pillow
  have he₀ : Function.Bijective e₀ := by
    constructor
    · rintro (t | i) (t' | i') h
      · exact congrArg _ (m.keep.injective (Subtype.ext h))
      · exact absurd ⟨i', h.symm⟩ (m.keep t).2
      · exact absurd ⟨i, h⟩ (m.keep t').2
      · exact congrArg _ (m.pillow_injective h)
    · intro t
      by_cases ht : t ∈ Set.range m.pillow
      · obtain ⟨i, rfl⟩ := ht
        exact ⟨.inr i, rfl⟩
      · exact ⟨.inl (m.keep.symm ⟨t, ht⟩), by simp [e₀]⟩
  let π : H.tri.Tet ⊕ Fin 2 → Perm (Fin 4) := Sum.elim (fun _ => 1) m.label
  have hinl : ∀ f : H.tri.Tet × Fin 4,
      Carries P.gluing (pairedGluing H'.tri) e₀ π (.inl f.1, f.2) := by
    intro f
    have perm : ∀ t a, (pairedGluing H'.tri).vertexMap (t, a) = H'.tri.gluingPerm t a :=
      fun t a => (gluingPerm_eq_sideGluing _ _ _).symm
    have perm₀ : ∀ f, (pairedGluing H.tri).vertexMap f = H.tri.gluingPerm f.1 f.2 :=
      fun f => (gluingPerm_eq_sideGluing _ _ _).symm
    by_cases h : f = P.face
    · subst h
      rw [Carries, P.glue_face.1, P.glue_face.2, hface]
      refine ⟨m.glue_first.1, (perm _ _).trans (m.glue_first.2.trans ?_)⟩
      simp [π, P]
    · by_cases h' : f = (pairedGluing H.tri).partner P.face
      · subst h'
        rw [Carries, P.glue_other.1, P.glue_other.2, hface]
        refine ⟨m.glue_second.1, (perm _ _).trans (m.glue_second.2.trans ?_)⟩
        simp [π, P, (pairedGluing H.tri).vertexMap_partner, perm₀, mul_assoc]
      · rw [Carries, (P.glue_keep h h').1, (P.glue_keep h h').2]
        have := m.glue_keep f.1 f.2 (by rwa [← hface]) (by rwa [← hface])
        refine ⟨this.1, (perm _ _).trans (this.2.trans ?_)⟩
        simp [π, perm₀]
  have hinr : ∀ a, a ≠ 3 → Carries P.gluing (pairedGluing H'.tri) e₀ π (.inr 0, a) := by
    intro a ha
    rw [Carries, (P.glue_inner ha).1, (P.glue_inner ha).2]
    refine ⟨(m.glue_inner a ha).1,
      (gluingPerm_eq_sideGluing _ _ _).symm.trans ((m.glue_inner a ha).2.trans ?_)⟩
    simp [π]
  have hc : ∀ f, Carries P.gluing (pairedGluing H'.tri) e₀ π f := by
    rintro ⟨t | i, a⟩
    · exact hinl (t, a)
    · have hi : i = 0 ∨ i = 1 := by omega
      by_cases ha : a = 3
      · subst ha
        obtain rfl | rfl := hi
        · have := (hinl P.face).partner
          rwa [P.glue_face.1] at this
        · have := (hinl ((pairedGluing H.tri).partner P.face)).partner
          rwa [P.glue_other.1] at this
      · obtain rfl | rfl := hi
        · exact hinr a ha
        · have := (hinr a ha).partner
          rwa [(P.glue_inner ha).1] at this
  let C (t : H.tri.Tet ⊕ Fin 2) (s : TetrahedronEdge) : Prop :=
    (Quot.mk _ (e₀ t, mapEdge (π t) s) : (pairedGluing H'.tri).Edge) ∈ link' ↔
      (Quot.mk _ (t, s) : P.gluing.Edge) ∈ P.result.2
  have across : ∀ f (s : TetrahedronEdge), f.2 ∉ (s : Sym2 (Fin 4)) → C f.1 s →
      C (P.gluing.partner f).1 (mapEdge (P.gluing.vertexMap f) s) := by
    intro f s hf hC
    have h1 := edge_glue P.gluing f s hf
    have h2 := edge_glue (pairedGluing H'.tri) (e₀ f.1, π f.1 f.2) (mapEdge (π f.1) s)
      (by rw [mem_mapEdge]; simpa using hf)
    rw [(hc f).1, (hc f).2, mapEdge_mapEdge, inv_mul_cancel_right, ← mapEdge_mapEdge] at h2
    change _ ∈ _ ↔ _ ∈ _
    rw [← h1, ← h2]
    exact hC
  have hCinl : ∀ t s, C (.inl t) s := by
    rintro t ⟨⟨k, l⟩, hkl⟩
    have h : k ≠ l := fun e => hkl (e ▸ rfl)
    have h1 := (hL' (m.keep t).1 k l h).trans (m.link_iff t _)
    have h2 := P.edge_inl_mem_link_iff t k l h
    rw [Ne, edge_eq_iff, hL t k l h] at h2
    exact h1.trans h2.symm
  have hC : ∀ t s, C t s := by
    have h0 : ∀ s, C (.inr 0) s := by
      intro s
      by_cases h3 : (3 : Fin 4) ∈ (s : Sym2 (Fin 4))
      · obtain ⟨k, hk⟩ := h3
        have h : (3 : Fin 4) ≠ k := fun e => s.2 (by rw [hk, e]; rfl)
        obtain rfl : s = tetrahedronEdge 3 k h := Subtype.ext hk
        have h1 := (hL' (m.pillow 0) (m.label 0 3) (m.label 0 k) ((m.label 0).injective.ne h)).trans
          (m.rerouted k h.symm)
        have h2 := P.edge_inr_mem_link_iff 0 k h
        refine h1.trans (Iff.trans ?_ h2.symm)
        omega
      · have := across (.inl P.face.1, P.face.2) (mapEdge P.names s)
          (by rw [mem_mapEdge]; simpa [BubblePlace.face] using h3) (hCinl _ _)
        rwa [P.glue_face.1, P.glue_face.2, mapEdge_mapEdge, inv_mul_cancel, mapEdge_one] at this
    rintro (t | i) s
    · exact hCinl t s
    · have hi : i = 0 ∨ i = 1 := by omega
      obtain rfl | rfl := hi
      · exact h0 s
      · obtain ⟨a, ha, has⟩ : ∃ a : Fin 4, a ≠ 3 ∧ a ∉ (s : Sym2 (Fin 4)) := by
          revert s
          decide
        have := across (.inr 0, a) s has (h0 s)
        rwa [(P.glue_inner ha).1, (P.glue_inner ha).2, mapEdge_one] at this
  exact ⟨P, Equiv.ofBijective e₀ he₀, π, hc, fun t k l h => hC t (tetrahedronEdge k l h)⟩

/-- A bubble move of H-triangulations of a space is a bubble move of their gluings with the edges
of the links. -/
theorem isBubbleMove_of_bubbleHMove (m : BubbleHMove H H') (K : LinkedGluing H.tri.Tet)
    (K' : LinkedGluing H'.tri.Tet) (hK : K.toTetrahedralGluing = pairedGluing H.tri)
    (hK' : K'.toTetrahedralGluing = pairedGluing H'.tri)
    (hL : ∀ t k l h, K.edge t k l h ∈ K.link ↔
      H.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ ∈ H.linkEdges)
    (hL' : ∀ t k l h, K'.edge t k l h ∈ K'.link ↔
      H'.tri.edge t ⟨{k, l}, Finset.card_pair h⟩ ∈ H'.linkEdges) :
    K.IsBubbleMove K' :=
  isBubbleMove_data m K.data K'.data hK hK' hL hL'

end HTriangulation

end Published3.LinkedGluing
