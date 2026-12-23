import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# Two colours in a collared set

A colour is a subset that is a product along the collar. Its pieces off the collared set, joined
across the set, map to the tree of the set. If the colour never runs back through a piece of the
set this map is injective on what a path in the colour can reach. So two paths with one class,
one in each colour, either stay in one piece of the complement or leave their first piece through
the same piece of the set on the same side.

## Main definitions

* `Canon.TwoSidedCut.IsColour`: a product along the collar without folds.

## Main results

* `Canon.TwoSidedCut.exists_common_step`
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- A set that is a product along the collar and in which two points of the set that are joined
in the set and, pushed to one side, in the colour off the set are joined in both. -/
structure IsColour (X : Set M) : Prop where
  collar_mem_iff : ∀ (s : C.surface) (r : ℝ), C.collar (s, r) ∈ X ↔ (s : M) ∈ X
  joinedIn : ∀ s s' : C.surface, ∀ a : ℝ, a = 1 ∨ a = -1 → (s : M) ∈ X → (s' : M) ∈ X →
    JoinedIn C.surface (s : M) s' →
    JoinedIn (X \ C.surface) (C.collar (s, a)) (C.collar (s', a)) →
    JoinedIn (X ∩ C.surface) (s : M) s'

variable {C} {X : Set M}

theorem IsColour.collar_mem_sdiff (hX : C.IsColour X) {s : C.surface} (hs : (s : M) ∈ X) {r : ℝ}
    (hr : r ≠ 0) : C.collar (s, r) ∈ X \ C.surface :=
  ⟨(hX.collar_mem_iff s r).2 hs, fun h => hr (C.collar_mem_surface_iff.1 h)⟩

/-- Two classes to the pieces of a colour across the set from each other. -/
private def IsStep (C : TwoSidedCut M) (X : Set M) (u w : Piece x₀ (X \ C.surface)) : Prop :=
  ∃ (s : C.surface) (q : Quotient x₀ (s : M)) (h₁ : C.collar (s, 1) ∈ X \ C.surface)
    (h₂ : C.collar (s, -1) ∈ X \ C.surface),
    u = Piece.of h₁ (q.trans (C.out s 1)) ∧ w = Piece.of h₂ (q.trans (C.out s (-1)))

variable (C) in
/-- The pieces of a colour, joined across the set. -/
private def colourGraph (X : Set M) (x₀ : M) : SimpleGraph (Piece x₀ (X \ C.surface)) :=
  SimpleGraph.fromRel (IsStep C X)

variable (C X) in
/-- The vertex of a piece of a colour. -/
private def forget : Piece x₀ (X \ C.surface) → Piece x₀ C.surfaceᶜ :=
  Piece.lift ((Piece.labelling x₀ C.surfaceᶜ).restrict fun _ h => h.2)

/-- The side of a piece of the set moves along paths in the set within a colour. -/
private theorem of_trans_out (hX : C.IsColour X) {s s' : C.surface} (hs : (s : M) ∈ X)
    (hs' : (s' : M) ∈ X) (ζ : Path (s : M) s') (hζ : ∀ t, ζ t ∈ X ∩ C.surface) {b : ℝ}
    (hb : b ≠ 0) (q : Quotient x₀ (s : M)) :
    Piece.of (hX.collar_mem_sdiff hs' hb) ((q.trans (qmk ζ)).trans (C.out s' b)) =
      Piece.of (hX.collar_mem_sdiff hs hb) (q.trans (C.out s b)) := by
  let η : Path s s' :=
    ⟨⟨fun t => ⟨ζ t, (hζ t).2⟩, ζ.continuous.subtype_mk _⟩, Subtype.ext ζ.source,
      Subtype.ext ζ.target⟩
  let Γ : Path (s, b) (s', b) := η.prod (Path.refl b)
  have h : (C.out s b).trans (qmk (Γ.map C.isOpenEmbedding.continuous)) =
      (qmk ζ).trans (C.out s' b) := C.out_trans_collar Γ
  rw [Path.Homotopic.Quotient.trans_assoc, ← h, ← Path.Homotopic.Quotient.trans_assoc]
  exact Piece.of_trans _ _ _ _ fun t => hX.collar_mem_sdiff (s := η t) (hζ t).1 hb

/-- The side depends on the height alone. -/
private theorem side_congr {a b : ℝ} (ha : a ≠ 0) (h : a = b) (hb : b ≠ 0)
    (e : Piece x₀ C.surface) : C.side ha e = C.side hb e := by
  subst h
  rfl

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc in
private theorem adj_forget {u w : Piece x₀ (X \ C.surface)} (h : (C.colourGraph X x₀).Adj u w) :
    (C.graph x₀).Adj (C.forget X u) (C.forget X w) := by
  obtain ⟨-, ⟨s, q, -, -, rfl, rfl⟩ | ⟨s, q, -, -, rfl, rfl⟩⟩ :=
    (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact (C.adj_ends hloc (Piece.of s.2 q)).symm
  · exact C.adj_ends hloc (Piece.of s.2 q)

omit [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- A path in a colour stays in one component of its graph. -/
private theorem reachable_of_path (hX : C.IsColour X) {x y : M} (hx : x ∈ X \ C.surface)
    (hy : y ∈ X \ C.surface) (p : Quotient x₀ x) (α : Path x y) (hα : ∀ t, α t ∈ X) :
    (C.colourGraph X x₀).Reachable (Piece.of hx p) (Piece.of hy (p.trans (qmk α))) := by
  classical
  let G := C.colourGraph X x₀
  let L : ∀ z : C.surface × ℝ, C.collar z ∈ X → Quotient x₀ (C.collar z) → G.ConnectedComponent :=
    fun z hz q => G.connectedComponentMk
      (Piece.of (hX.collar_mem_sdiff ((hX.collar_mem_iff z.1 z.2).1 hz) one_ne_zero)
        (q.trans (qmk (C.fibrePath z.1 z.2 1))))
  let comp : ∀ w ∈ X, Quotient x₀ w → G.ConnectedComponent := fun w hw q =>
    if h : w ∈ range C.collar then
      L (C.coord ⟨w, h⟩) ((C.collar_coord ⟨w, h⟩).symm ▸ hw) (q.cast rfl (C.collar_coord ⟨w, h⟩))
    else G.connectedComponentMk
      (Piece.of (W := X \ C.surface) ⟨hw, fun hS => h (C.surface_subset_range hS)⟩ q)
  -- in the collar the component is read along the fibre
  have hcollar : ∀ z (hz : C.collar z ∈ X) q, comp (C.collar z) hz q = L z hz q := fun z hz q => by
    have key : ∀ z' (e : z' = z) (hh : C.collar z' = C.collar z),
        L z' (hh.symm ▸ hz) (q.cast rfl hh) = L z hz q := by
      rintro z' rfl hh
      simp
    simp only [comp, dif_pos (mem_range_self z)]
    exact key _ (C.isOpenEmbedding.injective (C.collar_coord ⟨_, mem_range_self z⟩)) _
  -- off the set it is the component of the piece
  have hoff : ∀ w (hw : w ∈ X \ C.surface) q,
      comp w hw.1 q = G.connectedComponentMk (Piece.of hw q) := by
    intro w hw q
    by_cases h : w ∈ range C.collar
    swap
    · simp only [comp, dif_neg h]
    obtain ⟨⟨s, t⟩, rfl⟩ := h
    rw [hcollar (s, t) hw.1]
    have ht : t ≠ 0 := fun h => hw.2 (C.collar_mem_surface_iff.2 h)
    have hs : (s : M) ∈ X := (hX.collar_mem_iff s t).1 hw.1
    -- to a side along the fibre, and across
    have hside : ∀ {b : ℝ} (hb : b ≠ 0), 0 < t * b →
        Piece.of (hX.collar_mem_sdiff hs hb) (q.trans (qmk (C.fibrePath s t b))) =
          Piece.of hw q := fun {b} hb htb => by
      refine Piece.of_trans _ _ _ _ fun u => hX.collar_mem_sdiff hs fun hu => ?_
      rw [Path.segment_apply, AffineMap.lineMap_apply_ring'] at hu
      obtain ⟨h0, h1⟩ := u.2
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos htb with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · nlinarith [mul_nonneg h0 h3.le, mul_nonneg (sub_nonneg.2 h1) h2.le]
      · nlinarith [mul_nonneg h0 (neg_nonneg.2 h3.le),
          mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h2.le)]
    rcases lt_or_gt_of_ne ht with hlt | hlt
    · rw [← hside (b := -1) (by norm_num) (by linarith)]
      refine SimpleGraph.ConnectedComponent.sound ?_
      by_cases e : Piece.of (hX.collar_mem_sdiff hs one_ne_zero)
          (q.trans (qmk (C.fibrePath s t 1))) =
          Piece.of (hX.collar_mem_sdiff hs (show (-1 : ℝ) ≠ 0 by norm_num))
            (q.trans (qmk (C.fibrePath s t (-1))))
      · exact e ▸ SimpleGraph.Reachable.refl _
      refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, .inl ⟨s,
        q.trans (C.out s t).symm, hX.collar_mem_sdiff hs one_ne_zero,
        hX.collar_mem_sdiff hs (by norm_num), ?_, ?_⟩⟩)
      all_goals
        congr 1
        first
          | rw [← C.out_trans s t 1] | rw [← C.out_trans s t (-1)]
        rw [Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (C.out s t).symm,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · exact congrArg _ (hside one_ne_zero (by linarith))
  have h : comp y hy.1 (p.trans (qmk α)) = comp x hx.1 p := by
    refine apply_trans_eq_of_local comp (fun z hz => ?_) hx.1 hy.1 p α hα
    by_cases hzS : z ∈ C.surface
    · refine ⟨range C.collar, C.isOpenEmbedding.isOpen_range.mem_nhds
        (C.surface_subset_range hzS), fun a b ha hb q η hη => ?_⟩
      obtain ⟨⟨s, r⟩, rfl⟩ := η.source ▸ (hη 0).1
      obtain ⟨⟨s', r'⟩, rfl⟩ := η.target ▸ (hη 1).1
      rw [hcollar _ ha, hcollar _ hb]
      refine congrArg G.connectedComponentMk ?_
      -- read in coordinates
      obtain ⟨Γ, hΓ⟩ : ∃ Γ : Path (s, r) (s', r'), Γ.map C.isOpenEmbedding.continuous = η := by
        let η' : Path (⟨_, mem_range_self (s, r)⟩ : range C.collar) ⟨_, mem_range_self (s', r')⟩ :=
          ⟨⟨fun t => ⟨η t, (hη t).1⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
            Subtype.ext η.target⟩
        refine ⟨(η'.map C.continuous_coord).cast
          (C.isOpenEmbedding.injective (C.collar_coord ⟨_, mem_range_self (s, r)⟩)).symm
          (C.isOpenEmbedding.injective (C.collar_coord ⟨_, mem_range_self (s', r')⟩)).symm,
          Path.ext (funext fun u => C.collar_coord (η' u))⟩
      subst hΓ
      have hsq := C.map_collar_eq (qmk (Γ.trans ((Path.refl s').prod (Path.segment r' 1))))
        (qmk (((Path.refl s).prod (Path.segment r 1)).trans
          ((Γ.map continuous_fst).prod (Path.refl 1)))) (by
          have e1 : qmk ((Γ.trans ((Path.refl s').prod (Path.segment r' 1))).map continuous_fst) =
              qmk (Γ.map continuous_fst) := by
            rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
            exact Path.Homotopic.Quotient.trans_refl _
          have e2 : qmk ((((Path.refl s).prod (Path.segment r 1)).trans
              ((Γ.map continuous_fst).prod (Path.refl 1))).map continuous_fst) =
              qmk (Γ.map continuous_fst) := by
            rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
            exact Path.Homotopic.Quotient.refl_trans _
          exact e1.trans e2.symm)
      simp only [← Path.Homotopic.Quotient.mk_map, Path.map_trans] at hsq
      simp only [Path.Homotopic.Quotient.mk_trans] at hsq
      refine Eq.trans (congrArg _ ?_) (Piece.of_trans _ _ (q.trans (qmk (C.fibrePath s r 1)))
        (((Γ.map continuous_fst).prod (Path.refl 1)).map C.isOpenEmbedding.continuous) fun u =>
          hX.collar_mem_sdiff (s := (Γ u).1)
            ((hX.collar_mem_iff (Γ u).1 (Γ u).2).1 (hη u).2) one_ne_zero)
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
      exact congrArg q.trans hsq
    · refine ⟨C.surfaceᶜ, C.isCompact.isClosed.isOpen_compl.mem_nhds hzS,
        fun a b ha hb q η hη => ?_⟩
      have ha' : a ∈ X \ C.surface := ⟨ha, η.source ▸ (hη 0).1⟩
      have hb' : b ∈ X \ C.surface := ⟨hb, η.target ▸ (hη 1).1⟩
      rw [hoff a ha', hoff b hb', Piece.of_trans ha' hb' q η fun t => ⟨(hη t).2, (hη t).1⟩]
  rw [hoff x hx, hoff y hy] at h
  exact SimpleGraph.ConnectedComponent.exact h.symm

variable (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
  η.Homotopic ζ)

include hloc hsc in
/-- The map of a colour to the tree does not fold. -/
private theorem eq_of_forget_eq (hX : C.IsColour X) {u v w : Piece x₀ (X \ C.surface)}
    (hu : (C.colourGraph X x₀).Adj v u) (hw : (C.colourGraph X x₀).Adj v w)
    (h : C.forget X u = C.forget X w) : u = w := by
  have key : ∀ (a b : ℝ) (_ : a = 1 ∨ a = -1) (ha : a ≠ 0) (ha' : b ≠ 0) (s s' : C.surface)
      (q : Quotient x₀ (s : M)) (q' : Quotient x₀ (s' : M)) (hs : (s : M) ∈ X)
      (hs' : (s' : M) ∈ X), (Piece.of s.2 q : Piece x₀ C.surface) = Piece.of s'.2 q' →
      Piece.of (hX.collar_mem_sdiff hs ha) (q.trans (C.out s a)) =
        Piece.of (hX.collar_mem_sdiff hs' ha) (q'.trans (C.out s' a)) →
      Piece.of (hX.collar_mem_sdiff hs ha') (q.trans (C.out s b)) =
        Piece.of (hX.collar_mem_sdiff hs' ha') (q'.trans (C.out s' b)) := by
    intro a b hone ha ha' s s' q q' hs hs' he hside
    obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 he
    obtain ⟨δ, hδ, -⟩ := Piece.of_eq_of_iff.1 hside
    obtain ⟨ζ, hζ⟩ := hX.joinedIn s s' a hone hs hs' ⟨η, hη⟩ ⟨δ, hδ⟩
    rw [show qmk η = qmk ζ from
      Path.Homotopic.Quotient.eq.2 (hsc _ _ η ζ hη fun t => (hζ t).2)]
    exact (of_trans_out hX hs hs' ζ hζ ha' q).symm
  obtain ⟨-, ⟨s, q, h₁, h₂, e₁, e₂⟩ | ⟨s, q, h₁, h₂, e₁, e₂⟩⟩ :=
      (SimpleGraph.fromRel_adj _ _ _).1 hu <;>
    obtain ⟨-, ⟨s', q', h₁', h₂', e₁', e₂'⟩ | ⟨s', q', h₁', h₂', e₁', e₂'⟩⟩ :=
      (SimpleGraph.fromRel_adj _ _ _).1 hw <;>
    have hs : (s : M) ∈ X := (hX.collar_mem_iff s 1).1 h₁.1 <;>
    have hs' : (s' : M) ∈ X := (hX.collar_mem_iff s' 1).1 h₁'.1
  · subst e₂ e₂'
    have hv := e₁.symm.trans e₁'
    exact key 1 (-1) (.inl rfl) one_ne_zero (by norm_num) s s' q q' hs hs'
      (C.ends_injective hloc h (congrArg (C.forget X) hv)) hv
  · subst e₂ e₁'
    exact (C.minus_ne_plus hloc (Piece.of s.2 q) (Piece.of s'.2 q')
      ⟨h, congrArg (C.forget X) (e₁.symm.trans e₂')⟩).elim
  · subst e₁ e₂'
    exact (C.minus_ne_plus hloc (Piece.of s'.2 q') (Piece.of s.2 q)
      ⟨h.symm, congrArg (C.forget X) (e₁'.symm.trans e₂)⟩).elim
  · subst e₁ e₁'
    have hv := e₂.symm.trans e₂'
    exact key (-1) 1 (.inr rfl) (by norm_num) one_ne_zero s s' q q' hs hs'
      (C.ends_injective hloc (congrArg (C.forget X) hv) h) hv

include hloc hsc in
/-- A path in a colour stays in its first piece, or leaves it through the first piece of the set
on the way to its end in the tree. -/
private theorem exists_step (hX : C.IsColour X) {x y : M} (hx : x ∈ X \ C.surface)
    (hy : y ∈ X \ C.surface) (p : Quotient x₀ x) (α : Path x y) (hα : ∀ t, α t ∈ X) :
    (Piece.of (W := C.surfaceᶜ) hx.2 p = Piece.of hy.2 (p.trans (qmk α)) ∧
        JoinedIn (X \ C.surface) x y) ∨
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∃ (s : C.surface) (q : Quotient x₀ (s : M)) (ha : a ≠ 0)
          (P : (C.graph x₀).Walk (Piece.of hx.2 p) (Piece.of hy.2 (p.trans (qmk α)))),
        (s : M) ∈ X ∧ JoinedIn (X \ C.surface) x (C.collar (s, a)) ∧ P.IsPath ∧ P.length ≠ 0 ∧
        C.side ha (Piece.of s.2 q) = Piece.of hx.2 p ∧
        C.side (neg_ne_zero.2 ha) (Piece.of s.2 q) = P.getVert 1 := by
  classical
  set G := C.colourGraph X x₀
  set u := Piece.of (x₀ := x₀) hx p
  set w := Piece.of hy (p.trans (qmk α))
  set K := G.connectedComponentMk u
  let f : K.toSimpleGraph →g C.graph x₀ :=
    ⟨fun z => C.forget X z.1, fun h => adj_forget hloc ((K.toSimpleGraph_adj _ _).1 h)⟩
  have hf : Function.Injective f := injective_hom_of_injOn_neighbours K.connected_toSimpleGraph
    (C.isTree_graph hloc).isAcyclic f fun z₁ z₂ z₃ h₁ h₃ e => Subtype.ext
      (eq_of_forget_eq hloc hsc hX ((K.toSimpleGraph_adj _ _).1 h₁)
        ((K.toSimpleGraph_adj _ _).1 h₃) e)
  have hw : w ∈ K.supp :=
    (SimpleGraph.ConnectedComponent.sound (reachable_of_path hX hx hy p α hα)).symm
  obtain ⟨W, hW⟩ := (K.connected_toSimpleGraph.preconnected ⟨u, rfl⟩ ⟨w, hw⟩).exists_isPath
  by_cases hn : W.length = 0
  · left
    have e : u = w := congrArg Subtype.val (W.eq_of_length_eq_zero hn)
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 e
    exact ⟨congrArg (C.forget X) e, η, hη⟩
  right
  have hadj : G.Adj u (W.getVert 1).1 := by
    have := W.adj_getVert_succ (i := 0) (Nat.pos_of_ne_zero hn)
    rw [W.getVert_zero] at this
    exact (K.toSimpleGraph_adj _ _).1 this
  let P : (C.graph x₀).Walk (Piece.of hx.2 p) (Piece.of hy.2 (p.trans (qmk α))) := W.map f
  have hP : P.IsPath := hW.map hf
  have hlen : P.length ≠ 0 := fun h => hn ((W.length_map f).symm.trans h)
  have hone : P.getVert 1 = C.forget X (W.getVert 1).1 := W.getVert_map f 1
  obtain ⟨-, ⟨s, q, h₁, h₂, e₁, e₂⟩ | ⟨s, q, h₁, h₂, e₁, e₂⟩⟩ :=
    (SimpleGraph.fromRel_adj _ _ _).1 hadj
  · obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 e₁
    exact ⟨1, .inl rfl, s, q, one_ne_zero, P, (hX.collar_mem_iff s 1).1 h₁.1, ⟨η, hη⟩, hP, hlen,
      (congrArg (C.forget X) e₁).symm, by rw [hone, e₂]; rfl⟩
  · obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 e₂
    refine ⟨-1, .inr rfl, s, q, by norm_num, P, (hX.collar_mem_iff s 1).1 h₁.1, ⟨η, hη⟩, hP, hlen,
      (congrArg (C.forget X) e₂).symm, ?_⟩
    rw [hone, e₁, side_congr _ (neg_neg (1 : ℝ)) one_ne_zero]
    rfl

variable (hvert : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surfaceᶜ) →
  (∀ t, ζ t ∈ C.surfaceᶜ) → η.Homotopic ζ)

include hloc hsc hvert in
/-- **The common first step.** Two paths with one class, each in a colour, either stay in one
piece of the complement, or start by leaving it through one piece of the set on the same side;
then every crossing of that piece from there comes nearer to the end. -/
theorem exists_common_step {Y : Set M} (hX : C.IsColour X) (hY : C.IsColour Y) {x y : M}
    (hxX : x ∈ X \ C.surface) (hxY : x ∈ Y) (hyX : y ∈ X \ C.surface) (hyY : y ∈ Y)
    (p : Quotient x₀ x) (α γ : Path x y) (hα : ∀ t, α t ∈ X) (hγ : ∀ t, γ t ∈ Y)
    (hαγ : α.Homotopic γ) :
    (Piece.of (W := C.surfaceᶜ) hxX.2 p = Piece.of hyX.2 (p.trans (qmk α)) ∧
        JoinedIn (X \ C.surface) x y ∧ JoinedIn (Y \ C.surface) x y) ∨
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∃ s s' : C.surface, (s : M) ∈ X ∧ (s' : M) ∈ Y ∧
        JoinedIn C.surface (s : M) s' ∧ JoinedIn (X \ C.surface) x (C.collar (s, a)) ∧
        JoinedIn (Y \ C.surface) x (C.collar (s', a)) ∧
        ∀ (c : C.surface) (σ : Path x (C.collar (c, a))) (ha : C.collar (c, -a) ∈ C.surfaceᶜ),
          JoinedIn C.surface (s : M) c → (∀ t, σ t ∈ C.surfaceᶜ) →
          (C.graph x₀).dist
              (Piece.of ha ((p.trans (qmk σ)).trans (qmk (C.fibrePath c a (-a)))))
              (Piece.of hyX.2 (p.trans (qmk α))) <
            (C.graph x₀).dist (Piece.of hxX.2 p) (Piece.of hyX.2 (p.trans (qmk α))) := by
  have hq : qmk γ = qmk α := (Path.Homotopic.Quotient.eq.2 hαγ).symm
  have hT := C.isTree_graph (x₀ := x₀) hloc
  have hend : Piece.of (W := C.surfaceᶜ) hyX.2 (p.trans (qmk γ)) =
      Piece.of hyX.2 (p.trans (qmk α)) := by rw [hq]
  rcases exists_step hloc hsc hX hxX hyX p α hα with ⟨he, hj⟩ | ⟨a, hone, s, q, ha, P, hs, hj, hP,
      hlen, hva, hvb⟩ <;>
    rcases exists_step hloc hsc hY ⟨hxY, hxX.2⟩ ⟨hyY, hyX.2⟩ p γ hγ with ⟨he', hj'⟩ |
      ⟨a', hone', s', q', ha', P', hs', hj', hP', hlen', hva', hvb'⟩
  · exact .inl ⟨he, hj, hj'⟩
  · refine absurd ?_ hlen'
    exact (SimpleGraph.Walk.isPath_copy P' rfl (hend.trans he.symm)).2 hP' |>
      SimpleGraph.Walk.isPath_iff_nil.1 |> fun h => by
        simpa using SimpleGraph.Walk.length_eq_zero_iff.2 h
  · refine absurd ?_ hlen
    exact (SimpleGraph.Walk.isPath_copy P rfl (hend.symm.trans he'.symm)).2 hP |>
      SimpleGraph.Walk.isPath_iff_nil.1 |> fun h => by
        simpa using SimpleGraph.Walk.length_eq_zero_iff.2 h
  right
  have hPP : P'.copy rfl hend = P :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim
      ⟨_, (SimpleGraph.Walk.isPath_copy P' rfl hend).2 hP'⟩ ⟨P, hP⟩)
  have hv1 : P'.getVert 1 = P.getVert 1 := by rw [← hPP, SimpleGraph.Walk.getVert_copy]
  -- the same piece of the set, on the same side
  obtain ⟨haa, hee⟩ : a' = a ∧ (Piece.of s'.2 q' : Piece x₀ C.surface) = Piece.of s.2 q := by
    have e₀ := hva'.trans hva.symm
    have e₁ := hvb'.trans (hv1.trans hvb.symm)
    have hflip : ∀ {e : Piece x₀ C.surface} (h : -(-1 : ℝ) ≠ 0), C.side h e = C.plus e :=
      fun {e} h => side_congr h (neg_neg 1) one_ne_zero e
    rcases hone with rfl | rfl <;> rcases hone' with rfl | rfl
    · exact ⟨rfl, C.ends_injective hloc e₁ e₀⟩
    · exact (C.minus_ne_plus hloc _ _ ⟨e₀, (hflip _).symm.trans e₁⟩).elim
    · exact (C.minus_ne_plus hloc _ _ ⟨e₁.trans (hflip _), e₀⟩).elim
    · exact ⟨rfl, C.ends_injective hloc e₀ ((hflip _).symm.trans (e₁.trans (hflip _)))⟩
  subst haa
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 hee.symm
  refine ⟨a', hone, s, s', hs, hs', ⟨η, hη⟩, hj, hj', fun c σ hc hsc' hσ => ?_⟩
  -- the piece of the set of a crossing from there
  obtain ⟨ν, hν⟩ := hsc'
  obtain ⟨δ, hδ, hδq⟩ := Piece.of_eq_of_iff.1 hva
  let ν' : Path s c := ⟨⟨fun t => ⟨ν t, hν t⟩, ν.continuous.subtype_mk _⟩, Subtype.ext ν.source,
    Subtype.ext ν.target⟩
  let Γ : Path (s, a') (c, a') := ν'.prod (Path.refl a')
  have hsq : (C.out s a').trans (qmk (Γ.map C.isOpenEmbedding.continuous)) =
      (qmk ν).trans (C.out c a') := C.out_trans_collar Γ
  have hσ' : qmk σ = (qmk δ.symm).trans (qmk (Γ.map C.isOpenEmbedding.continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (hvert _ _ _ _ hσ fun t => ?_)
    rw [Path.trans_apply]
    split_ifs
    · exact hδ _
    · exact fun h => ha (C.collar_mem_surface_iff.1 h)
  have hedge : (p.trans (qmk σ)).trans (qmk (C.fibrePath c a' (-a'))) =
      (q.trans (qmk ν)).trans (C.out c (-a')) := by
    rw [hσ', hδq, ← C.out_trans c a' (-a'), Path.Homotopic.Quotient.mk_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    congr 1
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk δ), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (C.out s a'), hsq]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  have hnext : Piece.of hc ((p.trans (qmk σ)).trans (qmk (C.fibrePath c a' (-a')))) =
      P.getVert 1 := by
    rw [hedge, ← hvb, ← Piece.of_trans s.2 c.2 q ν hν, side_of]
  rw [hnext]
  have hdist : ∀ {u w : Piece x₀ C.surfaceᶜ} (Q : (C.graph x₀).Walk u w), Q.IsPath →
      (C.graph x₀).dist u w = Q.length := fun {u w} Q hQ => by
    obtain ⟨R, hR, hl⟩ := hT.connected.exists_path_of_dist u w
    rw [← hl, show R = Q from
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨R, hR⟩ ⟨Q, hQ⟩)]
  rw [hdist P hP]
  refine (SimpleGraph.dist_le (P.drop 1)).trans_lt ?_
  rw [SimpleGraph.Walk.drop_length]
  omega

end Canon.TwoSidedCut

end
