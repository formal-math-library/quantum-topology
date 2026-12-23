import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FanWalk
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Arcs through one fan are homotopic

In each face an arc that turns one way leaves through the side next to the one it entered through,
so it walks round a corner, and the walk is determined by its first side. Two arcs through the
chains of one fan hence cross the same sides, and so are homotopic with ends moving in the boundary.

## Main results

* `Canon.SurfaceGluing.IsNormal.eq_cornerExit_of_turnsOneWay`
* `Canon.SurfaceGluing.SideCoordinates.areHomotopicArcs_of_isChain`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology unitInterval

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S}

namespace IdealTriangulation

variable {d : Bool} {s t u u' : Fin T.numFaces × Fin 3} {L L' : List (Fin T.numFaces × Fin 3)}

/-- A walk round a corner up to the boundary is determined by its first side. -/
lemma CornerWalk.eq_of_isBoundary (h : T.CornerWalk d s L u) (h' : T.CornerWalk d s L' u')
    (hu : (T.edge (T.side (cornerExit d u).1 (cornerExit d u).2)).IsBoundary)
    (hu' : (T.edge (T.side (cornerExit d u').1 (cornerExit d u').2)).IsBoundary) :
    L = L' ∧ u = u' := by
  induction h generalizing L' with
  | refl s =>
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | cross he hne => exact absurd (eq_of_side_eq_of_isBoundary hu he) hne
  | @cross s s₂ L u he hne _ ih =>
    cases h' with
    | refl => exact absurd (eq_of_side_eq_of_isBoundary hu' he) hne
    | @cross _ s₂' _ _ he' hne' h' =>
      obtain rfl : s₂' = s₂ := T.gluing.eq_of_side_eq he' he hne' hne
      obtain ⟨rfl, rfl⟩ := ih h' hu
      exact ⟨rfl, rfl⟩

/-- A path that leaves every face through the side next in the direction `d` walks round a
corner. -/
lemma CrossesAlong.exists_cornerWalk {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ}
    {a e : ℝ} (h : T.CrossesAlong γ c a s L e t)
    (hd : ∀ x y s h, a ≤ x → y ≤ e → T.TurnsAcross γ x y s h → h = cornerExit d s) :
    ∃ u, T.CornerWalk d s L u ∧ t = cornerExit d u := by
  induction h with
  | @last a e s t hr hc => exact ⟨s, .refl s, hd _ _ _ _ le_rfl le_rfl hr⟩
  | @cross a b e s h s' L t hr _ he hne hrest ih =>
    obtain rfl := hd _ _ _ _ le_rfl hrest.lt.le hr
    obtain ⟨u, hu, ht⟩ := ih fun x y s h hx hy => hd x y s h (hr.lt.le.trans hx) hy
    exact ⟨u, .cross he hne hu, ht⟩

/-- A path through the faces stops at a side it has a point on. -/
lemma CrossesAlong.mem_inner_edges {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ}
    {a e : ℝ} (h : T.CrossesAlong γ c a s L e t) :
    γ a ∈ (T.edge (T.side s.1 s.2)).inner ∧ γ e ∈ (T.edge (T.side t.1 t.2)).inner := by
  induction h with
  | last hr _ => exact ⟨hr.left_mem, hr.right_mem⟩
  | cross hr _ _ _ _ ih => exact ⟨hr.left_mem, ih.2⟩

/-- An edge with a boundary point of the punctured surface in it is a boundary edge. -/
lemma isBoundary_of_mem_inner {e : Fin T.numEdges} {x : S.punctured}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (he : (x : S.carrier) ∈ (T.edge e).inner) :
    (T.edge e).IsBoundary :=
  (T.edge e).isInterior_or_isBoundary.resolve_left fun h =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h he)
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)

end IdealTriangulation

namespace SurfaceGluing

variable {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {α α' : Tangle S.punctured}
  {β β' : ∀ k, Tangle (G.piece k).punctured}

namespace IsNormal

variable {i : Fin α.numArcs}

/-- Through every point of an arc runs a segment, at the times of the arc. -/
lemma exists_segment_through (hn : G.IsNormal Tp α β) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ k, ∃ j : Fin (β k).numArcs, ∃ v ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ → ℝ, ρ v = y ∧
      ContinuousOn ρ (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ρ u ∈ Icc (0 : ℝ) 1 ∧
        (α.arc i (ρ u)).proj.1 = G.proj k ((β k).arc j u).proj.1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ρ u ∈ uIoo (ρ 0) (ρ 1) := by
  obtain ⟨⟨k, z⟩, hz⟩ := G.isQuotientMap.surjective (α.arc i y).proj.1
  obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over (α.arc i y) k z hz
  have hqs : q ∈ (β k).support := (hn.isPreimage k).symm.subset
    (show G.framedProj k q ∈ α.support from
      hqw ▸ .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hy⟩))
  rcases hqs with hqs | hqs
  · obtain ⟨l, -⟩ := mem_iUnion.1 hqs
    exact (Fin.cast (hn.numLoops_eq k) l).elim0
  obtain ⟨j, v, hv, hvq⟩ := mem_iUnion.1 hqs
  have e : G.proj k ((β k).arc j v).proj.1 = (α.arc i y).proj.1 := by
    rw [hvq, show q.proj.1 = z from congrArg Prod.fst hq]
    exact hz
  obtain ⟨ρ, hρc, hρ, hm⟩ := hn.exists_segmentTimes hv (j := j) (i := i) ⟨y, hy, e.symm⟩
  refine ⟨k, j, v, hv, ρ, ?_, hρc, hρ, fun u hu => ?_⟩
  · exact (hn.isEmbeddedDiagram.2.2.2.2 i i _ (hρ v hv).1 y hy ((hρ v hv).2.trans e)).2
  · rcases hm u hu with h | h
    · exact (uIoo_of_le (h.1.trans h.2).le).symm ▸ h
    · exact (uIoo_of_ge (h.1.trans h.2).le).symm ▸ h

/-- An arc that turns one way leaves every face through the side next in that direction. -/
theorem eq_cornerExit_of_turnsOneWay (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hn : G.IsNormal Tp α β) {d : Bool}
    (hd : ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ),
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
      ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, if d then c else !c) ∧
        (Tp k).side f n = (Tp k).endEdge (β k) (j, if d then !c else c))
    {x y : ℝ} {s h : Fin T.numFaces × Fin 3} (hx : 0 ≤ x) (hy : y ≤ 1)
    (hr : T.TurnsAcross (α.arcShadow i) x y s h) : h = IdealTriangulation.cornerExit d s := by
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 hr.lt
  have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
  obtain ⟨k, j, v, hv, ρ, rfl, hρc, hρ, hρm⟩ :=
    hn.exists_segment_through (i := i) (hsub (Ioo_subset_Icc_self hw))
  set a := fun u => ((β k).arc j u).proj.1
  have hac : ContinuousOn a (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((β k).contMDiffOn_arcCurve j).continuousOn
  have hshadow : ∀ u ∈ Icc (0 : ℝ) 1, α.arcShadow i (ρ u) = G.proj k (a u) := fun u hu =>
    congrArg Subtype.val (hρ u hu).2
  have hskel : ∀ b, α.arcShadow i (ρ (endTime b)) ∈ T.skeleton := fun b => by
    rw [hshadow _ (endTime_mem b)]
    exact .inr (mem_iUnion.2 ⟨_, proj_mem_inner hG ((Tp k).endOnEdge_endEdge (β k) (j, b))⟩)
  have hoff : ∀ u ∈ Ioo x y, α.arcShadow i u ∉ T.skeleton := fun u hu =>
    (T.disjoint_openFace_skeleton _).notMem_of_mem_left (hr.mapsTo hu)
  have hvI : v ∈ Ioo (0 : ℝ) 1 := (Tangle.exists_endTime_eq hv).resolve_right fun ⟨b, hb⟩ =>
    hoff _ hw (hb ▸ hskel b)
  -- the segment is over the whole piece between the two sides
  have hsegoff : ∀ u ∈ Ioo (0 : ℝ) 1, α.arcShadow i (ρ u) ∉ T.skeleton := fun u hu => by
    rw [hshadow _ (Ioo_subset_Icc_self hu)]
    rcases exists_edge_or_offCut (Tp := Tp) k (a u) with ⟨e, he⟩ | ⟨ho, g, hg⟩
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (edge_isBoundary hpiece k e he))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((β k).isTangleBand.arc_interior j u hu))
    · exact notMem_skeleton_of_openFace hpiece hG hg ho
  obtain ⟨c, hc⟩ : ∃ c, ρ (endTime !c) < ρ (endTime c) := by
    have h01 : ρ 0 ≠ ρ 1 := fun e => by simpa [e] using hρm v hvI
    rcases h01.lt_or_gt with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  have hwI : ρ v ∈ Ioo (ρ (endTime !c)) (ρ (endTime c)) := by
    have h₁ := hρm v hvI
    cases c
    · rwa [uIoo_of_ge (show ρ 1 ≤ ρ 0 from hc.le)] at h₁
    · rwa [uIoo_of_le (show ρ 0 ≤ ρ 1 from hc.le)] at h₁
  have hskx : α.arcShadow i x ∈ T.skeleton ∧ α.arcShadow i y ∈ T.skeleton :=
    ⟨.inr (mem_iUnion.2 ⟨_, hr.left_mem⟩), .inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)⟩
  have hcover : ∀ z ∈ Ioo (ρ (endTime !c)) (ρ (endTime c)), ∃ u ∈ Ioo (0 : ℝ) 1, ρ u = z := by
    intro z hz
    cases c
    · exact intermediate_value_Ioo' zero_le_one hρc hz
    · exact intermediate_value_Ioo zero_le_one hρc hz
  have hne : ∀ z ∈ Ioo (ρ (endTime !c)) (ρ (endTime c)), α.arcShadow i z ∉ T.skeleton :=
    fun z hz => by
      obtain ⟨u, hu, rfl⟩ := hcover z hz
      exact hsegoff u hu
  obtain rfl : x = ρ (endTime !c) := by
    rcases lt_trichotomy x (ρ (endTime !c)) with h | h | h
    · exact absurd (hskel _) (hoff _ ⟨h, hwI.1.trans hw.2⟩)
    · exact h
    · exact absurd hskx.1 (hne _ ⟨h, hw.1.trans hwI.2⟩)
  obtain rfl : y = ρ (endTime c) := by
    rcases lt_trichotomy y (ρ (endTime c)) with h | h | h
    · exact absurd hskx.2 (hne _ ⟨hwI.1.trans hw.2, h⟩)
    · exact h
    · exact absurd (hskel _) (hoff _ ⟨hw.1.trans hwI.2, h⟩)
  -- read in the piece over the face
  obtain ⟨z, hzc, hz, hz₀, hz₁⟩ :=
    hr.exists_lift ((α.continuousOn_arcShadow i).mono hsub)
  obtain ⟨K, ψ, E, hK⟩ := exists_pieces_over_faces hpiece hG
  obtain ⟨hψc, hψ, hside, hrot⟩ := hK s.1
  obtain ⟨hzw, hzwγ⟩ := hz _ (Ioo_subset_Icc_self hw)
  obtain rfl : K s.1 = k := by
    refine congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨K s.1, ψ s.1 (z (ρ v))⟩) (y := ⟨k, a v⟩)
      (Subtype.ext ((hψ _ hzw).trans (hzwγ.trans (hshadow v hv))))
      (mem_offCut_of_notMem_skeleton hG ?_))
    show (G.proj (K s.1) (ψ s.1 (z (ρ v))) : S.carrier) ∉ T.skeleton
    rw [hψ _ hzw, hzwγ]
    exact hoff _ hw
  have hseg : MapsTo ρ (Icc 0 1) (Icc (ρ (endTime !c)) (ρ (endTime c))) := fun u hu => by
    rcases Tangle.exists_endTime_eq hu with hu | ⟨b, rfl⟩
    · have := hρm u hu
      cases c <;> simp only [endTime, Bool.not_false, Bool.not_true] at hc ⊢
      · exact Ioo_subset_Icc_self (uIoo_of_ge hc.le ▸ this)
      · exact Ioo_subset_Icc_self (uIoo_of_le hc.le ▸ this)
    · rcases Decidable.em (b = c) with rfl | hb
      · exact right_mem_Icc.2 hc.le
      · rw [Bool.eq_not.2 hb]
        exact left_mem_Icc.2 hc.le
  have hEq : EqOn (fun u => ψ s.1 (z (ρ u))) a (Icc 0 1) := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (fun u hu => ?_)
      (hψc.comp (hzc.comp hρc hseg) fun u hu => (hz _ (hseg hu)).1) hac Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).ge
    have hu' := hseg (Ioo_subset_Icc_self hu)
    refine eq_of_proj_eq_same (Subtype.ext ((hψ _ (hz _ hu').1).trans ((hz _ hu').2.trans
      (hshadow u (Ioo_subset_Icc_self hu))))) (mem_offCut_of_notMem_skeleton hG ?_)
    rw [hψ _ (hz _ hu').1, (hz _ hu').2]
    exact hsegoff u hu
  have hedge : ∀ b m, z (ρ (endTime b)) ∈ stdTriangleSide m →
      (Tp (K s.1)).endEdge (β (K s.1)) (j, b) = E s.1 m := fun b m hm =>
    (Tp _).endEdge_eq_iff.2 (show ((a (endTime b)) : (G.piece (K s.1)).carrier) ∈ _ by
      rw [← hEq (endTime_mem b)]
      exact (hside m).2 _ hm)
  obtain ⟨f₀, n, h₁, h₂⟩ := hd (K s.1) j c _ _ (hρ _ (endTime_mem c)).1 (hρ _ (endTime_mem _)).1
    (hρ _ (endTime_mem c)).2 (hρ _ (endTime_mem _)).2 hc
  obtain ⟨δ, hδ⟩ := hrot f₀
  have hinj := ((hpiece (K s.1)).numFaces_eq_one_and_side_injective (Tp _)).2 f₀
  refine Prod.ext hr.fst_eq.symm ?_
  cases d <;> simp only [IdealTriangulation.cornerExit, Bool.false_eq_true, if_false, if_true,
    hedge (!c) s.2 hz₀, hedge c h.2 hz₁, hδ] at h₁ h₂ ⊢
  · exact (show ∀ n s h δ : Fin 3, n + 1 = s + δ → n = h + δ → h = s + 2 by decide) _ _ _ _
      (hinj h₁) (hinj h₂)
  · exact (show ∀ n s h δ : Fin 3, n + 1 = h + δ → n = s + δ → h = s + 1 by decide) _ _ _ _
      (hinj h₁) (hinj h₂)

end IsNormal

namespace SideCoordinates

variable {c c' : Fin T.numFaces × Fin 3 → ℕ}

/-- A boundary side of a corner of a chain: `true` for the side of the corner, `false` for the
next one. -/
def sideOfCorner (a : Fin T.numFaces × Fin 3) (w : Bool) : Fin T.numFaces × Fin 3 :=
  if w then a else nextSide a

/-- An arc through a chain, run from the end on a boundary side of a corner of its fan, walks
round that corner. -/
lemma exists_walk_of_isChain (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hn : G.IsNormal Tp α β) (hc : T.IsNormalWithColour α c)
    (P : SideCoordinates G T Tp π β c) {k a : Fin T.numFaces × Fin 3} {p : ℕ}
    (hk : IsChain c k p) {i : Fin α.numArcs} (hi : P.IsSegmentAt α i k p)
    (ha : (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k) {w : Bool}
    (hb : (T.edge (T.side (sideOfCorner a w).1 (sideOfCorner a w).2)).IsBoundary) :
    ∃ (b : Bool) (L : List (Fin T.numFaces × Fin 3)) (t u : Fin T.numFaces × Fin 3),
      T.CrossesAlong (fun x => α.arcShadow i (if b then 1 - x else x)) c 0
        (sideOfCorner a w) L 1 t ∧
      T.CornerWalk w (sideOfCorner a w) L u ∧ t = IdealTriangulation.cornerExit w u ∧
      (T.edge (T.side t.1 t.2)).IsBoundary := by
  obtain ⟨d, hd⟩ := P.turnsOneWay_of_isChain hn hc hpiece hG hk hi
  obtain ⟨hpa, lo, hlo⟩ := (P.isSegmentAt_iff_of_isChain hn hc hk ha).2 hi
  obtain ⟨hi', hhi⟩ := hn.exists_time_flip hlo
  have hsa := sideCount_nextSide (c := c) a
  have hflip := P.flipEnd_lowEnd hpa ⟨sideCount c (nextSide a) - 1 - p, by omega⟩
    (by simp only; omega)
  have hord := P.lt_iff_of_turnsOneWay hpiece hn hd hpa hlo hhi
  -- the end of the arc on the side
  obtain ⟨b, hwd, hmem⟩ : ∃ b : Bool, w = (if b then !d else d) ∧
      α.arcShadow i (endTime b) ∈
        (T.edge (T.side (sideOfCorner a w).1 (sideOfCorner a w).2)).inner := by
    have hat : ∀ {e : Σ k, (β k).End} {t : ℝ} {l : Fin T.numFaces × Fin 3},
        G.IsTimeAt α i e t → π e.1 ((Tp e.1).endEdge (β e.1) e.2) = T.side l.1 l.2 →
        α.arcShadow i t ∈ (T.edge (T.side l.1 l.2)).inner := fun h e => by
      rw [← e, Tangle.arcShadow, h.2]
      exact proj_mem_inner hG ((Tp _).endOnEdge_endEdge _ _)
    cases w
    · have h' := hhi
      rw [hflip] at h'
      rcases IsNormal.time_eq_zero_or_one hG h'
        (by rw [P.endEdge_endAt]; exact hb) with e | e <;> subst e
      · refine ⟨false, ?_, hat h' (P.endEdge_endAt _ _)⟩
        cases d
        · rfl
        · exact absurd (hord.2 rfl) (not_lt.2 hlo.1.1)
      · refine ⟨true, ?_, hat h' (P.endEdge_endAt _ _)⟩
        cases d
        · exact absurd (hord.1 (hlo.1.2.lt_of_ne (hn.time_flip_ne hlo hhi))) Bool.false_ne_true
        · rfl
    · rcases IsNormal.time_eq_zero_or_one hG hlo
        (by rw [lowEnd, P.endEdge_endAt]; exact hb) with e | e <;> subst e
      · refine ⟨false, ?_, hat hlo (P.endEdge_endAt _ _)⟩
        cases d
        · exact absurd (hord.1 (hhi.1.1.lt_of_ne (hn.time_flip_ne hlo hhi))) Bool.false_ne_true
        · rfl
      · refine ⟨true, ?_, hat hlo (P.endEdge_endAt _ _)⟩
        cases d
        · rfl
        · exact absurd (hord.2 rfl) (not_lt.2 hhi.1.2)
  obtain ⟨s, H, t₀, hcross⟩ := hc.exists_crossesAlong i
  obtain ⟨L, t, hL⟩ : ∃ L t, ∃ s', T.CrossesAlong
      (fun x => α.arcShadow i (if b then 1 - x else x)) c 0 s' L 1 t := by
    cases b
    · exact ⟨H, t₀, s, by simpa using hcross⟩
    · obtain ⟨H', h'⟩ := hcross.reverse
      exact ⟨H', s, t₀, by simpa using h'⟩
  obtain ⟨s', hL⟩ := hL
  obtain rfl : s' = sideOfCorner a w := IdealTriangulation.eq_of_side_eq_of_isBoundary hb (by
    by_contra hne
    refine (T.edge_disjoint hne).notMem_of_mem_left hL.mem_inner_edges.1 ?_
    cases b <;> simpa [endTime] using hmem)
  have hend : (T.edge (T.side t.1 t.2)).IsBoundary := by
    refine IdealTriangulation.isBoundary_of_mem_inner (x := (α.arc i (endTime !b)).proj.1)
      (α.isTangleBand.end_boundary i _) ?_
    have := hL.mem_inner_edges.2
    cases b <;> simpa [endTime, Tangle.arcShadow] using this
  obtain ⟨u, hu, htu⟩ := hL.exists_cornerWalk (d := w) fun x y s h hx hy hr => by
    subst hwd
    cases b
    · exact hn.eq_cornerExit_of_turnsOneWay hpiece hG hd hx hy
        (by simpa [funext_iff] using hr)
    · have hr' := hr.reverse
      simp only [if_true, sub_sub_self] at hr'
      obtain rfl := hn.eq_cornerExit_of_turnsOneWay hpiece hG hd (by linarith) (by linarith) hr'
      obtain ⟨f, n⟩ := h
      cases d <;> simp [IdealTriangulation.cornerExit, add_assoc]
  exact ⟨b, L, t, u, hL, hu, htu, hend⟩

/-- **Arcs through chains at one corner are homotopic**, their ends moving in the boundary. -/
theorem areHomotopicArcs_of_isChain (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hn : G.IsNormal Tp α β) (hn' : G.IsNormal Tp α' β')
    (hc : T.IsNormalWithColour α c) (hc' : T.IsNormalWithColour α' c')
    (P : SideCoordinates G T Tp π β c) (P' : SideCoordinates G T Tp π β' c')
    {k : Fin T.numFaces × Fin 3} {p p' : ℕ} (hk : IsChain c k p) (hk' : IsChain c' k p')
    {i : Fin α.numArcs} {i' : Fin α'.numArcs} (hi : P.IsSegmentAt α i k p)
    (hi' : P'.IsSegmentAt α' i' k p') : α.AreHomotopicArcs i α' i' := by
  -- a boundary side at a corner of the fan
  obtain ⟨a, w, ha, hb⟩ : ∃ (a : Fin T.numFaces × Fin 3) (w : Bool),
      (Quot.mk _ a : T.gluing.Fan) = Quot.mk _ k ∧
      (T.edge (T.side (sideOfCorner a w).1 (sideOfCorner a w).2)).IsBoundary := by
    obtain ⟨l, j, v, hv, ρ, hρ0, -, hρ, hρm⟩ :=
      hn.exists_segment_through (i := i) (left_mem_Icc.2 (zero_le_one (α := ℝ)))
    obtain ⟨b, rfl⟩ := (Tangle.exists_endTime_eq hv).resolve_left fun hvI => by
      have h := hρm v hvI
      rw [hρ0] at h
      exact h.1.not_ge (le_min (hρ 0 (by simp)).1.1 (hρ 1 (by simp)).1.1)
    set e : Σ k, (β k).End := ⟨l, (j, b)⟩
    have he : G.IsTimeAt α i e 0 := ⟨left_mem_Icc.2 zero_le_one, hρ0 ▸ (hρ _ hv).2⟩
    have hbd : (T.edge (π e.1 ((Tp e.1).endEdge (β e.1) e.2))).IsBoundary :=
      IdealTriangulation.isBoundary_of_mem_inner (α.isTangleBand.end_boundary i false)
        (show ((α.arc i 0).proj.1 : S.carrier) ∈ _ by
          rw [he.2]
          exact proj_mem_inner hG ((Tp l).endOnEdge_endEdge (β l) (j, b)))
    obtain ⟨a, q, hq, hlow | hflip⟩ := P.exists_lowEnd e
    · refine ⟨a, true, ((P.isSegmentAt_iff hn hc hpiece hG hk hi a q).1
        ⟨hq, 0, hlow ▸ he⟩).1, ?_⟩
      rw [hlow, lowEnd, P.endEdge_endAt] at hbd
      exact hbd
    · obtain ⟨t, ht⟩ := hn.exists_time_flip he
      refine ⟨a, false, ((P.isSegmentAt_iff hn hc hpiece hG hk hi a q).1
        ⟨hq, t, hflip ▸ ht⟩).1, ?_⟩
      have hsa := sideCount_nextSide (c := c) a
      rw [← flipEnd_flipEnd e, hflip, P.flipEnd_lowEnd hq
        ⟨sideCount c (nextSide a) - 1 - q, by omega⟩ (by simp only; omega), P.endEdge_endAt] at hbd
      exact hbd
  obtain ⟨b, L, t, u, hL, hw, htu, hend⟩ := exists_walk_of_isChain hpiece hG hn hc P hk hi ha hb
  obtain ⟨b', L', t', u', hL', hw', htu', hend'⟩ :=
    exists_walk_of_isChain hpiece hG hn' hc' P' hk' hi' ha hb
  obtain ⟨rfl, rfl⟩ := hw.eq_of_isBoundary hw' (htu ▸ hend) (htu' ▸ hend')
  obtain rfl : t = t' := htu.trans htu'.symm
  -- the square of the two arcs
  have hρm : ∀ (b : Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      (if b then 1 - x else x) ∈ Icc (0 : ℝ) 1 := fun b x hx => by
    cases b
    exacts [hx, ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩]
  have hpath : ∀ (γ : Tangle S.punctured) (i : Fin γ.numArcs) (b : Bool),
      ContinuousOn (fun x => γ.arcShadow i (if b then 1 - x else x)) (Icc 0 1) :=
    fun γ i b => (γ.continuousOn_arcShadow i).comp
      (by cases b <;> simp <;> fun_prop) (hρm b)
  have hrun : ∀ (γ : Tangle S.punctured) (i : Fin γ.numArcs) (b : Bool),
      ∃ (x y : S.punctured) (q : Path x y), ∀ v : I,
        q v = (γ.arc i (if b then 1 - (v : ℝ) else v)).proj.1 := fun γ i b =>
    ⟨_, _, ⟨⟨fun v => (γ.arc i (if b then 1 - (v : ℝ) else v)).proj.1,
      ((hpath γ i b).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩,
      rfl, rfl⟩, fun v => rfl⟩
  obtain ⟨x₀, x₁, q, hq⟩ := hrun α i b
  obtain ⟨y₀, y₁, q', hq'⟩ := hrun α' i' b'
  obtain ⟨hs, ht⟩ := hL.mem_inner_edges
  obtain ⟨hs', ht'⟩ := hL'.mem_inner_edges
  obtain ⟨η₀, h₀⟩ := (T.edge _).exists_path_inner (x := x₀) (y := y₀)
    (show (x₀ : S.carrier) ∈ _ by rw [← q.source, hq]; exact hs)
    (show (y₀ : S.carrier) ∈ _ by rw [← q'.source, hq']; exact hs')
  obtain ⟨η₁, h₁⟩ := (T.edge _).exists_path_inner (x := x₁) (y := y₁)
    (show (x₁ : S.carrier) ∈ _ by rw [← q.target, hq]; exact ht)
    (show (y₁ : S.carrier) ∈ _ by rw [← q'.target, hq']; exact ht')
  have hsq := hL.homotopic (hpath α i b) hL' (hpath α' i' b')
    (fun v => by rw [hq]; simp [Tangle.arcShadow]) (fun v => by rw [hq']; simp [Tangle.arcShadow])
    h₀ h₁
  have hbd : ∀ {e : Fin T.numEdges} {x : S.punctured}, (T.edge e).IsBoundary →
      (x : S.carrier) ∈ (T.edge e).inner → (𝓡∂ 2).IsBoundaryPoint x := fun he hx =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (he hx)
  obtain ⟨H, hH, hH0, hH1, hHb⟩ := Path.exists_sliding_homotopy
    (B := {x : S.punctured | (𝓡∂ 2).IsBoundaryPoint x})
    (fun v => hbd hb (h₀ v)) (fun v => hbd hend (h₁ v)) hsq
  refine ⟨xor b b', fun r => H (r.1, if b then 1 - r.2 else r.2),
    (hH.comp (continuous_fst.prodMk (by cases b <;> simp <;> fun_prop))).continuousOn,
    fun x hx => ?_, fun x hx => ?_,
    fun e s _ => ?_⟩
  · dsimp only
    rw [hH0, Path.extend_apply _ (hρm b x hx), hq]
    cases b <;> simp
  · dsimp only
    rw [hH1, Path.extend_apply _ (hρm b x hx), hq']
    cases b <;> cases b' <;> simp
  · cases b <;> cases e <;> simp [endTime] <;> first | exact (hHb s).1 | exact (hHb s).2

end SideCoordinates

end SurfaceGluing

end Canon

end
