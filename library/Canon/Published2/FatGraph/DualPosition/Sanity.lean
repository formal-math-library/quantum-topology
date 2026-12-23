/-
Tests for the dual position of a fat graph on a triangulated surface.
-/
import Canon.Lemmas.Links2.FatGraph.DualHomeomorph
import Canon.Published2.FatGraph.DualPosition

/-!
# Tests: the dual fat graph on the surface

For every ideal triangulation of a surface without boundary, some homeomorphism puts the dual fat
graph in dual position.  Then the graph meets every edge of the triangulation in one point, and an
edge of the graph stays in the triangle of its end after this point.  A homeomorphism of the surface
that moves a triangle or an edge to another one destroys the position, as the exchange of the two
triangles of a punctured torus does.
-/

namespace Published2.FatGraph.DualPositionSanity

open Set unitInterval Surface Graph.Realization DualHomeomorph

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}
  {hT : ∀ e, ¬ T.IsBoundaryEdge e} {h : Thickening (ofTriangulation T hT) ≃ₜ S}

/-- **The surface of the dual fat graph is the triangulated surface.**  For every ideal
triangulation of a surface without boundary there is a homeomorphism that puts the dual fat graph in
dual position. -/
theorem isDualPosition_dualHomeomorph : IsDualPosition (dualHomeomorph T hT) where
  vertex_mem f := ⟨⟨_, rfl⟩, by
    rw [mem_iUnion, not_exists]
    exact faceMap_centre_notMem f⟩
  exists_crossing p := ⟨⟨1 / 2, by norm_num, by norm_num⟩, fun t e => by
    rw [dualHomeomorph_edgePoint_mem_iff, Subtype.ext_iff]⟩

/-- The graph meets every edge of the triangulation in exactly one point. -/
theorem existsUnique_mem_edgeSet (hh : IsDualPosition h) (e : E) :
    ∃! x, h (spine _ x) ∈ T.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨t₀, h0⟩ := hh.exists_crossing (f, k)
  refine ⟨edgePoint _ (f, k) t₀, (h0 _ _).2 ⟨rfl, rfl⟩, fun x hx => ?_⟩
  obtain ⟨g, rfl⟩ | ⟨q, t, rfl⟩ := exists_eq x
  · exact ((hh.vertex_mem g).2 (mem_iUnion_of_mem _ hx)).elim
  · obtain ⟨t₁, h1⟩ := hh.exists_crossing q
    have hq := ((h1 t _).1 hx).2.symm
    by_cases hqf : q = (f, k)
    · subst hqf
      rw [((h0 t _).1 hx).1]
    · obtain rfl := eq_reverse T hT hqf hq
      rw [← edgePoint_reverse] at hx ⊢
      simp only [(ofTriangulation T hT).reverse_reverse] at hx ⊢
      rw [((h0 _ _).1 hx).1]

/-- The points inside a triangle are those with positive coordinates. -/
theorem faceMap_mem_inside_iff {f g : F} {x : idealTriangle} :
    T.faceMap g x ∈ T.faceSet f \ ⋃ e, T.edgeSet e ↔ g = f ∧ ∀ i, 0 < x.1 i := by
  refine ⟨fun ⟨⟨y, hy⟩, h⟩ => ?_, fun ⟨hg, hx⟩ => ⟨⟨x, hg ▸ rfl⟩, ?_⟩⟩
  · have hx (i : Fin 3) : 0 < x.1 i := by
      refine (x.2.1.1 i).lt_of_ne' fun h0 => h (mem_iUnion_of_mem (T.side g (i + 1)) ?_)
      exact T.faceMap_mem_edgeSet (by simpa [add_assoc] using h0)
    exact ⟨(T.eq_of_faceMap_eq_of_pos hx hy.symm).1, hx⟩
  · rw [mem_iUnion, not_exists]
    exact T.faceMap_notMem_edgeSet_of_pos hx

/-- The points inside a triangle form an open set. -/
theorem isOpen_inside (f : F) : IsOpen (T.faceSet f \ ⋃ e, T.edgeSet e) := by
  simp only [T.isOpen_iff_faceMap, faceMap_mem_inside_iff]
  intro g
  by_cases hg : g = f
  · simp only [hg, true_and, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_subtype_val)
  · simp [hg]

/-- After the point on the dual edge, an edge of the graph stays in the triangle of its end. -/
theorem mem_faceSet_of_lt (hh : IsDualPosition h) {p : F × Fin 3} {t₀ t : I}
    (h0 : h (spine _ (edgePoint _ p t₀)) ∈ T.edgeSet (T.side p.1 p.2)) (ht : t₀ < t) :
    h (spine _ (edgePoint _ p t)) ∈ T.faceSet p.1 := by
  let path : ℝ → S := fun t => h (spine _ (edgePoint _ p (projIcc 0 1 zero_le_one t)))
  have hc : Continuous path := h.continuous.comp ((spine _).continuous.comp
    ((continuous_edgePoint p).comp continuous_projIcc))
  have hs : path '' Ioc t₀ 1 ⊆ T.faceSet p.1 \ ⋃ e, T.edgeSet e := by
    refine (isPreconnected_Ioc.image _ hc.continuousOn).subset_left_of_subset_union
      (v := ⋃ g : {g // g ≠ p.1}, (T.faceSet g \ ⋃ e, T.edgeSet e))
      (isOpen_inside p.1) (isOpen_iUnion fun g => isOpen_inside g.1) ?_ ?_ ?_
    · rw [disjoint_iUnion_right]
      refine fun g => disjoint_left.2 fun s hs hs' => g.2 ?_
      obtain ⟨g', x, rfl⟩ := T.exists_faceMap_eq s
      exact (faceMap_mem_inside_iff.1 hs').1.symm.trans (faceMap_mem_inside_iff.1 hs).1
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨g, x, hx⟩ := T.exists_faceMap_eq (path u)
      obtain ⟨t₁, h1⟩ := hh.exists_crossing p
      have hu' : path u ∈ T.faceSet g \ ⋃ e, T.edgeSet e := by
        refine ⟨⟨x, hx⟩, fun h => ?_⟩
        obtain ⟨e, he⟩ := mem_iUnion.1 h
        have h2 := ((h1 _ _).1 he).1.trans ((h1 _ _).1 h0).1.symm
        have h3 := congrArg Subtype.val h2
        rw [projIcc_of_mem _ ⟨t₀.2.1.trans hu.1.le, hu.2⟩] at h3
        exact hu.1.ne' h3
      by_cases hg : g = p.1
      · exact .inl (hg ▸ hu')
      · exact .inr (mem_iUnion_of_mem ⟨g, hg⟩ hu')
    · refine ⟨path 1, ⟨1, ⟨lt_of_lt_of_le (Subtype.coe_lt_coe.2 ht) t.2.2, le_rfl⟩, rfl⟩, ?_⟩
      simp only [path, projIcc_right]
      exact edgePoint_one (Γ := (ofTriangulation T hT).toLinkGraph) p ▸ hh.vertex_mem p.1
  have := hs ⟨t, ⟨ht, t.2.2⟩, rfl⟩
  simp only [path, projIcc_val] at this
  exact this.1

/-- A homeomorphism of the surface that moves a triangle to another one destroys the position. -/
theorem not_isDualPosition_of_faceSet (hh : IsDualPosition h) {g : S ≃ₜ S} {f f' : F} (hf : f ≠ f')
    (hg : g '' T.faceSet f ⊆ T.faceSet f') : ¬ IsDualPosition (h.trans g) := fun hh' => by
  have h1 := hh'.vertex_mem f
  have h2 : g (h (spine _ (vertex _ f))) ∈ T.faceSet f' :=
    hg (mem_image_of_mem g (hh.vertex_mem f).1)
  obtain ⟨k, x, hx⟩ := T.exists_faceMap_eq (g (h (spine _ (vertex _ f))))
  rw [Homeomorph.trans_apply, ← hx] at h1
  rw [← hx] at h2
  exact hf ((faceMap_mem_inside_iff.1 h1).1.symm.trans (faceMap_mem_inside_iff.1 ⟨h2, h1.2⟩).1)

/-- A homeomorphism of the surface that moves an edge to another one destroys the position. -/
theorem not_isDualPosition_of_edgeSet (hh : IsDualPosition h) {g : S ≃ₜ S} {e e' : E} (he : e ≠ e')
    (hg : g '' T.edgeSet e ⊆ T.edgeSet e') : ¬ IsDualPosition (h.trans g) := fun hh' => by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨t₀, h0⟩ := hh.exists_crossing (f, k)
  obtain ⟨t₁, h1⟩ := hh'.exists_crossing (f, k)
  exact he ((h1 t₀ e').1 (hg (mem_image_of_mem g ((h0 t₀ _).2 ⟨rfl, rfl⟩)))).2.symm

/-- The once-punctured torus glued from two triangles, each side of one glued to the side of the
other with the same number. -/
def torus : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3)
    where
  side _ k := k
  finite_faces := inferInstance
  side_surjective e := ⟨0, e, rfl⟩
  side_le_two := by decide
  toHomeomorph := .refl _

/-- Every edge of the torus lies between the two triangles. -/
theorem torus_not_boundary (e : Fin 3) : ¬ torus.IsBoundaryEdge e := fun ⟨_, _, h⟩ =>
  zero_ne_one (congrArg Prod.fst ((h (0, e) rfl).trans (h (1, e) rfl).symm))

/-- The exchange of the two triangles of the torus moves the graph out of dual position. -/
theorem not_isDualPosition_exchange : ¬ IsDualPosition
    ((dualHomeomorph torus torus_not_boundary).trans
      (IdealRealization.mapHomeomorph (Equiv.swap 0 1) (Equiv.refl _) fun _ _ => rfl)) :=
  not_isDualPosition_of_faceSet isDualPosition_dualHomeomorph (f := 0) (f' := 1) zero_ne_one <| by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

end Published2.FatGraph.DualPositionSanity
