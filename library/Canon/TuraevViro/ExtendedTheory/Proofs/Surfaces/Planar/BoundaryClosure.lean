/-
Closing a coherent surface complex along the circles of its surface.
-/
import Canon.Lemmas.Triangulation.Linearisation
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans

/-!
# The discs of a triangulated surface

When the positive orderings of a triangulated surface are coherent and the free darts are the
edges on the circles, the cycles of free darts are the circles, so the complex is closed by one
disc along each.

## Main results

* `TuraevViro.Surfaces.nonempty_discClosure_of_circles`: the decomposition.
-/

open Function Set Relation AbstractSimplicialComplex BordismB
open scoped Manifold Topology

noncomputable section

namespace TuraevViro.Surfaces

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}

/-- Every vertex of a triangulated closed curve is on an edge. -/
theorem exists_edge_at (Tb : TriangulationB N.carrier) (u : Fin Tb.numVertices) :
    ∃ x, u ≠ x ∧ {u, x} ∈ Tb.faces := by
  classical
  by_contra! hno
  have honly : Tb.complex.openStarB u = {Tb.complex.vertex u} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun y (hy : 0 < (y : Fin Tb.numVertices → ℝ) u) => ?_⟩
    · show 0 < (Tb.complex.vertex u : Fin Tb.numVertices → ℝ) u
      simp [vertex_apply]
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hus : u ∈ s := mem_of_mem_closedFace_of_ne_zero hys hy.ne'
    have hzero : ∀ w, w ≠ u → (y : Fin Tb.numVertices → ℝ) w = 0 := fun w hw => by
      by_contra h
      exact hno w (Ne.symm hw) (Tb.down_closed s hs _ (Finset.insert_subset hus
        (Finset.singleton_subset_iff.2 (mem_of_mem_closedFace_of_ne_zero hys h)))
        (Finset.insert_nonempty _ _))
    refine Subtype.ext (funext fun w => ?_)
    rw [vertex_apply]
    split_ifs with hw
    · subst hw
      have := hys.1.2
      rwa [Fintype.sum_eq_single w hzero] at this
    · exact hzero w hw
  have hopen := Tb.toHomeomorph.isOpenMap _ (Tb.complex.isOpen_openStar u)
  rw [honly, image_singleton] at hopen
  set z := Tb.toHomeomorph (Tb.complex.vertex u)
  have h := (chartAt (EuclideanSpace ℝ (Fin 1)) z).isOpen_image_of_subset_source hopen
    (singleton_subset_iff.2 (mem_chart_source _ z))
  rw [image_singleton] at h
  exact not_isOpen_singleton _ h

variable {K : TriangulationB S.carrier} {P : Set (Fin 3 → Fin K.numVertices)} {ι : Type}
  [TopologicalSpace ι] [DiscreteTopology ι]

/-- The point is on the circles. -/
def OnBoundary (z : K.complex.stdRealization) : Prop :=
  ∃ y, K.toHomeomorph z = S.outCollar (⟨0, le_rfl⟩, y)

/-- **The discs.**  The circles are told apart by `c`, and `mk i` is the vertex at the point `q i`
of the circle `i`. -/
theorem nonempty_discClosure_of_circles (hK : ∀ t ∈ K.faces, t.card ≤ 3)
    (hcoh : IsCoherent K.complex.toPreAbstractSimplicialComplex P)
    (hfree : ∀ d : K.complex.toPreAbstractSimplicialComplex.Dart, IsFree P d →
      ∃ z : K.complex.stdRealization, 0 < (z : Fin K.numVertices → ℝ) d.1.1 ∧
        0 < (z : Fin K.numVertices → ℝ) d.1.2 ∧ OnBoundary z)
    (hedge : ∀ (d : K.complex.toPreAbstractSimplicialComplex.Dart) (z : K.complex.stdRealization),
      (z : Fin K.numVertices → ℝ) = Pi.single d.1.1 (1 / 2) + Pi.single d.1.2 (1 / 2) →
        OnBoundary z → IsFree P d ∨ IsFree P d.swap)
    {c : N.carrier → ι} (hc : Continuous c) (hconn : ∀ i, _root_.IsPreconnected (c ⁻¹' {i}))
    {q : ι → N.carrier} (hcq : ∀ i, c (q i) = i) (mk : ι → Fin K.numVertices)
    (hmk : ∀ i, K.toHomeomorph (K.complex.vertex (mk i)) = S.outCollar (⟨0, le_rfl⟩, q i)) :
    Nonempty (DiscClosure K.complex.toPreAbstractSimplicialComplex P mk) := by
  classical
  obtain ⟨Tb, j, hj, hpt⟩ := exists_restriction_of_card_le (N := N) (S := S) hK
  let sx : Tb.complex.stdRealization → stdSimplex ℝ (Fin Tb.numVertices) := fun y =>
    ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩
  -- a point of the circles seen in the surface
  have hlift : ∀ z : K.complex.stdRealization, OnBoundary z →
      ∃ y : Tb.complex.stdRealization,
        (z : Fin K.numVertices → ℝ) = stdSimplex.map j (sx y) ∧
          K.toHomeomorph z = S.outCollar (⟨0, le_rfl⟩, Tb.toHomeomorph y) := fun z ⟨n, hn⟩ => by
    obtain ⟨hx, he⟩ := hpt (Tb.toHomeomorph.symm n)
    rw [Tb.toHomeomorph.apply_symm_apply] at he
    exact ⟨_, congrArg Subtype.val (K.toHomeomorph.injective (hn.trans he.symm)), by
      rw [Tb.toHomeomorph.apply_symm_apply]; exact hn⟩
  have hpos : ∀ (z : K.complex.stdRealization) (y : Tb.complex.stdRealization),
      (z : Fin K.numVertices → ℝ) = stdSimplex.map j (sx y) →
      ∀ a, 0 < (z : Fin K.numVertices → ℝ) a →
        ∃ u, j u = a ∧ 0 < (y : Fin Tb.numVertices → ℝ) u := fun z y he a ha =>
    SurfaceTriangulation.exists_pos_of_map_pos j (sx y) (by rwa [he] at ha)
  have hup : ∀ (y : Tb.complex.stdRealization) u,
      (stdSimplex.map j (sx y) : Fin K.numVertices → ℝ) (j u) =
        (y : Fin Tb.numVertices → ℝ) u := fun y u => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single u
      (fun v hv hne => absurd (hj.injective (Finset.mem_filter.1 hv).2) hne) (by simp)]
    rfl
  let Free := {d : K.complex.toPreAbstractSimplicialComplex.Dart // IsFree P d}
  have hend : ∀ d : Free, ∃ u x, d.1.1 = (j u, j x) ∧ {u, x} ∈ Tb.faces := fun d => by
    obtain ⟨z, ha, hb, hz⟩ := hfree d.1 d.2
    obtain ⟨y, hy, -⟩ := hlift z hz
    obtain ⟨u, hu, hyu⟩ := hpos z y hy _ ha
    obtain ⟨x, hx, hyx⟩ := hpos z y hy _ hb
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    exact ⟨u, x, Prod.ext hu.symm hx.symm, Tb.down_closed s hs _ (Finset.insert_subset
      (mem_of_mem_closedFace_of_ne_zero hys hyu.ne') (Finset.singleton_subset_iff.2
      (mem_of_mem_closedFace_of_ne_zero hys hyx.ne'))) (Finset.insert_nonempty _ _)⟩
  choose st en hend using hend
  let col : Fin Tb.numVertices → ι := fun u => c (Tb.toHomeomorph (Tb.complex.vertex u))
  have hst : ∀ (d : Free) u, d.1.1.1 = j u → st d = u := fun d u h =>
    hj.injective (by rw [← h, (hend d).1])
  have hlabel : ∀ d e : Free, d.1.1.2 = e.1.1.1 → col (st d) = col (st e) := fun d e h => by
    rw [show st e = en d from hst e _ (by rw [← h, (hend d).1])]
    exact colour_eq_of_edge Tb hc (hend d).2
  -- an edge of the circles is free on one side
  have hside : ∀ u x, u ≠ x → {u, x} ∈ Tb.faces →
      ∃ d : Free, d.1.1 = (j u, j x) ∨ d.1.1 = (j x, j u) := fun u x hux hf => by
    let y₀ : Fin Tb.numVertices → ℝ := Pi.single u (1 / 2) + Pi.single x (1 / 2)
    have hy₀ : y₀ ∈ closedFace ({u, x} : Finset (Fin Tb.numVertices)) := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · simp only [y₀, Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
      · simp [y₀, Finset.sum_add_distrib]; norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [y₀, hv.1, hv.2]
    let y : Tb.complex.stdRealization := ⟨y₀, closedFace_subset_realization Tb.complex hf hy₀⟩
    obtain ⟨hx, he⟩ := hpt y
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hx
    have hmem : ∀ v, 0 < (y : Fin Tb.numVertices → ℝ) v → j v ∈ s := fun v hv =>
      mem_of_mem_closedFace_of_ne_zero hzs (by rw [hup]; exact hv.ne')
    let d : K.complex.toPreAbstractSimplicialComplex.Dart := ⟨(j u, j x), hj.injective.ne hux,
      K.down_closed s hs _ (Finset.insert_subset (hmem u (by simp [y, y₀, hux]))
        (Finset.singleton_subset_iff.2 (hmem x (by simp [y, y₀, hux.symm]))))
        (Finset.insert_nonempty _ _)⟩
    suffices hz : (stdSimplex.map j (sx y) : Fin K.numVertices → ℝ) =
        Pi.single (j u) (1 / 2) + Pi.single (j x) (1 / 2) by
      rcases hedge d ⟨_, hx⟩ hz ⟨_, he⟩ with h | h
      · exact ⟨⟨d, h⟩, Or.inl rfl⟩
      · exact ⟨⟨d.swap, h⟩, Or.inr rfl⟩
    funext v
    by_cases hr : v ∈ range j
    · obtain ⟨w, rfl⟩ := hr
      rw [hup]
      simp [y, y₀, Pi.single_apply, hj.injective.eq_iff]
    · rw [show (stdSimplex.map j (sx y) : Fin K.numVertices → ℝ) v = 0 from by
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        exact Finset.sum_eq_zero fun w hw => absurd ⟨w, (Finset.mem_filter.1 hw).2⟩ hr]
      have hvu : v ≠ j u := fun e => hr ⟨u, e.symm⟩
      have hvx : v ≠ j x := fun e => hr ⟨x, e.symm⟩
      simp [hvu, hvx]
  have hout : ∀ u, ∃ d : Free, d.1.1.1 = j u := fun u => by
    obtain ⟨x, hux, hf⟩ := exists_edge_at Tb u
    obtain ⟨d, hd | hd⟩ := hside u x hux hf
    · exact ⟨d, by rw [hd]⟩
    · obtain ⟨e, he, he'⟩ := (hcoh.existsUnique_free_out d.2).1
      exact ⟨⟨e, he⟩, he'.trans (by rw [hd])⟩
  choose out hout using hout
  have hself : ∀ d : Free, out (st d) = d := fun d =>
    Subtype.ext (hcoh.freeUnique _ _ (out _).2 d.2 (by rw [hout, (hend d).1]))
  have hchain : ∀ u x, ReflTransGen (fun a b => {a, b} ∈ Tb.faces) u x →
      EqvGen (fun a b : Free => a.1.1.2 = b.1.1.1) (out u) (out x) := by
    intro u x h
    induction h with
    | refl => exact .refl _
    | @tail a b _ hab ih =>
      refine ih.trans _ _ _ ?_
      by_cases he : a = b
      · exact he ▸ .refl _
      obtain ⟨d, hd | hd⟩ := hside a b he hab
      · have : d = out a := Subtype.ext (hcoh.freeUnique _ _ d.2 (out a).2 (by rw [hout, hd]))
        exact .rel _ _ (by rw [← this, hout, hd])
      · have : d = out b := Subtype.ext (hcoh.freeUnique _ _ d.2 (out b).2 (by rw [hout, hd]))
        exact (EqvGen.rel _ _ (by rw [← this, hout, hd])).symm
  refine hcoh.nonempty_discClosure (fun d : Free => col (st d)) hlabel
    (fun d e h => hself d ▸ hself e ▸ hchain _ _ (reflTransGen_of_colour_eq Tb hconn h)) fun i => ?_
  obtain ⟨y, hy, hye⟩ := hlift _ ⟨_, hmk i⟩
  obtain ⟨u, hu, hyu⟩ := hpos _ y hy (mk i) (by simp [vertex_apply])
  have hzero : ∀ v, v ≠ u → (y : Fin Tb.numVertices → ℝ) v = 0 := fun v hv => by
    rw [← hup y v, ← hy, vertex_apply, if_neg fun e => hv (hj.injective (e.trans hu.symm))]
  have hyv : y = Tb.complex.vertex u := by
    refine Subtype.ext (funext fun v => ?_)
    rw [vertex_apply]
    split_ifs with hv
    · subst hv
      rw [← hup y v, ← hy, hu, vertex_apply, if_pos rfl]
    · exact hzero v hv
  refine ⟨out u, ?_, (hout u).trans hu⟩
  rw [hst _ _ (hout u)]
  simp only [col]
  have he : q i = Tb.toHomeomorph y :=
    (Prod.ext_iff.1 (S.injective_outCollar ((hmk i).symm.trans hye))).2
  rw [← hyv, ← he, hcq]

end TuraevViro.Surfaces
