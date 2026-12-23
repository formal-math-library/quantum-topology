import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation
import Canon.Models.DoubledTetrahedron
import Canon.Models.TruncatedDoubleAllCorners
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.ComplementaryLemmas.DevelopingHolonomy.FigureEight
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.PartiallyIdeal
import Canon.Lemmas.FurtherTheory.Ptolemy.TruncatedManifold
import Canon.Lemmas.KnotResurgence.FigureEightCuspTorus
import Canon.Lemmas.NormalSurfaces.Crushing.Fibres
import Canon.Lemmas.Ptolemy.ComplementMap
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Charts
import Canon.Lemmas.Topology.TetrahedralGluing.IdealMoves

/-!
# Tests for ideal triangulations of manifolds with boundary and for the 2–3 move

The collapsed space identifies two points exactly when they are boundary points of one component;
its cone points are the images of the boundary points.  The doubled tetrahedron is an ideal
triangulation, by two tetrahedra, of the doubled truncated tetrahedron, whose collapsed space is
the 3-sphere with four cone points; the half-space and the 3-sphere have no ideal triangulation.
Thurston's two tetrahedra are an ideal triangulation of the exterior of the figure-eight knot, whose
boundary is a torus.  The gluing determines the interior of the manifold.
No simplex of an ideal triangulation is folded onto itself: the two ends of an edge may be glued,
but an edge glued to itself backwards occurs in none, and the moves keep this.
The doubled tetrahedron becomes a gluing of three tetrahedra by a 2–3 move; a move adds one
tetrahedron and keeps the vertices, and a gluing without two distinct tetrahedra sharing a face admits none.
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold

namespace BoundaryCollapse.Sanity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Two points have one image exactly when they are equal or lie in one boundary component. -/
theorem mk_eq_mk_iff {x y : M} :
    (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y ↔ x = y ∨
      (x ∈ (𝓡∂ 3).boundary M ∧ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := Quot.eqvGen_exact h
    induction h' with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b hab ih =>
      rcases ih (Quot.eqvGen_sound hab) with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨connectedComponentIn_subset _ _ hb, ?_⟩
        rw [← connectedComponentIn_eq hb]
        exact mem_connectedComponentIn ha
    | trans a b c hab hbc ih ih' =>
      rcases ih (Quot.eqvGen_sound hab) with rfl | ⟨ha, hb⟩
      · exact ih' (Quot.eqvGen_sound hbc)
      · rcases ih' (Quot.eqvGen_sound hbc) with rfl | ⟨-, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, by rwa [connectedComponentIn_eq hb]⟩
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

/-- Interior points are not identified with other points. -/
theorem mk_eq_mk_iff_of_not_mem {x y : M} (hx : x ∉ (𝓡∂ 3).boundary M) :
    (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y ↔ x = y :=
  mk_eq_mk_iff.trans ⟨fun h => h.resolve_right fun h' => hx h'.1, Or.inl⟩

/-- The cone points are the images of the boundary points and of no other point. -/
theorem mk_mem_conePoints_iff {x : M} :
    (Quot.mk _ x : BoundaryCollapse M) ∈ conePoints M ↔ x ∈ (𝓡∂ 3).boundary M := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rcases mk_eq_mk_iff.1 h with rfl | ⟨-, hx⟩
  · exact hy
  · exact connectedComponentIn_subset _ _ hx

/-- A point of the half-space is a boundary point exactly when its first coordinate vanishes. -/
theorem mem_boundary_halfSpace_iff (x : EuclideanHalfSpace 3) :
    x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_coe, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The origin of the half-space. -/
def origin : EuclideanHalfSpace 3 := ⟨0, le_refl 0⟩

/-- Two boundary components stay apart: in two copies of the half-space the origins have
different images. -/
theorem mk_inl_ne_inr :
    (Quot.mk _ (Sum.inl origin) : BoundaryCollapse (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)) ≠
      Quot.mk _ (Sum.inr origin) := by
  intro h
  rcases mk_eq_mk_iff.1 h with h | ⟨hl, hr⟩
  · exact Sum.inl_ne_inr h
  · have := isPreconnected_connectedComponentIn.subset_isClopen
      (s := connectedComponentIn _ (Sum.inl origin)) isClopen_range_inl
      ⟨_, mem_connectedComponentIn hl, mem_range_self _⟩ hr
    obtain ⟨y, hy⟩ := this
    exact Sum.inl_ne_inr hy

/-- The origins of two copies of the half-space are cone points, and a point off the boundary is
not. -/
theorem conePoints_two_halfSpaces :
    (Quot.mk _ (Sum.inl origin) : BoundaryCollapse (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)) ∈
      conePoints (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) ∧
    (Quot.mk _ (Sum.inl ⟨EuclideanSpace.single 0 1, by simp⟩) :
      BoundaryCollapse (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)) ∉
      conePoints (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) := by
  simp only [mk_mem_conePoints_iff, ModelWithCorners.boundary_disjointUnion, mem_union,
    Sum.inl_injective.mem_set_image, mem_boundary_halfSpace_iff]
  exact ⟨Or.inl rfl, by simp⟩

/-- Boundary points of two half-spaces have different images. -/
theorem mk_inl_ne_inr_of_boundary :
    ∀ x y : EuclideanHalfSpace 3, x.1 0 = 0 → y.1 0 = 0 →
      (Quot.mk _ (Sum.inl x) : BoundaryCollapse (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)) ≠
        Quot.mk _ (Sum.inr y) := by
  intro x y _ _ h
  rcases mk_eq_mk_iff.1 h with h | ⟨hl, hr⟩
  · exact Sum.inl_ne_inr h
  · have := isPreconnected_connectedComponentIn.subset_isClopen
      (s := connectedComponentIn _ (Sum.inl x)) isClopen_range_inl
      ⟨_, mem_connectedComponentIn hl, mem_range_self _⟩ hr
    obtain ⟨z, hz⟩ := this
    exact Sum.inl_ne_inr hz

/-- In the half-space a boundary point and a point off the boundary stay apart. -/
theorem mk_ne_mk_of_pos :
    ∀ x y : EuclideanHalfSpace 3, x.1 0 = 0 → 0 < y.1 0 →
      (Quot.mk _ x : BoundaryCollapse (EuclideanHalfSpace 3)) ≠ Quot.mk _ y := by
  intro x y hx hy h
  have h' := (mk_eq_mk_iff_of_not_mem
    (by rw [mem_boundary_halfSpace_iff]; exact hy.ne')).1 h.symm
  rw [h', hx] at hy
  exact lt_irrefl _ hy

/-- In the half-space the image of a point off the boundary is no cone point. -/
theorem mk_not_mem_conePoints_of_pos :
    ∀ y : EuclideanHalfSpace 3, 0 < y.1 0 →
      (Quot.mk _ y : BoundaryCollapse (EuclideanHalfSpace 3)) ∉
        conePoints (EuclideanHalfSpace 3) := fun y hy => by
  rw [mk_mem_conePoints_iff, mem_boundary_halfSpace_iff]
  exact hy.ne'

/-- Two boundary components give two cone points. -/
theorem conePoints_two_halfSpaces_nontrivial :
    (conePoints (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3)).Nontrivial :=
  ⟨_, ⟨Sum.inl origin, by
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inl ⟨origin, (mem_boundary_halfSpace_iff _).2 rfl, rfl⟩, rfl⟩,
    _, ⟨Sum.inr origin, by
      rw [ModelWithCorners.boundary_disjointUnion]
      exact Or.inr ⟨origin, (mem_boundary_halfSpace_iff _).2 rfl, rfl⟩, rfl⟩, mk_inl_ne_inr⟩

/-- Collapsing the boundary of the half-space leaves points that are no cone points. -/
theorem compl_conePoints_halfSpace_nonempty :
    (conePoints (EuclideanHalfSpace 3))ᶜ.Nonempty :=
  ⟨_, mk_not_mem_conePoints_of_pos ⟨EuclideanSpace.single 0 1, by simp⟩ (by simp)⟩

end BoundaryCollapse.Sanity

namespace CollapsedIdealTriangulation.Sanity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Every vertex goes to a cone point. -/
theorem vertex_mem_conePoints (T : CollapsedIdealTriangulation M) (t : Fin T.n) (a : Fin 4) :
    T.homeo (T.gluing.vertex t a) ∈ BoundaryCollapse.conePoints M :=
  T.image_vertices ▸ mem_image_of_mem _ (mem_range_self (t, a))

/-- Every cone point is the image of a vertex. -/
theorem exists_vertex_eq (T : CollapsedIdealTriangulation M) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) : ∃ t a, T.homeo (T.gluing.vertex t a) = Quot.mk _ x := by
  have h : (Quot.mk _ x : BoundaryCollapse M) ∈ BoundaryCollapse.conePoints M := ⟨x, hx, rfl⟩
  rw [← T.image_vertices] at h
  obtain ⟨-, ⟨⟨t, a⟩, rfl⟩, h⟩ := h
  exact ⟨t, a, h⟩

/-- The collapsed space of a triangulated manifold is compact. -/
theorem compactSpace_collapse (T : CollapsedIdealTriangulation M) :
    CompactSpace (BoundaryCollapse M) :=
  T.homeo.compactSpace

/-- There are finitely many cone points. -/
theorem finite_conePoints (T : CollapsedIdealTriangulation M) :
    (BoundaryCollapse.conePoints M).Finite :=
  T.image_vertices ▸ (finite_range _).image _

/-- A nonempty manifold without boundary has no ideal triangulation. -/
theorem isEmpty_of_boundary_empty [Nonempty M] (h : (𝓡∂ 3).boundary M = ∅) :
    IsEmpty (CollapsedIdealTriangulation M) :=
  ⟨fun T => by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.homeo.symm (Quot.mk _ x))
    have := vertex_mem_conePoints T t 0
    simp [BoundaryCollapse.conePoints, h] at this⟩

/-- Material vertices are not allowed: no nonempty manifold without boundary has an ideal
triangulation, however it is triangulated. -/
theorem isEmpty_of_no_boundary :
    ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N],
      (𝓡∂ 3).boundary N = ∅ → Nonempty N → IsEmpty (CollapsedIdealTriangulation N) :=
  fun _ _ _ h h' => @isEmpty_of_boundary_empty _ _ _ h' h

open Canon.Models.DoubledTetrahedron in
/-- The 3-sphere has no ideal triangulation: it has no boundary. -/
theorem isEmpty_sphere :
    IsEmpty (CollapsedIdealTriangulation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine isEmpty_of_boundary_empty (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_coe, frontier_range_modelWithCornersEuclideanHalfSpace] at hx
  change (0 : ℝ) = Real.exp _ at hx
  exact (Real.exp_pos _).ne hx

/-- The half-space has no ideal triangulation: its collapsed space is not compact. -/
theorem isEmpty_halfSpace : IsEmpty (CollapsedIdealTriangulation (EuclideanHalfSpace 3)) :=
  ⟨fun T => by
    have := compactSpace_collapse T
    let f : BoundaryCollapse (EuclideanHalfSpace 3) → ℝ := Quot.lift (fun x => x.1 0)
      fun a b ⟨ha, hb⟩ => by
        rw [(BoundaryCollapse.Sanity.mem_boundary_halfSpace_iff a).1 ha,
          (BoundaryCollapse.Sanity.mem_boundary_halfSpace_iff b).1
            (connectedComponentIn_subset _ _ hb)]
    have hf : Continuous f := continuous_quot_lift _
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
    obtain ⟨c, hc⟩ := (isCompact_range hf).bddAbove
    have h : (|c| + 1 : ℝ) ∈ range f :=
      ⟨Quot.mk _ ⟨EuclideanSpace.single 0 (|c| + 1), by simp; positivity⟩, by simp [f]⟩
    linarith [hc h, le_abs_self c]⟩

open TruncatedDoubleFour in
/-- The doubled truncated tetrahedron, a compact connected 3-manifold with nonempty boundary,
has an ideal triangulation by two tetrahedra, the doubled tetrahedron. -/
theorem exists_triangulation :
    CompactSpace Manifold ∧ T2Space Manifold ∧ ConnectedSpace Manifold ∧
      ((𝓡∂ 3).boundary Manifold).Nonempty ∧
      ∃ T : CollapsedIdealTriangulation Manifold, T.n = 2 ∧ HEq T.gluing
        Canon.Models.DoubledTetrahedron.doubleGluing := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, triangulation, rfl, HEq.rfl⟩
  obtain ⟨w, hw, -⟩ := vertex_mem_conePoints triangulation (0 : Fin 2) 0
  exact ⟨w, hw⟩

open TruncatedDoubleFour in
/-- The doubled truncated tetrahedron collapses to the 3-sphere. -/
theorem collapse_homeomorph_sphere :
    Nonempty (BoundaryCollapse Manifold ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨collapseHomeo.trans Canon.Models.DoubledTetrahedron.kHomeoSphere⟩

open TruncatedDoubleFour Canon.Models.DoubledTetrahedron in
/-- The doubled truncated tetrahedron has four cone points, one for each boundary sphere. -/
theorem ncard_conePoints : (BoundaryCollapse.conePoints Manifold).ncard = 4 := by
  have h : BoundaryCollapse.conePoints Manifold =
      range fun a : Fin 4 => triangulation.homeo (doubleGluing.vertex 0 a) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun a =>
      vertex_mem_conePoints triangulation (0 : Fin 2) a)
    rw [← triangulation.image_vertices]
    rintro - ⟨-, ⟨⟨t, a⟩, rfl⟩, rfl⟩
    refine ⟨a, congrArg triangulation.homeo ?_⟩
    exact double_mk_eq _ (Or.inr ⟨a + 1, Pi.single_eq_of_ne (by fin_cases a <;> decide) _⟩)
  rw [h]
  refine (ncard_range_of_injective
    (triangulation.homeo.injective.comp vertex_zero_injective)).trans ?_
  simp

/-- One tetrahedron with two folded edges: the faces `0, 1` and the faces `2, 3` are glued so
that the edge `2 3` and the edge `0 1` come back backwards. -/
def foldedEdges : TetrahedralGluing (Fin 1) where
  partner f := (f.1, ![1, 0, 3, 2] f.2)
  vertexMap _ := Equiv.swap 0 1 * Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- One tetrahedron whose edges `0 1` and `2 3` have glued ends but are not folded: the faces
`0, 1` are glued fixing the edge `2 3`, and the faces `2, 3` fixing the edge `0 1`. -/
def loopEdges : TetrahedralGluing (Fin 1) where
  partner f := (f.1, ![1, 0, 3, 2] f.2)
  vertexMap f := if f.2 = 0 ∨ f.2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The point of the tetrahedron with the given weights on the corners. -/
def pointOf (w : Fin 4 → ℝ) (h : (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1) : stdSimplex ℝ (Fin 4) :=
  ⟨w, h⟩

theorem pointOf_apply (w : Fin 4 → ℝ) (h : (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1) (c : Fin 4) :
    (pointOf w h : Fin 4 → ℝ) c = w c :=
  rfl

/-- A folded edge: two different points inside the edge `2 3` of `foldedEdges` are glued. -/
theorem not_injectiveOnInteriors_foldedEdges : ¬foldedEdges.InjectiveOnInteriors := by
  intro h
  let x := pointOf ![0, 0, 1 / 3, 2 / 3]
    ⟨fun c => by fin_cases c <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩
  let y := pointOf ![0, 0, 2 / 3, 1 / 3]
    ⟨fun c => by fin_cases c <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩
  have he : x = y := h 0 x y (fun c => by fin_cases c <;> simp [x, y, pointOf_apply])
    (Quot.sound ⟨0, rfl, rfl, fun c => by
      fin_cases c <;> simp [x, y, pointOf_apply, foldedEdges, Equiv.swap_apply_of_ne_of_ne]⟩)
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) 2) he
  simp [x, y, pointOf_apply] at this
  norm_num at this

/-- The two ends of an edge may be glued: in `loopEdges` two corners have one image and no edge
is folded. -/
theorem injectiveOnInteriors_loopEdges :
    loopEdges.InjectiveOnInteriors ∧ loopEdges.vertex 0 0 = loopEdges.vertex 0 1 := by
  have ends : loopEdges.vertex 0 0 = loopEdges.vertex 0 1 := by
    refine Quot.sound ⟨1, ?_, rfl, fun c => ?_⟩
    · simp
    · fin_cases c <;> simp [loopEdges, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨TetrahedralGluing.eq_of_mk_eq_of_edges fun t x y a b hab hx hy he => ?_, ends⟩
  -- glued points share the weight of the corners `0, 1`, and inside one of the two edges also
  -- the weight of the single corners
  let F : (Σ _ : Fin 1, stdSimplex ℝ (Fin 4)) → ℝ × ℝ × ℝ := fun p =>
    ((p.2 : Fin 4 → ℝ) 0 + (p.2 : Fin 4 → ℝ) 1,
      if (p.2 : Fin 4 → ℝ) 0 = 0 ∨ (p.2 : Fin 4 → ℝ) 1 = 0 then 0 else (p.2 : Fin 4 → ℝ) 0,
      if (p.2 : Fin 4 → ℝ) 2 = 0 ∨ (p.2 : Fin 4 → ℝ) 3 = 0 then 0 else (p.2 : Fin 4 → ℝ) 2)
  have hF : ∀ p q, loopEdges.Glued p q → F p = F q := by
    rintro p q ⟨c, hc, -, hq⟩
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    have h3 := hq 3
    fin_cases c <;> simp [loopEdges, Equiv.swap_apply_of_ne_of_ne] at hc h0 h1 h2 h3 <;>
      simp [F, hc, h0, h1, h2, h3, add_comm]
  have he' : F ⟨t, x⟩ = F ⟨t, y⟩ := congrArg (Quot.lift F hF) he
  have sum : ∀ z : stdSimplex ℝ (Fin 4), (z : Fin 4 → ℝ) 0 + (z : Fin 4 → ℝ) 1 +
      (z : Fin 4 → ℝ) 2 + (z : Fin 4 → ℝ) 3 = 1 := fun z =>
    (Fin.sum_univ_four (z : Fin 4 → ℝ)).symm.trans z.2.2
  have sx := sum x
  have sy := sum y
  have x0 := hx 0
  have x1 := hx 1
  have x2 := hx 2
  have x3 := hx 3
  have y0 := hy 0
  have y1 := hy 1
  have y2 := hy 2
  have y3 := hy 3
  ext c
  fin_cases a <;> fin_cases b <;> simp at hab x0 x1 x2 x3 y0 y1 y2 y3 <;>
    simp [F, x0, x1, x2, x3, y0, y1, y2, y3] at he' sx sy <;>
    fin_cases c <;> simp [x0, x1, x2, x3, y0, y1, y2, y3] <;> linarith

/-- An ideal triangulation has no folded edge. -/
theorem gluing_ne_foldedEdges (T : CollapsedIdealTriangulation M) (h : T.n = 1) :
    ¬HEq T.gluing foldedEdges := by
  obtain ⟨n, g, hg, φ, hv⟩ := T
  subst h
  intro he
  exact not_injectiveOnInteriors_foldedEdges (eq_of_heq he ▸ hg)

/-- A 2–3 move neither makes nor removes folded simplices. -/
theorem injectiveOnInteriors_iff_of_move :
    ∀ {m n : ℕ} (K : TetrahedralGluing (Fin m)) (L : TetrahedralGluing (Fin n)),
      K.IsTwoThreeMove L → (K.InjectiveOnInteriors ↔ L.InjectiveOnInteriors) :=
  fun _ _ h => h.injectiveOnInteriors_iff

end CollapsedIdealTriangulation.Sanity

namespace TetrahedralGluing.Sanity

universe u

open Canon.Models.DoubledTetrahedron (doubleGluing)

/-- The doubled tetrahedron, indexed for the 2–3 move. -/
def moveSource : TetrahedralGluing (PEmpty.{1} ⊕ Fin 2) where
  partner f := (f.1.map id Fin.rev, f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- Three tetrahedra around an edge that double to the same space: the face `l` of tetrahedron `k`
meets the face `k` of tetrahedron `l`, and the faces `k` and `3` of tetrahedron `k` are glued. -/
def moveTarget : TetrahedralGluing (PEmpty.{1} ⊕ Fin 3) where
  partner
    | (.inl t, _) => t.elim
    | (.inr k, a) => if a = 3 then (.inr k, k.castSucc) else if a = k.castSucc then (.inr k, 3)
        else (.inr ⟨(a : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩, k.castSucc)
  vertexMap
    | (.inl t, _) => t.elim
    | (.inr k, a) => Equiv.swap k.castSucc (if a = k.castSucc then 3 else a)
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A 2–3 move carries the doubled tetrahedron to three tetrahedra around an edge. -/
theorem isMove23_doubled : IsMove23 moveSource moveTarget := by
  unfold IsMove23
  decide

/-- A 2–3 move in the labelled sense is one up to isomorphism. -/
theorem isTwoThreeMove_of_isMove23 {τ : Type u} {K : TetrahedralGluing (τ ⊕ Fin 2)}
    {L : TetrahedralGluing (τ ⊕ Fin 3)} (h : IsMove23 K L) : K.IsTwoThreeMove L :=
  ⟨τ, K, L, h, ⟨Equiv.refl _, fun _ => 1, fun f => by simp⟩,
    ⟨Equiv.refl _, fun _ => 1, fun f => by simp⟩⟩

/-- The doubled tetrahedron with its tetrahedra numbered admits a 2–3 move. -/
theorem isTwoThreeMove_doubleGluing : doubleGluing.IsTwoThreeMove moveTarget := by
  refine ⟨PEmpty, moveSource, moveTarget, isMove23_doubled, ⟨(Equiv.emptySum _ _).symm,
    fun _ => 1, ?_⟩, ⟨Equiv.refl _, fun _ => 1, fun f => by simp⟩⟩
  decide

/-- The three tetrahedra around an edge, numbered. -/
def moveTargetNumbered : TetrahedralGluing (Fin 3) where
  partner f := if f.2 = 3 then (f.1, f.1.castSucc) else if f.2 = f.1.castSucc then (f.1, 3)
    else (⟨(f.2 : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩, f.1.castSucc)
  vertexMap f := Equiv.swap f.1.castSucc (if f.2 = f.1.castSucc then 3 else f.2)
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Some three tetrahedra are a 2–3 move away from the doubled tetrahedron. -/
theorem exists_isTwoThreeMove_doubled :
    ∀ K : TetrahedralGluing (Fin 2), (∀ f, K.partner f = (Fin.rev f.1, f.2)) →
      (∀ f, K.vertexMap f = 1) → ∃ L : TetrahedralGluing (Fin 3), K.IsTwoThreeMove L := by
  intro K hp hv
  have hK : K = doubleGluing := by
    obtain ⟨p, v, _, _, _, _⟩ := K
    obtain rfl : p = fun f => (Fin.rev f.1, f.2) := funext hp
    obtain rfl : v = fun _ => 1 := funext hv
    rfl
  exact hK ▸ ⟨moveTargetNumbered, PEmpty, moveSource, moveTarget, isMove23_doubled,
    ⟨(Equiv.emptySum _ _).symm, fun _ => 1, by decide⟩,
    ⟨(Equiv.emptySum _ _).symm, fun _ => 1, by decide⟩⟩

/-- A 2–3 move adds one tetrahedron. -/
theorem card_of_isTwoThreeMove {n m : ℕ} {K : TetrahedralGluing (Fin n)}
    {L : TetrahedralGluing (Fin m)} (h : K.IsTwoThreeMove L) : m = n + 1 := by
  obtain ⟨τ, K₀, L₀, -, ⟨e, -⟩, ⟨e', -⟩⟩ := h
  have : Finite (τ ⊕ Fin 2) := Finite.of_equiv _ e
  have : Finite τ := Finite.of_injective (Sum.inl : τ → τ ⊕ Fin 2) Sum.inl_injective
  have h1 := Nat.card_congr e
  have h2 := Nat.card_congr e'
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_sum] at h1 h2
  omega

/-- No gluing is a 2–3 move away from itself. -/
theorem not_isTwoThreeMove_self {n : ℕ} (K : TetrahedralGluing (Fin n)) : ¬K.IsTwoThreeMove K :=
  fun h => by have := card_of_isTwoThreeMove h; omega

/-- A gluing in which no face joins two different tetrahedra admits no 2–3 move. -/
theorem not_isTwoThreeMove_of_self_glued {σ σ' : Type u} {K : TetrahedralGluing σ}
    (hK : ∀ f, (K.partner f).1 = f.1) (L : TetrahedralGluing σ') : ¬K.IsTwoThreeMove L := by
  rintro ⟨τ, K₀, L₀, ⟨h, -⟩, ⟨e, π, he⟩, -⟩
  obtain ⟨t, ht⟩ := e.surjective (.inr 0)
  have hp := (he (t, (π t).symm 3)).1
  simp only [Equiv.apply_symm_apply, ht, h, hK, Prod.mk.injEq] at hp
  exact absurd hp.1 (by simp)

/-- Two tetrahedra, each with its faces glued in pairs to itself. -/
def selfGlued : TetrahedralGluing (Fin 2) where
  partner f := (f.1, ![1, 0, 3, 2] f.2)
  vertexMap _ := Equiv.swap 0 1 * Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Two tetrahedra without a common face admit no 2–3 move, whatever the three tetrahedra. -/
theorem not_isTwoThreeMove_selfGlued (L : TetrahedralGluing (Fin 3)) :
    ¬selfGlued.IsTwoThreeMove L :=
  not_isTwoThreeMove_of_self_glued (fun _ => rfl) L

/-- A 2–3 move never leads from two tetrahedra to two. -/
theorem not_isTwoThreeMove_two_two :
    ∀ K L : TetrahedralGluing (Fin 2), ¬K.IsTwoThreeMove L :=
  fun _ _ h => absurd (card_of_isTwoThreeMove h) (by norm_num)

/-- A 2–3 move never leads from three tetrahedra to two. -/
theorem not_isTwoThreeMove_three_two :
    ∀ (K : TetrahedralGluing (Fin 3)) (L : TetrahedralGluing (Fin 2)), ¬K.IsTwoThreeMove L :=
  fun _ _ h => absurd (card_of_isTwoThreeMove h) (by norm_num)


/-- Two corners of the tetrahedra are joined when a face pairing carries one to the other. -/
def CornerRel {σ : Type u} (K : TetrahedralGluing σ) (x y : σ × Fin 4) : Prop :=
  ∃ a, a ≠ x.2 ∧ (K.partner (x.1, a)).1 = y.1 ∧ K.vertexMap (x.1, a) x.2 = y.2

/-- Joined corners give one vertex of the glued space. -/
theorem vertex_eq_of_cornerRel {σ : Type u} {K : TetrahedralGluing σ} {x y : σ × Fin 4}
    (h : CornerRel K x y) : K.vertex x.1 x.2 = K.vertex y.1 y.2 := by
  obtain ⟨a, ha, h1, h2⟩ := h
  refine Quot.sound ⟨a, Pi.single_eq_of_ne ha _, h1, fun c => ?_⟩
  show (Pi.single y.2 1 : Fin 4 → ℝ) (K.vertexMap (x.1, a) c) = (Pi.single x.2 1 : Fin 4 → ℝ) c
  rw [← h2]
  rcases eq_or_ne c x.2 with rfl | hc
  · simp
  · rw [Pi.single_eq_of_ne ((K.vertexMap _).injective.ne hc), Pi.single_eq_of_ne hc]

section Corners

variable {τ : Type u} {K : TetrahedralGluing (τ ⊕ Fin 2)} {L : TetrahedralGluing (τ ⊕ Fin 3)}

/-- The old corner at a corner of the three tetrahedra. -/
def oldCorner : (τ ⊕ Fin 3) × Fin 4 → (τ ⊕ Fin 2) × Fin 4
  | (.inl t, a) => (.inl t, a)
  | (.inr k, a) => if a = 3 then (.inr 0, 3) else if a = k.castSucc then (.inr 1, 3)
      else (.inr 0, a)

/-- A new corner at a corner of the two tetrahedra. -/
def newCorner : (τ ⊕ Fin 2) × Fin 4 → (τ ⊕ Fin 3) × Fin 4
  | (.inl t, a) => (.inl t, a)
  | (.inr i, a) => if a = 3 then (if i = 0 then (.inr 0, 3) else (.inr 0, 0))
      else (.inr ⟨((a : ℕ) + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, a)

theorem mk_shared (h : IsMove23 K L) (c : Fin 4) (hc : c ≠ 3) :
    Quot.mk (CornerRel K) (.inr 0, c) = Quot.mk _ (.inr 1, c) :=
  Quot.sound ⟨3, hc.symm, by rw [h.1], by rw [h.2.1]; rfl⟩

theorem mk_inner (h : IsMove23 K L) (k l : Fin 3) (hkl : k ≠ l) (c : Fin 4)
    (hc : c ≠ l.castSucc) :
    Quot.mk (CornerRel L) (.inr k, c) =
      Quot.mk _ (.inr l, Equiv.swap k.castSucc l.castSucc c) := by
  obtain ⟨h1, h2⟩ := h.2.2.1 k l hkl
  exact Quot.sound ⟨l.castSucc, hc.symm, by rw [h1], by rw [h2]⟩

theorem mk_oldCorner_move23Face (h : IsMove23 K L) (f : (τ ⊕ Fin 2) × Fin 4)
    (hf : f.1.isRight → f.2 ≠ 3) (c : Fin 4) (hc : c ≠ f.2) :
    Quot.mk (CornerRel K) (oldCorner ((move23Face f).1.1, (move23Face f).2 c)) =
      Quot.mk _ (f.1, c) := by
  obtain ⟨t | i, a⟩ := f
  · rfl
  · have ha : a ≠ 3 := hf rfl
    fin_cases i <;> fin_cases a <;> fin_cases c <;>
      first
        | exact absurd rfl ha
        | exact absurd rfl hc
        | rfl
        | exact mk_shared h 0 (by decide)
        | exact mk_shared h 1 (by decide)
        | exact mk_shared h 2 (by decide)

theorem mk_newCorner_move23Face (h : IsMove23 K L) (f : (τ ⊕ Fin 2) × Fin 4)
    (hf : f.1.isRight → f.2 ≠ 3) (c : Fin 4) (hc : c ≠ f.2) :
    Quot.mk (CornerRel L) (newCorner (f.1, c)) =
      Quot.mk _ ((move23Face f).1.1, (move23Face f).2 c) := by
  obtain ⟨t | i, a⟩ := f
  · rfl
  · have ha : a ≠ 3 := hf rfl
    fin_cases i <;> fin_cases a <;> fin_cases c <;>
      first
        | exact absurd rfl ha
        | exact absurd rfl hc
        | rfl
        | exact mk_inner h _ _ (by simp +decide) _ (by simp +decide)

theorem partner_not_shared (h : IsMove23 K L) (f : (τ ⊕ Fin 2) × Fin 4)
    (hf : f.1.isRight → f.2 ≠ 3) : (K.partner f).1.isRight → (K.partner f).2 ≠ 3 := by
  intro hr h3
  obtain ⟨i, hi⟩ : ∃ i, K.partner f = (.inr i, 3) := by
    rcases hp : K.partner f with ⟨t | i, a⟩
    · rw [hp] at hr; exact absurd hr (by simp)
    · rw [hp] at h3; exact ⟨i, by rw [show a = 3 from h3]⟩
  have hb := K.partner_partner f
  rw [hi] at hb
  have h0 := K.partner_partner (.inr 0, 3)
  rw [h.1] at h0
  fin_cases i
  · exact hf (by rw [← hb]; simp [h.1]) (by rw [← hb]; simp [h.1])
  · exact hf (by rw [← hb]; simp [h0]) (by rw [← hb]; simp [h0])

theorem move23Face_self (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
    (move23Face f).2 f.2 = (move23Face f).1.2 := by
  obtain ⟨t | i, b⟩ := f
  · rfl
  · have hb : b ≠ 3 := hf rfl
    fin_cases i <;> fin_cases b <;> first | exact absurd rfl hb | rfl

theorem exists_face (k : Fin 3) (a : Fin 4) :
    (∃ l : Fin 3, k ≠ l ∧ a = l.castSucc) ∨
      ∃ i : Fin 2, ∃ b : Fin 4, b ≠ 3 ∧
        (move23Face (τ := τ) (.inr i, b)).1 = (.inr k, a) := by
  fin_cases k <;> fin_cases a <;>
    first
      | exact Or.inr ⟨0, 0, by decide, rfl⟩
      | exact Or.inr ⟨0, 1, by decide, rfl⟩
      | exact Or.inr ⟨0, 2, by decide, rfl⟩
      | exact Or.inr ⟨1, 0, by decide, rfl⟩
      | exact Or.inr ⟨1, 1, by decide, rfl⟩
      | exact Or.inr ⟨1, 2, by decide, rfl⟩
      | exact Or.inl ⟨0, by decide, rfl⟩
      | exact Or.inl ⟨1, by decide, rfl⟩
      | exact Or.inl ⟨2, by decide, rfl⟩

theorem cornerRel_oldCorner (h : IsMove23 K L) {x y : (τ ⊕ Fin 3) × Fin 4}
    (hxy : CornerRel L x y) :
    Quot.mk (CornerRel K) (oldCorner x) = Quot.mk _ (oldCorner y) := by
  obtain ⟨a, ha, h1, h2⟩ := hxy
  obtain ⟨s, c⟩ := x
  obtain ⟨t, d⟩ := y
  dsimp only at ha h1 h2
  subst h1 h2
  have outer : ∀ f, (move23Face f).1 = (s, a) → (f.1.isRight → f.2 ≠ 3) →
      Quot.mk (CornerRel K) (oldCorner (s, c)) =
        Quot.mk _ (oldCorner ((L.partner (s, a)).1, L.vertexMap (s, a) c)) := by
    intro f hf hns
    obtain ⟨hp, hv⟩ := h.2.2.2 f hns
    rw [hf] at hp hv
    obtain ⟨c₀, rfl⟩ := (move23Face f).2.surjective c
    have hc₀ : c₀ ≠ f.2 := by
      rintro rfl
      exact ha (by rw [move23Face_self f hns, hf])
    have hc₁ : K.vertexMap f c₀ ≠ (K.partner f).2 := by
      rw [← K.vertexMap_self]
      exact (K.vertexMap f).injective.ne hc₀
    rw [hp, hv]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [show s = (move23Face f).1.1 by rw [hf], mk_oldCorner_move23Face h f hns _ hc₀,
      mk_oldCorner_move23Face h _ (partner_not_shared h f hns) _ hc₁]
    exact Quot.sound ⟨f.2, hc₀.symm, rfl, rfl⟩
  rcases s with s | k
  · exact outer (.inl s, a) rfl (fun h' => by simp at h')
  · rcases exists_face (τ := τ) k a with ⟨l, hkl, rfl⟩ | ⟨i, b, hb, hf⟩
    · obtain ⟨h1, h2⟩ := h.2.2.1 k l hkl
      rw [h1, h2]
      fin_cases k <;> fin_cases l <;> fin_cases c <;>
        first
          | exact absurd rfl hkl
          | exact absurd rfl ha
          | rfl
    · exact outer _ hf fun _ => hb

theorem cornerRel_newCorner (h : IsMove23 K L) {x y : (τ ⊕ Fin 2) × Fin 4}
    (hxy : CornerRel K x y) :
    Quot.mk (CornerRel L) (newCorner x) = Quot.mk _ (newCorner y) := by
  obtain ⟨a, ha, h1, h2⟩ := hxy
  obtain ⟨s, c⟩ := x
  obtain ⟨t, d⟩ := y
  dsimp only at ha h1 h2
  subst h1 h2
  by_cases hns : s.isRight → a ≠ 3
  · obtain ⟨hp, hv⟩ := h.2.2.2 (s, a) hns
    have hc₁ : K.vertexMap (s, a) c ≠ (K.partner (s, a)).2 := by
      rw [← K.vertexMap_self]
      exact (K.vertexMap _).injective.ne ha.symm
    rw [mk_newCorner_move23Face h (s, a) hns c ha.symm,
      mk_newCorner_move23Face h _ (partner_not_shared h _ hns) _ hc₁]
    refine Quot.sound ⟨(move23Face (s, a)).1.2, ?_, ?_, ?_⟩
    · rw [← move23Face_self (s, a) hns]
      exact (move23Face (s, a)).2.injective.ne ha
    · simp [hp]
    · simp [hv]
  · obtain ⟨hr, rfl⟩ : s.isRight ∧ a = 3 := by simpa using hns
    obtain ⟨i, rfl⟩ := Sum.isRight_iff.1 hr
    have h0 := K.partner_partner (.inr 0, 3)
    rw [h.1] at h0
    have h1' : K.vertexMap (.inr 1, 3) = 1 := by
      have := K.vertexMap_partner (.inr 0, 3)
      rwa [h.1, h.2.1, inv_one] at this
    fin_cases i <;> fin_cases c <;>
      first
        | exact absurd rfl ha
        | simp [h.1, h.2.1, h0, h1']; rfl

theorem mk_oldCorner_newCorner (h : IsMove23 K L) (x : (τ ⊕ Fin 2) × Fin 4) :
    Quot.mk (CornerRel K) (oldCorner (newCorner x)) = Quot.mk _ x := by
  obtain ⟨t | i, c⟩ := x
  · rfl
  · fin_cases i <;> fin_cases c <;>
      first
        | rfl
        | exact mk_shared h 0 (by decide)
        | exact mk_shared h 1 (by decide)
        | exact mk_shared h 2 (by decide)

theorem mk_newCorner_oldCorner (h : IsMove23 K L) (x : (τ ⊕ Fin 3) × Fin 4) :
    Quot.mk (CornerRel L) (newCorner (oldCorner x)) = Quot.mk _ x := by
  obtain ⟨t | k, c⟩ := x
  · rfl
  · fin_cases k <;> fin_cases c <;>
      first
        | rfl
        | exact mk_inner h _ _ (by simp +decide) _ (by simp +decide)

/-- The vertices before and after a move of labelled gluings correspond. -/
def moveCornerEquiv (h : IsMove23 K L) : Quot (CornerRel K) ≃ Quot (CornerRel L) where
  toFun := Quot.lift (fun x => Quot.mk _ (newCorner x)) fun _ _ => cornerRel_newCorner h
  invFun := Quot.lift (fun x => Quot.mk _ (oldCorner x)) fun _ _ => cornerRel_oldCorner h
  left_inv := by rintro ⟨x⟩; exact mk_oldCorner_newCorner h x
  right_inv := by rintro ⟨x⟩; exact mk_newCorner_oldCorner h x

end Corners

theorem nonempty_equiv_of_isIso {σ σ' : Type u} {K : TetrahedralGluing σ}
    {K' : TetrahedralGluing σ'} (h : K.IsIso K') :
    Nonempty (Quot (CornerRel K) ≃ Quot (CornerRel K')) := by
  obtain ⟨e, π, he⟩ := h
  refine ⟨Quot.congr (Equiv.prodShear e π) fun x y => ?_⟩
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    refine ⟨π x.1 a, (π x.1).injective.ne ha, ?_, ?_⟩
    · simp [Equiv.prodShear, (he (x.1, a)).1, h1]
    · simp [Equiv.prodShear, (he (x.1, a)).2, h2, h1]
  · rintro ⟨b, hb, h1, h2⟩
    obtain ⟨a, rfl⟩ := (π x.1).surjective b
    have ha : a ≠ x.2 := fun h' => hb (h' ▸ rfl)
    simp [Equiv.prodShear, (he (x.1, a)).1] at h1
    simp [Equiv.prodShear, (he (x.1, a)).2, h1] at h2
    exact ⟨a, ha, h1, h2⟩

/-- A 2–3 move keeps the vertices: the classes of corners before and after correspond. -/
theorem vertices_of_isTwoThreeMove :
    ∀ {σ σ' : Type} (K : TetrahedralGluing σ) (L : TetrahedralGluing σ'), K.IsTwoThreeMove L →
      Nonempty
        (Quot (fun x y : σ × Fin 4 => ∃ a, a ≠ x.2 ∧ (K.partner (x.1, a)).1 = y.1 ∧
            K.vertexMap (x.1, a) x.2 = y.2) ≃
          Quot (fun x y : σ' × Fin 4 => ∃ a, a ≠ x.2 ∧ (L.partner (x.1, a)).1 = y.1 ∧
            L.vertexMap (x.1, a) x.2 = y.2)) := by
  rintro σ σ' K L ⟨τ, K₀, L₀, h, hK, hL⟩
  obtain ⟨eK⟩ := nonempty_equiv_of_isIso hK
  obtain ⟨eL⟩ := nonempty_equiv_of_isIso hL
  exact ⟨(eK.trans (moveCornerEquiv h)).trans eL.symm⟩

end TetrahedralGluing.Sanity

namespace CollapsedIdealTriangulation.Sanity

open TruncatedDoubleFour TetrahedralGluing.Sanity in
/-- The tetrahedra need not be embedded, nor have four different vertices.  The doubled truncated
tetrahedron also has an ideal triangulation by three tetrahedra around an edge whose ends are glued,
and in each of them two faces are glued to each other. -/
theorem exists_triangulation_not_embedded :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : CollapsedIdealTriangulation M), CompactSpace M ∧ T2Space M ∧ ConnectedSpace M ∧
        T.n = 3 ∧ ∀ t, (∃ a, (T.gluing.partner (t, a)).1 = t) ∧
          ∃ a b, a ≠ b ∧ T.gluing.vertex t a = T.gluing.vertex t b := by
  have h : triangulation.gluing.IsTwoThreeMove moveTargetNumbered :=
    ⟨PEmpty, moveSource, moveTarget, isMove23_doubled,
      ⟨(Equiv.emptySum _ (Fin 2)).symm, fun _ => 1, by
        change ∀ f : Fin 2 × Fin 4, _
        decide⟩,
      ⟨(Equiv.emptySum _ _).symm, fun _ => 1, by decide⟩⟩
  obtain ⟨T, hn, e, π, he⟩ := triangulation.exists_of_twoThreeMove (.inl h)
  refine ⟨Manifold, _, _, T, inferInstance, inferInstance, inferInstance, hn, fun t => ?_⟩
  obtain ⟨hp, hv⟩ := he (t, (π t).symm 3)
  have hpart : (T.gluing.partner (t, (π t).symm 3)).1 = t :=
    e.injective (by simpa [moveTargetNumbered] using (congrArg Prod.fst hp).symm)
  refine ⟨⟨_, hpart⟩, (π t).symm (e t).castSucc, (π t).symm 3, ?_, ?_⟩
  · exact (π t).symm.injective.ne (by generalize e t = k; fin_cases k <;> decide)
  · refine vertex_eq_of_cornerRel (x := (t, _)) (y := (t, _)) ⟨(π t).symm 3, ?_, hpart, ?_⟩
    · exact (π t).symm.injective.ne (by generalize e t = k; fin_cases k <;> decide)
    · rw [hpart] at hv
      have := congrArg (fun σ : Equiv.Perm (Fin 4) => (π t).symm (σ (e t).castSucc)) hv
      simpa [moveTargetNumbered] using this.symm

section FigureEight

/-- A manifold glued from tetrahedra with all corners cut off has an ideal triangulation by the whole
tetrahedra if no edge is glued to itself backwards. -/
theorem exists_of_truncated {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (P : PartiallyIdealTriangulation M)
    (hP : ∀ a k, P.gluing.truncated a k) {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (h : P.gluing.toTetrahedralGluing.IsIso g) (hg : g.HasNoReversedEdge) :
    ∃ T : CollapsedIdealTriangulation M, T.n = n ∧ HEq T.gluing g := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph
  let c := (FurtherTheory.isHomeomorph_collapseMap P hP).homeomorph
  refine ⟨⟨n, g, NormalSurfaces.injectiveOnInteriors_of_hasNoReversedEdge hg,
    φ.symm.trans c.symm, ?_⟩, rfl, HEq.rfl⟩
  rw [← hφ, image_image]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := Quot.exists_rep (c.symm v)
    exact mem_of_eq_of_mem hx.symm ⟨x, (FurtherTheory.collapseMap_mk_mem_iff P hP x).1
      (mem_of_eq_of_mem ((congrArg c hx).trans (c.apply_symm_apply v)) hv), rfl⟩
  · rintro - ⟨x, hx, rfl⟩
    exact ⟨_, (FurtherTheory.collapseMap_mk_mem_iff P hP x).2 hx, c.symm_apply_apply (Quot.mk _ x)⟩

/-- The two edges of the figure-eight gluing have the numbers `0` and `1`, and backwards `2` and
`3`. -/
private def arrow (x : Fin 2 × Fin 4 × Fin 4) : Fin 4 :=
  ![![![0, 0, 1, 1], ![2, 0, 2, 1], ![3, 0, 0, 0], ![3, 3, 2, 0]],
    ![![0, 3, 3, 0], ![1, 0, 0, 0], ![1, 2, 0, 1], ![2, 2, 3, 0]]] x.1 x.2.1 x.2.2

private theorem hasNoReversedEdge_figureEight : FigureEightKnot.gluing.HasNoReversedEdge := by
  have hrel : ∀ t a i j, i ≠ j → a ≠ i → a ≠ j → arrow ((FigureEightKnot.gluing.partner (t, a)).1,
      FigureEightKnot.gluing.vertexMap (t, a) i, FigureEightKnot.gluing.vertexMap (t, a) j) =
      arrow (t, i, j) := by decide
  have hne : ∀ t i j, i ≠ j → arrow (t, i, j) ≠ arrow (t, j, i) := by decide
  intro t i j hij h
  have h' := congrArg (Quot.lift (fun x => if x.2.1 = x.2.2 then 0 else arrow x) (by
    rintro ⟨t, i, j⟩ - ⟨a, hi, hj, rfl⟩
    by_cases e : i = j
    · simp [e]
    · simpa [e] using (hrel t a i j e hi hj).symm)) h
  refine hne t i j hij ?_
  simpa [TetrahedralGluing.endPair, hij, hij.symm] using h'

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples TuraevViro.IdealDeveloping
open ComparisonTheorems.IdealTriangulation

private theorem subsingleton_cusp : Subsingleton figureEight.Cusp := by
  have r : ∀ f a : Fin 4, a ≠ f →
      figureEight.cuspAt true (figureEightPerm f a) = figureEight.cuspAt false a := fun f a h =>
    (Quot.sound ⟨f, rfl, h, rfl⟩).symm
  have e₁ : figureEight.cuspAt false 1 = figureEight.cuspAt false 0 :=
    (r 0 1 (by decide)).symm.trans (r 1 0 (by decide))
  have e₂ : figureEight.cuspAt false 2 = figureEight.cuspAt false 0 :=
    (r 0 2 (by decide)).symm.trans ((r 2 1 (by decide)).trans e₁)
  have e₃ : figureEight.cuspAt false 3 = figureEight.cuspAt false 0 :=
    (r 0 3 (by decide)).symm.trans (r 2 0 (by decide))
  suffices h : ∀ x, x = figureEight.cuspAt false 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  rintro ⟨b, a⟩
  cases b <;> fin_cases a
  exacts [rfl, e₁, e₂, e₃, (r 1 3 (by decide)).trans e₃, (r 0 1 (by decide)).trans e₁,
    (r 0 3 (by decide)).trans e₃, (r 0 2 (by decide)).trans e₂]

/-- **The exterior of the figure-eight knot**, glued from two tetrahedra with their corners cut off,
is a compact 3-manifold bounded by a torus.  Thurston's gluing of the two whole tetrahedra is an
ideal triangulation of it.  It has one vertex, with the torus around it, so the vertex is not
material. -/
theorem exists_triangulation_figureEight :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : CollapsedIdealTriangulation M), CompactSpace M ∧ T2Space M ∧
        T.n = 2 ∧ HEq T.gluing FigureEightKnot.gluing ∧
        Nonempty ((𝓡∂ 3).boundary M ≃ₜ AddCircle (4 : ℝ) × AddCircle (1 : ℝ)) ∧
        (BoundaryCollapse.conePoints M).ncard = 1 := by
  obtain ⟨S, G, -, hD⟩ :=
    ComplementaryLemmas.DevelopingHolonomy.isRegular_figureEight.exists_isDevelopment false fun t => by
      cases t
      exacts [⟨_, .refl⟩, ⟨_, .step .refl 0⟩]
  have := subsingleton_cusp
  obtain ⟨c, hc⟩ := exists_chartedSpace FigureEightCusp.isOrientedIdeal_figureEight.1 hD
    FigureEightCusp.isOrientedIdeal_figureEight (figureEight.cuspAt false 0)
  let M := GluedSpace figureEightSide figureEightPerm fun _ _ => True
  have hb : (𝓡∂ 3).boundary M = figureEight.truncationSurface := by
    rw [← (𝓡∂ 3).compl_interior, hc, compl_compl]
    ext x
    induction x using Quot.ind with | mk p => ?_
    exact (mk_mem_iUnion_cuspTorus_iff (T := figureEight) (fun _ _ => trivial) p.1 p.2).trans
      (FigureEightTorus.toSpace_mem_iff p).symm
  obtain ⟨e, he⟩ : ∃ e : M ≃ₜ (toTruncatedGluing figureEight).Glued,
      ∀ p, e (Quot.mk _ p) = Quot.mk _ p :=
    exists_homeomorph_glued (toTruncatedGluing figureEight) figureEight.side figureEight.perm
      (show ∀ f, figureEight.side ((figureEight.side.symm (figureEight.side (f, false))).1, _) = _ by
        decide)
      fun f => by fin_cases f <;> rfl
  have hi : (toTruncatedGluing figureEight).toTetrahedralGluing.IsIso FigureEightKnot.gluing := by
    refine ⟨finTwoEquiv.symm, fun t : Bool => if t then Equiv.swap 1 2 else Equiv.swap 2 3, ?_⟩
    change ∀ f : Bool × Fin 4, _
    decide
  obtain ⟨T, hn, hT⟩ := exists_of_truncated (g := FigureEightKnot.gluing)
    { gluing := toTruncatedGluing figureEight
      homeo := e.symm
      image_truncationTriangles := by
        rw [hb]
        refine Subset.antisymm ?_ fun x => ?_
        · rintro - ⟨q, ⟨k, -, hk⟩, rfl⟩
          exact mem_of_eq_of_mem (e.symm_apply_eq.2 (he q).symm)
            ((FigureEightTorus.toSpace_mem_iff q).2 ⟨k, hk⟩)
        · induction x using Quot.ind with | mk p => ?_
          intro hp
          obtain ⟨a, ha⟩ := (FigureEightTorus.toSpace_mem_iff p).1 hp
          exact ⟨p, ⟨a, trivial, ha⟩, e.symm_apply_eq.2 (he p).symm⟩ }
    (fun _ _ => trivial) hi hasNoReversedEdge_figureEight
  let e' := (Homeomorph.setCongr hb).trans FigureEightTorus.torusHomeo
  refine ⟨M, _, c, T, FigureEightTorus.compactSpace, SpineCalculus.t2Space figureEight, hn, hT, ⟨e'⟩,
    ?_⟩
  have hcon : IsConnected ((𝓡∂ 3).boundary M) :=
    isConnected_iff_connectedSpace.2 (e'.symm.surjective.connectedSpace e'.symm.continuous)
  obtain ⟨x, hx⟩ := hcon.nonempty
  refine ncard_eq_one.2 ⟨Quot.mk _ x, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨x, hx, rfl⟩)⟩
  rintro - ⟨y, hy, rfl⟩
  exact (Quot.sound ⟨hx, hcon.isPreconnected.subset_connectedComponentIn hx Subset.rfl hy⟩).symm

end FigureEight

/-- The interior of the manifold is the glued space without its vertices. -/
private def interiorHomeo {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {n : ℕ} (g : TetrahedralGluing (Fin n)) (e : g.space ≃ₜ BoundaryCollapse M)
    (he : e '' g.idealVertices = BoundaryCollapse.conePoints M) :
    ↥(g.idealVerticesᶜ) ≃ₜ (𝓡∂ 3).interior M :=
  (g.vertexComplementHomeo e he.ge).trans (Homeomorph.setCongr (sdiff_eq_left.2 <| by
    rw [← (𝓡∂ 3).compl_boundary]
    exact disjoint_left.2 fun x hx hxv => hx (BoundaryCollapse.Sanity.mk_mem_conePoints_iff.1
      (he.subset ⟨_, hxv, e.apply_symm_apply _⟩))))

/-- **The gluing determines the interior**: manifolds with ideal triangulations by one gluing have
homeomorphic interiors. -/
theorem nonempty_interior_homeomorph {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] (T : CollapsedIdealTriangulation M)
    (T' : CollapsedIdealTriangulation N) (hn : T.n = T'.n) (h : HEq T.gluing T'.gluing) :
    Nonempty ((𝓡∂ 3).interior M ≃ₜ (𝓡∂ 3).interior N) := by
  obtain ⟨n, g, hg, e, he⟩ := T
  obtain ⟨n', g', hg', e', he'⟩ := T'
  obtain rfl : n = n' := hn
  obtain rfl := eq_of_heq h
  exact ⟨(interiorHomeo g e he).symm.trans (interiorHomeo g e' he')⟩

end CollapsedIdealTriangulation.Sanity

end
