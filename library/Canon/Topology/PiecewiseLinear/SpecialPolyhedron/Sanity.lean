import Canon.Lemmas.Topology.SpineModels.PlanarPoint
import Canon.Lemmas.Topology.SpineModels.SquareChart
import Canon.Lemmas.Topology.SpineModels.ThreeDiscs
import Canon.Models.SuspendedTetrahedronGraph
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron
import Canon.Topology.ThreeManifold.Shadow.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for simple and special polyhedra

The suspended edge graph of a tetrahedron is special, with two vertices, four edges and six
regions; the 2-sphere is simple and not special, as its region is no disc, and neither are three
discs with one boundary circle, as the circle is no interval; the empty space, a point and a line
are not simple.  A point has at most one kind, the kinds are invariant under homeomorphisms, and
they are the kinds given by charts into the unbounded cones used for shadows of 4-manifolds.
-/

noncomputable section

open Set Topology Function SpineModel SpinePointKinds SpineWitness

namespace SpecialPolyhedron.Sanity

variable {X : Type*} [TopologicalSpace X]

/-- The suspended edge graph of a tetrahedron is a special polyhedron. -/
theorem isSpecialPolyhedron_suspension : IsSpecialPolyhedron SuspendedTetrahedronGraph.space :=
  SuspendedTetrahedronGraph.isSpecialPolyhedron

/-- The suspended edge graph has exactly two vertices, the poles. -/
theorem spineVertices_suspension :
    spineVertices SuspendedTetrahedronGraph.space =
      {SuspendedTetrahedronGraph.north, SuspendedTetrahedronGraph.south} ∧
      (spineVertices SuspendedTetrahedronGraph.space).Nontrivial :=
  ⟨SuspendedTetrahedronGraph.spineVertices_eq, SuspendedTetrahedronGraph.spineVertices_nontrivial⟩

/-- The singular set of the suspended edge graph is the suspension of the four corners. -/
theorem spineSingularSet_suspension (p : SuspendedTetrahedronGraph.space) :
    p ∈ spineSingularSet SuspendedTetrahedronGraph.space ↔
      ∃ i, p.1.1 = ‖p.1.1‖ • tetrahedronCorner i :=
  SuspendedTetrahedronGraph.mem_spineSingularSet_iff p

/-- In the cone over the edges of a tetrahedron the apex is the only vertex. -/
theorem spineVertices_cone (x : TetrahedralCone.space) :
    x ∈ spineVertices TetrahedralCone.space ↔ (x : Fin 3 → ℝ) = 0 :=
  TetrahedralCone.mem_spineVertices_iff x

/-- In the cone over the edges of a tetrahedron the singular set is the union of the rays through
the corners. -/
theorem spineSingularSet_cone (x : TetrahedralCone.space) :
    x ∈ spineSingularSet TetrahedralCone.space ↔
      ∃ a : ℝ, ∃ _ : 0 ≤ a, ∃ i, (x : Fin 3 → ℝ) = a • tetrahedronCorner i := by
  rw [TetrahedralCone.mem_spineSingularSet_iff]
  constructor
  · rintro ⟨a, ha, i, rfl⟩; exact ⟨a, ha, i, rfl⟩
  · rintro ⟨a, ha, i, h⟩; exact ⟨a, ha, i, Subtype.ext h⟩

/-- A point of the disc kind is not in the singular set. -/
theorem not_mem_spineSingularSet [T2Space X] {x : X} (h : IsSpinePointOfKind X disc x) :
    x ∉ spineSingularSet X :=
  fun hx => hx.elim (fun h' => not_disc_of_tripleLine h' h) fun h' => not_disc_of_vertexCone h' h

/-- A vertex is no point of a triple line. -/
theorem not_tripleLine_of_mem_spineVertices [T2Space X] {x : X} (h : x ∈ spineVertices X) :
    ¬IsSpinePointOfKind X tripleLine x ∧ x ∈ spineSingularSet X :=
  ⟨not_tripleLine_of_vertexCone h, Or.inr h⟩

/-- In a simple polyhedron the points off the singular set are exactly those of the disc kind. -/
theorem compl_spineSingularSet (h : IsSimpleSpine X) :
    (spineSingularSet X)ᶜ = {x | IsSpinePointOfKind X disc x} := by
  have := h.2.2.1
  ext x
  refine ⟨fun hx => (h.2.2.2 x).resolve_right hx, not_mem_spineSingularSet⟩

/-- The disc model is the plane cut off by the unit box. -/
theorem disc_eq : disc = {x : Fin 3 → ℝ | x 2 = 0} ∩ Metric.closedBall 0 1 := by
  ext x
  simp only [disc, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, Fin.forall_fin_succ,
    Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨h, h0, h1⟩ => ⟨h, h0, h1, by rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl, h]; simp⟩,
    fun ⟨h, h0, h1, _⟩ => ⟨h, h0, h1⟩⟩

/-- The centre of a cone has the kind of its model. -/
theorem kind_centre {m C : Set (Fin 3 → ℝ)} (hm : IsConeModel m)
    (h : m = C ∩ Metric.closedBall 0 1) {c : C} (hc : (c : Fin 3 → ℝ) = 0) :
    IsSpinePointOfKind C m c := by
  refine kind_of_map hm (fun y => ⟨y.1, (h.subset y.2).1⟩) (by fun_prop)
    (fun y y' e => Subtype.ext (congrArg (fun z : C => z.1) e)) (Subtype.ext hc.symm) ?_
  refine Filter.mem_of_superset ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
    (show (c : Fin 3 → ℝ) ∈ Metric.ball (0 : Fin 3 → ℝ) 1 by simp [hc])) fun z hz => ?_
  exact ⟨⟨z.1, h.symm.subset ⟨z.2, Metric.ball_subset_closedBall hz⟩⟩, rfl⟩

/-- A chart reflects the kinds of points. -/
theorem kind_of_chart [T2Space X] {H : Type*} [TopologicalSpace H] [T2Space H]
    {m : Set (Fin 3 → ℝ)} (hm : IsConeModel m) (e : OpenPartialHomeomorph X H) {x : X}
    (hx : x ∈ e.source) (hk : IsSpinePointOfKind H m (e x)) : IsSpinePointOfKind X m x := by
  have hg : IsOpenEmbedding fun z : e.target => e.symm z := e.symm.isOpenEmbedding_restrict
  have := (kind_openEmbedding_iff hg hm ⟨e x, e.map_source hx⟩).2
    ((kind_openEmbedding_iff e.open_target.isOpenEmbedding_subtypeVal hm _).1 hk)
  rwa [show e.symm (⟨e x, e.map_source hx⟩ : e.target).1 = x from e.left_inv hx] at this

/-- A point has the kind of a model exactly when a chart into the cone behind it sends the point
to the centre. -/
theorem kind_iff_exists_chart [T2Space X] {m C : Set (Fin 3 → ℝ)} (hm : IsConeModel m)
    (h : m = C ∩ Metric.closedBall 0 1) (x : X) :
    IsSpinePointOfKind X m x ↔
      ∃ e : OpenPartialHomeomorph X C, x ∈ e.source ∧ (e x : Fin 3 → ℝ) = 0 := by
  constructor
  · intro hk
    obtain ⟨O, g, c, hO, hg, hc, rfl⟩ := exists_local hm h hk
    have : Nonempty O := ⟨c⟩
    refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans
      (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), by simp, ?_⟩
    simpa [OpenPartialHomeomorph.coe_trans] using
      (congrArg (fun z : O => (z.1 : Fin 3 → ℝ))
        ((hg.toOpenPartialHomeomorph g).left_inv (show c ∈ _ by simp))).trans hc
  · rintro ⟨e, hx, h0⟩
    exact kind_of_chart hm e hx (kind_centre hm h h0)

/-- The three kinds of points are those given by the charts of simple polyhedra in the theory of
shadows. -/
theorem kinds_eq_pointsOf {X : Type} [TopologicalSpace X] [T2Space X] :
    {x : X | IsSpinePointOfKind X disc x} = SimplePolyhedron.pointsOf X .plane ∧
      {x : X | IsSpinePointOfKind X tripleLine x} = SimplePolyhedron.pointsOf X .edge ∧
      spineVertices X = SimplePolyhedron.pointsOf X .vertex := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x
  · refine (kind_iff_exists_chart isConeModel_disc ?_ x).trans Iff.rfl
    rw [disc_eq]
    congr 1
    ext y
    simp only [SimplePolyhedron.LocalModel.carrier, SimplePolyhedron.sheet,
      SimplePolyhedron.wing, mem_union, mem_ofPred_eq]
    constructor
    · intro hy
      rcases le_total 0 (y 1) with hs | hs
      · exact Or.inl ⟨y 0, mem_univ _, y 1, hs, funext fun l => by fin_cases l <;> simp [hy]⟩
      · exact Or.inr ⟨y 0, mem_univ _, -y 1, neg_nonneg.2 hs,
          funext fun l => by fin_cases l <;> simp [hy]⟩
    · rintro (⟨t, -, s, -, rfl⟩ | ⟨t, -, s, -, rfl⟩) <;> simp
  · refine (kind_iff_exists_chart TetrahedralCone.isConeModel_tripleLine ?_ x).trans Iff.rfl
    rw [TetrahedralCone.tripleLine_eq]
    congr 1
    ext y
    simp only [TetrahedralCone.tripleSpace, SimplePolyhedron.LocalModel.carrier,
      SimplePolyhedron.sheet, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨t, k, s, hs, h⟩ => ⟨k, t, mem_univ _, s, hs, h⟩,
      fun ⟨k, t, _, s, hs, h⟩ => ⟨t, k, s, hs, h⟩⟩
  · refine (kind_iff_exists_chart TetrahedralCone.isConeModel_vertexCone ?_ x).trans Iff.rfl
    rw [TetrahedralCone.vertexCone_eq]
    congr 1
    ext y
    simp only [TetrahedralCone.space, SimplePolyhedron.LocalModel.carrier, mem_iUnion,
      mem_ofPred_eq]
    exact ⟨fun ⟨i, j, hij, a, b, ha, hb, h⟩ => ⟨i, j, hij, a, b, ha, hb, h⟩,
      fun ⟨i, j, hij, a, b, ha, hb, h⟩ => ⟨i, j, hij, a, b, ha, hb, h⟩⟩

/-- A simple polyhedron is a simple polyhedron in the sense of the theory of shadows. -/
theorem isSimplePolyhedron_of_isSimpleSpine {X : Type} [TopologicalSpace X]
    (h : IsSimpleSpine X) : SimplePolyhedron.IsSimplePolyhedron X := by
  have := h.2.2.1
  obtain ⟨hp, he, hv⟩ := kinds_eq_pointsOf (X := X)
  refine ⟨h.2.2.1, h.2.1, fun x => ?_⟩
  rcases h.2.2.2 x with hx | hx | hx
  · exact ⟨.plane, hp.subset hx⟩
  · exact ⟨.edge, he.subset hx⟩
  · exact ⟨.vertex, hv.subset hx⟩

/-- Homeomorphisms keep vertices and singular sets. -/
theorem mem_strata_homeomorph [T2Space X] {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X) (y : Y) :
    (e y ∈ spineVertices X ↔ y ∈ spineVertices Y) ∧
      (e y ∈ spineSingularSet X ↔ y ∈ spineSingularSet Y) := by
  refine ⟨kind_openEmbedding_iff e.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone y, ?_⟩
  simp only [spineSingularSet, mem_ofPred_eq,
    kind_openEmbedding_iff e.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone,
    kind_openEmbedding_iff e.isOpenEmbedding TetrahedralCone.isConeModel_tripleLine]

/-- Each model has two points. -/
theorem exists_ne_zero : (∃ y ∈ disc, y ≠ 0) ∧ (∃ y ∈ tripleLine, y ≠ 0) ∧
    ∃ y ∈ vertexCone, y ≠ 0 := by
  refine ⟨⟨![1, 0, 0], by simp [disc], by simp⟩,
    ⟨![1, 0, 0], ⟨1, 0, 0, by simp⟩, by simp⟩, ⟨tetrahedronCorner 0, ?_, ?_⟩⟩
  · simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (by simp)⟩
  · intro h
    simpa [tetrahedronCorner] using congrFun h 0

/-- A triple line that closes up into a circle without vertices is excluded, whatever the regions
are: its component of the singular set is no open 1-cell. -/
theorem not_special_of_singular_circle {X : Type*} [TopologicalSpace X] {x : X}
    (hx : x ∈ spineSingularSet X \ spineVertices X)
    (e : connectedComponentIn (spineSingularSet X \ spineVertices X) x ≃ₜ Circle) :
    ¬IsSpecialPolyhedron X := fun h => by
  obtain ⟨g⟩ := h.2.2 x hx
  have : CompactSpace ℝ := (e.symm.trans g).compactSpace
  exact noncompact_univ ℝ isCompact_univ

/-- A single point is not a simple polyhedron. -/
theorem not_isSimpleSpine_punit : ¬IsSimpleSpine PUnit := by
  intro h
  obtain ⟨hd, ht, hv⟩ := exists_ne_zero
  have key : ∀ {m : Set (Fin 3 → ℝ)} (x : PUnit), (∃ y ∈ m, y ≠ 0) →
      ¬IsSpinePointOfKind PUnit m x := by
    rintro m x ⟨y, hy, hy0⟩ ⟨N, -, -, e, hx, h0⟩
    exact hy0 (by
      have := congrArg (fun z => (e z : Fin 3 → ℝ))
        (Subsingleton.elim (e.symm ⟨y, hy⟩) ⟨x, hx⟩)
      simpa [h0] using this)
  exact (h.2.2.2 PUnit.unit).elim (key _ hd) fun h' => h'.elim (key _ ht) (key _ hv)

/-- The line is not a simple polyhedron: it is not compact. -/
theorem not_isSimpleSpine_real : ¬IsSimpleSpine ℝ := fun h =>
  haveI := h.2.1
  noncompact_univ ℝ isCompact_univ

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every point of the plane is a point of the disc kind. -/
theorem disc_plane (u : Plane) : IsSpinePointOfKind Plane disc u := by
  let L : Plane → Fin 2 → ℝ := fun z => ![z 0 - u 0, z 1 - u 1]
  have hLc : Continuous L := continuous_pi fun i => by fin_cases i <;> simp [L] <;> fun_prop
  refine kind_of_map isConeModel_disc
    (fun y => u + WithLp.toLp 2 ![y.1 0, y.1 1]) ?_ (fun y y' h => ?_) ?_ ?_
  · refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_subtype_val : Continuous fun y : disc => y.1 0)
    · exact ((continuous_apply 1).comp continuous_subtype_val : Continuous fun y : disc => y.1 1)
  · have h' := WithLp.toLp_injective 2 (add_left_cancel h)
    refine Subtype.ext (funext fun l => ?_)
    fin_cases l
    · exact congrFun h' 0
    · exact congrFun h' 1
    · exact y.2.1.trans y'.2.1.symm
  · have : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by simp
    simp [this]
  · refine Filter.mem_of_superset ((Metric.isOpen_ball.preimage hLc).mem_nhds
      (show L u ∈ Metric.ball (0 : Fin 2 → ℝ) 1 by
        rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
        intro l
        fin_cases l <;> simp [L])) fun z hz => ?_
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hz
    have h0 := hz 0
    have h1 := hz 1
    simp only [L, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine ⟨⟨![z 0 - u 0, z 1 - u 1, 0], rfl, h0.le, h1.le⟩, ?_⟩
    ext l
    fin_cases l <;> simp

/-- A closed surface is a simple polyhedron without singular points. -/
theorem isSimpleSpine_surface [T2Space X] [CompactSpace X] [ChartedSpace Plane X] [Nonempty X] :
    IsSimpleSpine X ∧ spineSingularSet X = ∅ := by
  have key : ∀ x : X, IsSpinePointOfKind X disc x := fun x =>
    kind_of_chart isConeModel_disc _ (mem_chart_source Plane x) (disc_plane _)
  exact ⟨⟨inferInstance, inferInstance, inferInstance, fun x => Or.inl (key x)⟩,
    eq_empty_of_forall_notMem fun x => not_mem_spineSingularSet (key x)⟩

/-- The 2-sphere is simple and not special: its one region is not a disc. -/
theorem sphere_not_special :
    IsSimpleSpine (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬IsSpecialPolyhedron (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨h, h0⟩ := isSimpleSpine_surface (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine ⟨h, fun hs => ?_⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨e⟩ := hs.2.1 x (by simp [h0])
  rw [h0, compl_empty] at e
  have hc : CompactSpace (connectedComponentIn univ x) := by
    rw [connectedComponentIn_univ]
    exact isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have := e.compactSpace
  exact noncompact_univ Plane isCompact_univ

/-- The plane is not a simple polyhedron, as it is not compact. -/
theorem not_isSimpleSpine_plane : ¬ IsSimpleSpine (ℝ × ℝ) := fun h => by
  have := h.2.1
  have hb := (isCompact_univ (X := ℝ × ℝ)).image continuous_fst
  rw [image_univ, Function.Surjective.range_eq fun a => ⟨(a, 0), rfl⟩] at hb
  exact noncompact_univ ℝ hb

/-- A point of the boundary of the closed square is not of the disc kind. -/
theorem not_kind_disc_boundary :
    ∀ y : disc, (y : Fin 3 → ℝ) = ![1, 0, 0] → ¬IsSpinePointOfKind disc disc y := by
  intro y hyd hd
  obtain ⟨N, -, -, k, hyN, k0⟩ := hd
  let S : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1
  let a : ℝ × ℝ → disc := fun p => if hp : p ∈ S then ⟨![p.1, p.2, 0], rfl,
    by simpa using abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩,
    by simpa using abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩⟩ else k ⟨y, hyN⟩
  have hav : ∀ p ∈ S, (a p : Fin 3 → ℝ) = ![p.1, p.2, 0] := fun p hp => by simp [a, hp]
  let f : ℝ × ℝ → ℝ × ℝ := fun p =>
    (((k.symm (a p) : N) : disc).1 0, ((k.symm (a p) : N) : disc).1 1)
  have hopen : IsOpen (f '' S) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_
    · have ha : ContinuousOn a S := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact ContinuousOn.congr (by fun_prop) hav
      have hcoord : ∀ i : Fin 3, Continuous fun z : disc => (z : Fin 3 → ℝ) i := fun i =>
        (continuous_apply i).comp continuous_subtype_val
      exact ((hcoord 0).prodMk (hcoord 1)).comp_continuousOn
        ((continuous_subtype_val.comp k.symm.continuous).comp_continuousOn ha)
    · intro p hp q hq hpq
      simp only [f, Prod.mk.injEq] at hpq
      have he : k.symm (a p) = k.symm (a q) := by
        refine Subtype.ext (Subtype.ext (funext fun i => ?_))
        fin_cases i
        · exact hpq.1
        · exact hpq.2
        · exact (k.symm (a p)).1.2.1.trans (k.symm (a q)).1.2.1.symm
      have he' := congrArg Subtype.val (k.symm.injective he)
      rw [hav p hp, hav q hq] at he'
      exact Prod.ext (congrFun he' 0) (congrFun he' 1)
  have h0 : f 0 = (1, 0) := by
    have ha0 : a 0 = k ⟨y, hyN⟩ := by
      refine Subtype.ext ?_
      rw [k0, hav 0 ⟨by simp, by simp⟩]
      ext i
      fin_cases i <;> simp
    simp [f, ha0, hyd]
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), ((r, 0) : ℝ × ℝ) ∈ f '' S ∧ 1 < r :=
    Filter.Eventually.and (nhdsWithin_le_nhds ((by fun_prop : Continuous fun r : ℝ =>
      ((r, 0) : ℝ × ℝ)).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds ⟨0, ⟨by simp, by simp⟩, h0⟩))) self_mem_nhdsWithin
  obtain ⟨r, ⟨p, hp, hpr⟩, hr⟩ := hev.exists
  have hb := (abs_le.mp ((k.symm (a p) : N) : disc).2.2.1).2
  have := congrArg Prod.fst hpr
  simp only [f] at this
  linarith

/-- The torus is a simple polyhedron. -/
theorem isSimpleSpine_torus : IsSimpleSpine (Circle × Circle) :=
  ⟨inferInstance, inferInstance, inferInstance, fun p => .inl (exists_square_nhds_torus p)⟩

/-- The torus has no singular points. -/
theorem spineSingularSet_torus : spineSingularSet (Circle × Circle) = ∅ :=
  eq_empty_of_forall_notMem fun p => not_mem_spineSingularSet (exists_square_nhds_torus p)

/-- The torus is not special: its only region is not a disc. -/
theorem not_isSpecialPolyhedron_torus : ¬ IsSpecialPolyhedron (Circle × Circle) := by
  intro h
  obtain ⟨e⟩ := h.2.1 1 (by rw [spineSingularSet_torus]; exact notMem_empty _)
  rw [spineSingularSet_torus, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ] at e
  exact not_compactSpace_iff.mpr inferInstance
    ((Homeomorph.Set.univ (Circle × Circle)).symm.trans e).compactSpace

/-- The centre belongs to the square. -/
theorem zero_mem_disc : (0 : Fin 3 → ℝ) ∈ disc := by
  simp [disc]

/-- The square lies in the plane of the first two coordinates and holds their unit points. -/
theorem unit_mem_disc : (![1, 0, 0] : Fin 3 → ℝ) ∈ disc ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ disc ∧
    (![0, 0, 1] : Fin 3 → ℝ) ∉ disc := by
  simp [disc]

/-- The centre belongs to the triple line, and each point of it is at most one from the centre in
the first coordinate. -/
theorem zero_mem_tripleLine : (0 : Fin 3 → ℝ) ∈ tripleLine ∧ ∀ x ∈ tripleLine, |x 0| ≤ 1 :=
  ⟨⟨0, 0, 0, by simp⟩, fun x ⟨t, k, s, ht, _, _, hx⟩ => by
    subst hx
    fin_cases k <;> simpa [wingEnd] using ht⟩

/-- The centre of the three half squares is singular and no vertex. -/
theorem mem_spineSingularSet_diff_tripleLine :
    ∀ x : tripleLine, (x : Fin 3 → ℝ) = 0 →
      x ∈ spineSingularSet tripleLine \ spineVertices tripleLine := fun x hx =>
  have h : IsSpinePointOfKind tripleLine tripleLine x :=
    ⟨univ, Filter.univ_mem, isClosed_univ, Homeomorph.Set.univ tripleLine, mem_univ _, hx⟩
  ⟨.inl h, fun hv => (not_tripleLine_of_mem_spineVertices hv).1 h⟩

/-- Three discs with one boundary circle are a simple polyhedron.  Its singular set is the circle,
and it has no vertices. -/
theorem isSimpleSpine_threeDiscs : IsSimpleSpine ThreeDiscs.space ∧
    spineSingularSet ThreeDiscs.space = {p | p.1.2 = 0} ∧ spineVertices ThreeDiscs.space = ∅ := by
  have hl {p : ThreeDiscs.space} (h : p.1.2 = 0) : IsSpinePointOfKind _ tripleLine p :=
    ThreeDiscs.exists_tripleSquares h
  have hd {p : ThreeDiscs.space} (h : p.1.2 ≠ 0) : IsSpinePointOfKind _ disc p :=
    ThreeDiscs.exists_square h
  refine ⟨⟨ThreeDiscs.circle.2.2.to_type, inferInstance, inferInstance, fun p => ?_⟩,
    Set.ext fun p => ⟨fun hp => ?_, fun hp => .inl (hl hp)⟩,
    eq_empty_of_forall_notMem fun p hp => ?_⟩
  · exact (em (p.1.2 = 0)).elim (fun h => .inr (.inl (hl h))) fun h => .inl (hd h)
  · exact by_contra fun h => not_mem_spineSingularSet (hd h) hp
  · exact (not_tripleLine_of_mem_spineVertices hp).1
      (hl (by_contra fun h => not_mem_spineSingularSet (hd h) (.inr hp)))

/-- Three discs with one boundary circle are not special.  The regions are open discs, and the
singular set without the vertices is a circle and no interval. -/
theorem not_isSpecialPolyhedron_threeDiscs : ¬ IsSpecialPolyhedron ThreeDiscs.space := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, hs, hv⟩ := isSimpleSpine_threeDiscs
  obtain ⟨hc, hk, p, hp⟩ := ThreeDiscs.circle
  rw [hs, hv, sdiff_empty] at h
  obtain ⟨e⟩ := h p hp
  rw [hc.connectedComponentIn hp] at e
  have := isCompact_iff_compactSpace.1 hk
  have := e.compactSpace
  exact noncompact_univ ℝ isCompact_univ

/-- The empty space is neither simple nor special: polyhedra are 2-dimensional. -/
theorem not_isSimpleSpine_empty : ¬ IsSimpleSpine PEmpty ∧ ¬ IsSpecialPolyhedron PEmpty :=
  ⟨fun h => h.1.elim (fun x => x.elim), fun h => h.1.1.elim (fun x => x.elim)⟩

end SpecialPolyhedron.Sanity

end
