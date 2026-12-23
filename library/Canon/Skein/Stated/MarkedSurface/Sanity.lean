import Canon.Skein.Stated.MarkedSurface
import Canon.Manifold.PuncturedSurface
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Topology.ManifoldGraph.OrientationAgreement
import Canon.Lemmas.Skein.Stated.CornerBlowUp
import Canon.Lemmas.Skein.Stated.EdgeReverse
import Canon.Lemmas.Skein.Stated.DiscFusion
import Canon.Lemmas.Skein.Stated.GluedBigons
import Canon.Models.CornerBlowUpMirror
import Canon.Skein.Stated.MarkedSurfaceSum.Sanity

/-!
# Tests for punctured surfaces

A closed surface is a punctured surface with any finite set of punctures, the empty one included.
A curve is not one, and a square needs a puncture on its
boundary. Together with an orientation, a punctured surface is the same thing as an oriented
punctured surface `Manifold.PuncturedSurface`.

A closed surface without punctures is associated to itself by the identity; a puncture in the
interior has to be blown up, and the punctures are the images of the boundary off the marked arcs.
A disc with one puncture on its boundary is associated to a disc with one edge, by contracting the
unmarked arc; the contraction composed with a mirror image reverses the orientation and is no
blow-up, and a disc whose edge runs backwards is associated to no punctured disc.

The bottom line of the cube runs from left to right. An oriented square with one edge on its
bottom side is positively marked when the edge runs from left to right and not when it runs from
right to left; the orientation clause is empty when there are no edges and passes to fewer edges.
Two discs with one edge each fuse to a disc with one edge.
-/

namespace PuncturedSurface.Sanity

open Set Module Manifold
open scoped Manifold ContDiff

/-- The two-sphere. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere with an arbitrary finite set of punctures, possibly empty, is a punctured surface. -/
theorem exists_sphere (P : Finset Sphere) :
    ∃ S : _root_.PuncturedSurface (𝓡 2) Sphere, S.punctures = P :=
  ⟨⟨P, fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
    finrank_euclideanSpace_fin, inferInstance, inferInstance⟩, rfl⟩

/-- The closed sphere without punctures is a punctured surface. -/
theorem exists_unpunctured : ∃ S : _root_.PuncturedSurface (𝓡 2) Sphere, S.punctures = ∅ :=
  exists_sphere ∅

/-- A curve is no punctured surface. -/
theorem isEmpty_interval : IsEmpty (_root_.PuncturedSurface (𝓡∂ 1) (Icc (0 : ℝ) 1)) :=
  ⟨fun S => by simpa using S.finrank_eq⟩

/-- On a square every punctured surface has a puncture on the boundary. -/
theorem exists_mem_boundary_square
    (S : _root_.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ∃ p ∈ S.punctures, p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  have h0 : ((⊥, ⊥) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ∈
      ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    exact Or.inl ⟨mem_univ _, Or.inl rfl⟩
  obtain ⟨p, hp, hpc⟩ := S.meets_boundary _ h0
  exact ⟨p, hp, connectedComponentIn_subset _ _ hpc⟩

/-- A square without punctures, or with inner punctures only, is no punctured surface. -/
theorem not_exists_square_inner :
    ¬ ∃ S : _root_.PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      ∀ p ∈ S.punctures, p ∉ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  rintro ⟨S, hS⟩
  obtain ⟨p, hp, hb⟩ := exists_mem_boundary_square S
  exact hS p hp hb

/-- Punctured surfaces with an orientation are exactly oriented punctured surfaces. -/
theorem exists_oriented_equiv {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I 1 F] [CompactSpace F] [T2Space F] :
    ∃ e : Manifold.PuncturedSurface I F ≃ _root_.PuncturedSurface I F × Manifold.Orientation I F,
      ∀ X, (e X).1.punctures = X.punctures ∧ (e X).2 = X.orientation :=
  ⟨{ toFun := fun X => (⟨X.punctures, X.exists_mem_connectedComponentIn, X.finrank_eq,
        inferInstance, inferInstance⟩, X.orientation)
     invFun := fun p => ⟨p.1.finrank_eq, p.2, p.1.punctures, p.1.meets_boundary⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩

section BlowUp

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F] [Fact (finrank ℝ E = 2)]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type} [TopologicalSpace F']
  [ChartedSpace H' F'] [IsManifold 𝓝' ∞ F'] [SecondCountableTopology F']
  [Fact (finrank ℝ E' = 2)] {P : _root_.PuncturedSurface 𝓝 F} {S : ArcMarkedSurface 𝓝' F'}
  {π : C(F', F)} {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
  {o' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}

/-- A closed oriented surface without punctures is associated to itself by the identity. -/
theorem isBlowUp_id [BoundarylessManifold 𝓝 F] (P : _root_.PuncturedSurface 𝓝 F)
    (hP : P.punctures = ∅) (S : ArcMarkedSurface 𝓝 F)
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) :
    P.IsBlowUp S (ContinuousMap.id F) o o := by
  refine ⟨⟨fun a => ?_, Function.surjective_id⟩, ?_, by simp [hP], Function.injective_id.injOn, ?_,
    fun β hβ _ => ⟨β, hβ, ?_⟩⟩
  · simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using S.edge_mem a 0
  · simp [hP, ModelWithCorners.Boundaryless.boundary_eq_empty]
  · have := P.t2Space
    exact P.punctures.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val
  · rw [show ((ContinuousMap.id F).prodMap (ContinuousMap.id _)).comp β = β from
      ContinuousMap.ext fun _ => rfl]
    exact SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts o hβ)

/-- A point goes to a puncture exactly when it lies in the closure of the boundary off the marked
arcs. -/
theorem map_mem_punctures_iff (h : P.IsBlowUp S π o o') (x : F') :
    π x ∈ P.punctures ↔ x ∈ closure (𝓝'.boundary F' \ ⋃ a, range (S.edge a)) := by
  rw [← h.2.1]
  rfl

/-- A boundary point off the marked arcs is sent to a puncture. -/
theorem map_mem_punctures (h : P.IsBlowUp S π o o') {x : F'} (hx : x ∈ 𝓝'.boundary F')
    (ha : ∀ a, x ∉ range (S.edge a)) : π x ∈ P.punctures :=
  (map_mem_punctures_iff h x).2 (subset_closure ⟨hx, by simpa [mem_iUnion] using ha⟩)

/-- When the marked arcs cover the boundary, as on a closed surface, there is no puncture: each
puncture is blown up to unmarked boundary. -/
theorem punctures_eq_empty (h : P.IsBlowUp S π o o')
    (hb : 𝓝'.boundary F' ⊆ ⋃ a, range (S.edge a)) : P.punctures = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨x, rfl⟩ := h.1.2 p
  have := (map_mem_punctures_iff h x).1 hp
  rw [sdiff_eq_empty.2 hb, closure_empty] at this
  exact this

/-- Over a puncture, an inner one too, lie only boundary points: it has been blown up. -/
theorem preimage_puncture_subset_boundary (h : P.IsBlowUp S π o o') {p : F}
    (hp : p ∈ P.punctures) : π ⁻¹' {p} ⊆ 𝓝'.boundary F' := fun x hx =>
  closure_minimal sdiff_subset (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
    ((map_mem_punctures_iff h x).1 (by rwa [show π x = p from hx]))

/-- The blow-up only identifies points over punctures. -/
theorem eq_of_map_eq (h : P.IsBlowUp S π o o') {x y : F'} (hxy : π x = π y)
    (hx : π x ∉ P.punctures) : x = y :=
  h.2.2.2.1 hx (show π y ∉ P.punctures from hxy ▸ hx) hxy

/-- The empty surface is associated to the empty surface alone. -/
theorem isEmpty_of_isEmpty [IsEmpty F'] (h : P.IsBlowUp S π o o') : IsEmpty F :=
  h.1.2.isEmpty

/-- Without punctures the marked surface is homeomorphic to the surface. -/
theorem isHomeomorph_of_punctures_eq_empty (h : P.IsBlowUp S π o o') (hP : P.punctures = ∅) :
    IsHomeomorph π := by
  have := S.compactSpace
  have := P.t2Space
  exact isHomeomorph_iff_continuous_bijective.2 ⟨π.continuous,
    fun x y hxy => eq_of_map_eq h hxy (by simp [hP]), h.1.2⟩

end BlowUp

section Sphere

/-- The plane has dimension two. -/
theorem fact_finrank_plane : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_plane

/-- The unpunctured sphere, with its standard orientation, is its own marked surface, and the
sphere punctured at `p` is not: the puncture has to be blown up. -/
theorem exists_isBlowUp_sphere (p : Sphere) :
    ∃ (o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Sphere × Icc (-1 : ℝ) 1))
      (S : ArcMarkedSurface (𝓡 2) Sphere),
      (∃ P : _root_.PuncturedSurface (𝓡 2) Sphere, P.punctures = ∅ ∧
        P.IsBlowUp S (ContinuousMap.id Sphere) o o) ∧
      ∀ P : _root_.PuncturedSurface (𝓡 2) Sphere, p ∈ P.punctures →
        ¬ P.IsBlowUp S (ContinuousMap.id Sphere) o o := by
  obtain ⟨o, -⟩ := (ManifoldOrientation.exists_toFun_eq_iff (I := (𝓡 2).prod (𝓡∂ 1))
    (M := Sphere × Icc (-1 : ℝ) 1) _).2
    ⟨(sphereOrientation 2).prod (Orientation.icc (-1) 1), rfl⟩
  obtain ⟨P, hP⟩ := exists_unpunctured
  refine ⟨o, ⟨Empty, Empty.elim, fun x => x.1.elim, fun a => a.elim, finrank_euclideanSpace_fin,
    inferInstance, inferInstance⟩, ⟨P, hP, isBlowUp_id P hP _ o⟩, fun Q hQ h => ?_⟩
  have := punctures_eq_empty h (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  simp [this] at hQ

end Sphere

section Disc

open SquareEdgeChart (Square)
open ThickenedOrientation (squareOrientation)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- A disc with one puncture, on its boundary, is associated to the disc with one edge by
contracting the unmarked arc to the puncture. -/
theorem exists_isBlowUp_disc :
    ∃ (P : _root_.PuncturedSurface SquareEdgeChart.model Square)
      (S : ArcMarkedSurface SquareEdgeChart.model Square) (π : C(Square, Square)),
      P.punctures.card = 1 ∧ Nat.card S.Edge = 1 ∧
        (∀ p ∈ P.punctures, p ∈ SquareEdgeChart.model.boundary Square) ∧
        P.IsBlowUp S π squareOrientation squareOrientation :=
  ⟨CornerBlowUp.punctured, CornerBlowUp.markedSurface, CornerBlowUp.collapse,
    Finset.card_singleton _, Nat.card_unique (α := Unit),
    fun p hp => by
      rw [Finset.mem_singleton.1 hp, SquareEdgeChart.mem_boundary]
      exact Or.inl (Or.inl (SquareEdgeChart.coe_clamp (by norm_num))),
    CornerBlowUp.isBlowUp_collapse⟩

/-- The same contraction after a mirror image of the disc reverses the orientation: it is no
blow-up, whatever the edges. -/
theorem not_isBlowUp_disc_mirror (P : _root_.PuncturedSurface SquareEdgeChart.model Square)
    (hP : P.punctures = {CornerBlowUp.corner}) (S : ArcMarkedSurface SquareEdgeChart.model Square) :
    ¬ P.IsBlowUp S (CornerBlowUp.collapse.comp SquareEdgeChart.mirror) squareOrientation
      squareOrientation := by
  rw [show P = CornerBlowUp.punctured by cases P; subst hP; rfl]
  exact CornerBlowUp.not_isBlowUp_mirror S

/-- A disc whose edge runs against the boundary orientation is associated to no punctured disc. -/
theorem not_isBlowUp_disc_backwards (P : _root_.PuncturedSurface SquareEdgeChart.model Square)
    (S : ArcMarkedSurface SquareEdgeChart.model Square) (a : S.Edge)
    (h : ∀ t, S.edge a t = CornerBlowUp.edgeMap (unitInterval.symm t)) (π : C(Square, Square)) :
    ¬ P.IsBlowUp S π squareOrientation squareOrientation := fun hb =>
  SkeinFrame.not_isPositive_of_reverse CornerBlowUp.isPositive_markedSurface () a h hb.1.1

end Disc

end PuncturedSurface.Sanity

namespace SkeinCube.Sanity

open Set
open unitInterval

/-- The bottom line runs from the left end `(-1, -1, 0)` to the right end `(1, -1, 0)`. -/
theorem bottomEdge_ends : (SkeinCube.bottomEdge 0).1 = (-1, -1, 0) ∧
    (SkeinCube.bottomEdge 1).1 = (1, -1, 0) := by
  simp [SkeinCube.bottomEdge]
  norm_num

/-- It runs from left to right. -/
theorem bottomEdge_strictMono : StrictMono fun t : I => (SkeinCube.bottomEdge t).1.1 :=
  fun s t h => by
    have : (s : ℝ) < t := h
    show 2 * (s : ℝ) - 1 < 2 * (t : ℝ) - 1
    linarith

/-- It covers exactly the middle horizontal line of the face `y = -1`. -/
theorem range_bottomEdge :
    range SkeinCube.bottomEdge = {p : SkeinCube | p.1.2.1 = -1 ∧ p.1.2.2 = 0} := by
  ext p
  refine ⟨?_, fun ⟨hy, hz⟩ => ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · have h1 := p.2.1.1
    have h2 := p.2.2.1
    simp only [Prod.fst_neg, Prod.fst_one] at h1 h2
    exact ⟨⟨(p.1.1 + 1) / 2, by linarith, by linarith⟩,
      Subtype.ext (Prod.ext (show 2 * ((p.1.1 + 1) / 2) - 1 = p.1.1 by ring)
        (Prod.ext hy.symm hz.symm))⟩

end SkeinCube.Sanity

namespace ArcMarkedSurface.Sanity

open Set Module
open scoped Manifold ContDiff
open SquareEdgeChart (Square)
open ThickenedOrientation (squareOrientation)
open unitInterval

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The square with an edge on its bottom side, run from left to right, is positively marked. -/
theorem isPositive_square : SquareEdgeChart.surface.IsPositive squareOrientation :=
  SquareEdgeChart.isPositive_surface

/-- For the same orientation, no square with an edge along the middle half of the bottom side,
run from right to left, is positively marked. -/
theorem not_isPositive_square_backwards (S : ArcMarkedSurface SquareEdgeChart.model Square)
    (a : S.Edge) (h : ∀ t : I, S.edge a t = (ThickenedOrientation.clamp ((1 - 2 * (t : ℝ)) / 2),
      ThickenedOrientation.clamp (-1))) :
    ¬ S.IsPositive squareOrientation :=
  SkeinFrame.not_isPositive_of_reverse isPositive_square () a fun t => (h t).trans (by
    have e : (σ t : ℝ) = 1 - t := coe_symm_eq t
    refine Prod.ext (congrArg ThickenedOrientation.clamp ?_)
      (congrArg ThickenedOrientation.clamp ?_)
    · rw [e]; ring
    · norm_num)

/-- `D(0)` is the disc, and `D(1)` is the annulus `1/8 ≤ ‖p‖ ≤ 1`. -/
theorem diskWithHoles_zero_one : diskWithHoles 0 = {p | ‖p‖ ≤ 1} ∧
    diskWithHoles 1 = {p | 1 / 8 ≤ ‖p‖ ∧ ‖p‖ ≤ 1} := by
  constructor <;> ext p
  · simp [diskWithHoles]
  · have e : ((1 : ℝ) + 1)⁻¹ - 2⁻¹ = 0 := by norm_num
    have e' : ((1 : ℝ) + 1)⁻¹ * 4⁻¹ = 1 / 8 := by norm_num
    simp [diskWithHoles, and_comm, e, e', ← Prod.zero_eq_mk]

/-- The square with one edge is the monogon `m₀` and no bigon; with its lower and its upper side as
edges it is a bigon. -/
theorem isPuncturedMonogon_disc : SquareEdgeChart.surface.IsPuncturedMonogon 0 ∧
    ¬ SquareEdgeChart.surface.IsBigon ∧ GluedBigons.bigon.IsBigon := by
  refine ⟨⟨Nat.card_unique (α := Unit), ?_⟩, fun h => ?_, GluedBigons.isBigon_bigon⟩
  · have hD : ∀ p : ℝ × ℝ, p ∈ diskWithHoles 0 ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 :=
      fun p => by simp [diskWithHoles, Prod.norm_def, abs_le]
    refine ⟨⟨⟨fun w => ⟨(w.1, w.2), (hD _).2 ⟨w.1.2, w.2.2⟩⟩,
      fun p => (⟨p.1.1, ((hD _).1 p.2).1⟩, ⟨p.1.2, ((hD _).1 p.2).2⟩), fun _ => rfl, fun _ => rfl⟩,
      by fun_prop, by fun_prop⟩, fun _ t => ?_⟩
    have e : ((SquareEdgeChart.surface.edge () t).2 : ℝ) = -1 :=
      (SquareEdgeChart.coe_clamp (by norm_num)).trans (by norm_num)
    show max |((SquareEdgeChart.surface.edge () t).1 : ℝ)|
      |((SquareEdgeChart.surface.edge () t).2 : ℝ)| = 1
    rw [e, abs_neg, abs_one]
    exact max_eq_right (abs_le.2 (SquareEdgeChart.surface.edge () t).1.2)
  · have := h.1
    simp [SquareEdgeChart.surface] at this

/-- Two discs with one edge each fuse to a disc with one edge. -/
theorem isFusion_disc : (DiscFusion.side.sum DiscFusion.side).IsFusion (.inl ()) (.inr ())
    SquareEdgeChart.surface (squareOrientation.sum squareOrientation) squareOrientation :=
  ⟨MarkedSurfaceSumSanity.isPositive_sum _ _ _ _ DiscFusion.isPositive_side
    DiscFusion.isPositive_side, isPositive_square, Sum.inl_ne_inr, DiscFusion.exists_quotientMap⟩

/-- No embedding of the oriented square into itself is its mirror image: embeddings preserve the
orientation. -/
theorem embedding_ne_mirror (S S' : ArcMarkedSurface SquareEdgeChart.model Square)
    (f : S.Embedding S' squareOrientation squareOrientation) :
    f.toFun ≠ SquareEdgeChart.mirror := fun hf => by
  obtain ⟨β', hβ', hi⟩ := f.orientation _ SquareEdgeChart.chart_halfBall_mem
  let γ := (SquareEdgeChart.mirror.prodMap (ContinuousMap.id (Icc (-1 : ℝ) 1))).comp
    ((SquareEdgeChart.chart.comp SkeinCube.halfBall).comp SkeinCube.reflect)
  have hγ : γ ∈ SkeinCube.orientedCharts squareOrientation :=
    SquareOrientedChart.mirror_comp_reflect_mem SquareEdgeChart.chart_halfBall_mem
  have e : (f.toFun.prodMap (ContinuousMap.id _)).comp
      (SquareEdgeChart.chart.comp SkeinCube.halfBall) = γ.comp SkeinCube.reflect := by
    rw [hf]
    exact ContinuousMap.ext fun p => by
      simp only [γ, ContinuousMap.comp_apply, SphereDiscSizing.reflect_reflect]
  rw [e] at hi
  exact CornerBlowUp.noMirrorJoin_square γ hγ β' hβ' (SphereDiscSizing.isotopicBalls_symm hi)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F] [Fact (finrank ℝ E = 2)]
  {S : ArcMarkedSurface 𝓝 F} {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}

/-- An unmarked surface is positively marked for each orientation. -/
theorem isPositive_of_isEmpty [IsEmpty S.Edge] : S.IsPositive o := isEmptyElim

/-- Forgetting edges keeps a surface positively marked. -/
theorem isPositive_forget (h : S.IsPositive o) (B : Set S.Edge) : (S.forget B).IsPositive o :=
  fun a => h a.1

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type} [TopologicalSpace F']
  [ChartedSpace H' F'] [IsManifold 𝓝' ∞ F'] [SecondCountableTopology F']
  [Fact (finrank ℝ E' = 2)] {S' : ArcMarkedSurface 𝓝' F'}
  {o' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)}

/-- The surfaces are compact, so an embedding is a proper map. -/
theorem isProperMap_embedding (f : S.Embedding S' o o') : IsProperMap f.toFun :=
  have := S.compactSpace
  have := S'.t2Space
  f.toFun.continuous.isProperMap

/-- An embedding carries each edge onto a subinterval of its target, in its direction, and two edges
with one target are ordered. -/
theorem embedding_edges (f : S.Embedding S' o o') (a b : S.Edge) :
    (∃ u v : I, u < v ∧ f.toFun (S.edge a 0) = S'.edge (f.target a) u ∧
      f.toFun (S.edge a 1) = S'.edge (f.target a) v ∧
      f.toFun '' range (S.edge a) = S'.edge (f.target a) '' Icc u v) ∧
      (a ≠ b → f.target a = f.target b → f.lt a b ∨ f.lt b a) := by
  obtain ⟨φ, hφ, h⟩ := f.edge_map a
  have := S'.t2Space
  have he : Topology.IsClosedEmbedding (S'.edge (f.target a)) :=
    (S'.edge (f.target a)).continuous.isClosedEmbedding fun s t hst =>
      congrArg Prod.snd (S'.injective (a₁ := (f.target a, s)) (a₂ := (f.target a, t)) hst)
  have hc : Continuous φ := he.isInducing.continuous_iff.2
    ((f.toFun.continuous.comp (S.edge a).continuous).congr h)
  refine ⟨⟨φ 0, φ 1, hφ (by norm_num), h 0, h 1, ?_⟩,
    fun hne he => (f.lt_total a b he).resolve_left hne⟩
  rw [← range_comp, show f.toFun ∘ S.edge a = S'.edge (f.target a) ∘ φ from funext h, range_comp]
  refine congrArg _ (Subset.antisymm ?_ fun y hy => ?_)
  · rintro _ ⟨t, rfl⟩
    exact ⟨hφ.monotone t.2.1, hφ.monotone t.2.2⟩
  · exact image_subset_range _ _ (intermediate_value_Icc (show (0 : I) ≤ 1 by norm_num)
      hc.continuousOn hy)

/-- The identity is an embedding. -/
theorem exists_embedding_id : ∃ f : S.Embedding S o o, f.toFun = ContinuousMap.id F ∧
    f.target = _root_.id :=
  ⟨ArcMarkedSurface.Embedding.id S o, rfl, rfl⟩

end ArcMarkedSurface.Sanity
