/-
Tests for ideal triangles in a closed disc.
-/
import Canon.Surface.IdealTriangleOfDisc
import Canon.Lemmas.Surface.DiscBoundaryArcs
import Canon.Manifold.Orientation.Sanity
import Canon.Surface.IdealTriangle.Sanity
import Canon.Surface.IdealTriangleSide.Sanity

/-!
# Tests for `Surface.IdealTriangle`

An ideal triangle in a closed disc `D` is an orientation of `D` together with three different
points of its boundary circle; its points are those of `D` other than the three points, and its
sides are the connected components of the boundary circle without the three points.

* **The disc.**  A manifold with an ideal triangle is homeomorphic to the closed unit disc of
  the plane, its boundary going to the unit circle.  The plane, the half-plane and every
  manifold without boundary carry no ideal triangle.
* **For every ideal triangle.**  Exactly three points of the disc are missing, none of them in
  the open disc; the ideal triangle is dense in the disc and not compact.  There are exactly
  three sides, each homeomorphic to the real line; they are pairwise disjoint and their union is
  the part of the boundary circle that lies in the ideal triangle.
* **The data.**  An orientation of a closed disc and three different points of its boundary
  give exactly one ideal triangle, and the orientation is not determined by the points.
* **Examples.**  `unitDisc` is the closed unit disc of the plane without the points `(1, 0)`,
  `(-3/5, 4/5)` and `(-3/5, -4/5)`, the disc being a manifold over itself.  `standard` is the
  same with the disc `Manifold.ClosedBall 2`, a surface with boundary with charts in the
  half-plane.  The model `Surface.idealTriangle` with its sides `Surface.idealTriangleSide`,
  and every surface that is an ideal triangle in the sense of `Surface.IsIdealTriangle`, are
  homeomorphic to `standard`, sides going to sides.
-/

namespace Surface.IdealTriangleOfDiscSanity

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D]

/-! ### The disc -/

/-- **The disc of an ideal triangle is a closed disc**: it is homeomorphic to the closed unit
disc of the plane, by a homeomorphism under which its boundary is the unit circle. -/
theorem exists_homeomorph_closedBall (T : IdealTriangle I D) :
    ∃ h : D ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x, x ∈ I.boundary D ↔ ‖(h x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hr, hl⟩ := T.isClosedDisc
  refine ⟨(DiscBoundary.diffeomorph hΦ hΨ hr hl).toHomeomorph, fun x => ?_⟩
  have hb := DiscBoundary.image_boundary_eq hΦ hΨ hr hl
  have hinj := (DiscBoundary.isEmbedding hΦ hΨ hr hl).injective
  change x ∈ I.boundary D ↔ ‖Φ x‖ = 1
  rw [← mem_sphere_zero_iff_norm, ← hb, hinj.mem_set_image]

/-- A manifold with an ideal triangle is compact: it is a closed disc. -/
theorem compactSpace (T : IdealTriangle I D) : CompactSpace D := by
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall T
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact h.symm.compactSpace

/-- A manifold with an ideal triangle is connected. -/
theorem connectedSpace (T : IdealTriangle I D) : ConnectedSpace D := by
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall T
  have : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall 0 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact h.symm.surjective.connectedSpace h.symm.continuous

/-- A manifold with an ideal triangle is a Hausdorff space. -/
theorem t2Space (T : IdealTriangle I D) : T2Space D := by
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall T
  exact h.symm.t2Space

/-- **A manifold without boundary carries no ideal triangle**: the three points lie on the
boundary circle of the disc.  The plane and the sphere are such manifolds. -/
theorem isEmpty_of_boundarylessManifold [BoundarylessManifold I D] :
    IsEmpty (IdealTriangle I D) :=
  ⟨fun T => by
    have h := T.vertex_mem_boundary 0
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact h⟩

/-- **A surface with boundary that is not a closed disc carries no ideal triangle**: the
half-plane has none, whatever the three points of its boundary line. -/
theorem isEmpty_idealTriangle_euclideanHalfSpace :
    IsEmpty (IdealTriangle (𝓡∂ 2) (EuclideanHalfSpace 2)) :=
  ⟨fun T => DiscBoundary.not_compactSpace_euclideanHalfSpace (compactSpace T)⟩

/-! ### The points of an ideal triangle -/

/-- The points of an ideal triangle are the points of the disc other than the three vertices. -/
theorem mem_carrier_iff (T : IdealTriangle I D) (x : D) :
    x ∈ T.carrier ↔ ∀ k, x ≠ T.vertex k := by
  rw [T.carrier_eq, mem_compl_iff, mem_range, not_exists]
  exact forall_congr' fun k => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- The three vertices do not belong to the ideal triangle. -/
theorem vertex_notMem_carrier (T : IdealTriangle I D) (k : Fin 3) : T.vertex k ∉ T.carrier :=
  fun h => (mem_carrier_iff T _).1 h k rfl

/-- **Exactly three points are removed.**  The complement of an ideal triangle in its disc has
three elements. -/
theorem ncard_compl_carrier (T : IdealTriangle I D) : T.carrierᶜ.ncard = 3 := by
  rw [T.carrier_eq, compl_compl, ← image_univ, ncard_image_of_injective _ T.vertex_injective,
    ncard_univ, Nat.card_fin]

/-- The open disc lies in the ideal triangle: only points of the boundary circle are removed. -/
theorem interior_subset_carrier (T : IdealTriangle I D) : I.interior D ⊆ T.carrier := by
  intro x hx
  rw [mem_carrier_iff]
  rintro k rfl
  exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := I) (M := D)) hx
    (T.vertex_mem_boundary k)

/-- No point of a surface with an ideal triangle is isolated. -/
theorem not_isOpen_singleton (T : IdealTriangle I D) (x : D) : ¬ IsOpen ({x} : Set D) := by
  intro h
  have := connectedSpace T
  have := t2Space T
  have huniv : ({x} : Set D) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, h⟩ (singleton_nonempty x)
  have h0 : T.vertex 0 ∈ ({x} : Set D) := huniv ▸ mem_univ _
  have h1 : T.vertex 1 ∈ ({x} : Set D) := huniv ▸ mem_univ _
  exact absurd (T.vertex_injective (h0.trans h1.symm)) (by decide)

/-- **The ideal triangle is dense in its disc**: every point of the disc, the three vertices
included, is a limit of points of the ideal triangle. -/
theorem closure_carrier (T : IdealTriangle I D) : closure T.carrier = univ := by
  have := t2Space T
  refine eq_univ_of_forall fun x => ?_
  by_contra hx
  have hfin : (T.carrierᶜ).Finite := by
    rw [T.carrier_eq, compl_compl]
    exact finite_range _
  have hopen : IsOpen (closure T.carrier)ᶜ := isClosed_closure.isOpen_compl
  have hsub : (closure T.carrier)ᶜ ⊆ T.carrierᶜ := compl_subset_compl.2 subset_closure
  have h1 : IsOpen ((closure T.carrier)ᶜ \ ((closure T.carrier)ᶜ \ {x})) :=
    hopen.sdiff ((hfin.subset (sdiff_subset.trans hsub)).isClosed)
  have h2 : (closure T.carrier)ᶜ \ ((closure T.carrier)ᶜ \ {x}) = {x} := by
    ext y
    simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, not_and, not_not]
    constructor
    · rintro ⟨hy, hy'⟩
      exact hy' hy
    · rintro rfl
      exact ⟨hx, fun _ => rfl⟩
  exact not_isOpen_singleton T x (h2 ▸ h1)

/-- **An ideal triangle is not compact**: its three vertices are missing. -/
theorem not_isCompact_carrier (T : IdealTriangle I D) : ¬ IsCompact T.carrier := by
  intro h
  have := t2Space T
  have hc : T.carrier = univ := by rw [← h.isClosed.closure_eq, closure_carrier]
  exact vertex_notMem_carrier T 0 (hc ▸ mem_univ _)

/-- An ideal triangle is an open subset of its disc. -/
theorem isOpen_carrier (T : IdealTriangle I D) : IsOpen T.carrier := by
  have := t2Space T
  rw [T.carrier_eq]
  exact (finite_range T.vertex).isClosed.isOpen_compl

/-! ### The sides -/

/-- The boundary circle without the three vertices is the part of the boundary circle that lies
in the ideal triangle. -/
theorem boundary_diff_range_vertex (T : IdealTriangle I D) :
    I.boundary D \ range T.vertex = I.boundary D ∩ T.carrier := by
  rw [T.carrier_eq]
  rfl

/-- **The sides make up the boundary of the ideal triangle**: their union is the set of the
points of the ideal triangle that lie on the boundary circle of the disc. -/
theorem sUnion_sides (T : IdealTriangle I D) : ⋃₀ T.sides = I.boundary D ∩ T.carrier := by
  rw [← boundary_diff_range_vertex]
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨y, -, rfl⟩ := (T.mem_sides_iff s).1 hs
    exact connectedComponentIn_subset _ _ hx
  · intro hx
    exact ⟨_, (T.mem_sides_iff _).2 ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- Every side lies in the ideal triangle: it contains none of the three vertices. -/
theorem subset_carrier_of_mem_sides (T : IdealTriangle I D) {s : Set D} (hs : s ∈ T.sides) :
    s ⊆ T.carrier := fun _ hx =>
  ((sUnion_sides T).subset ⟨s, hs, hx⟩).2

/-- Every side is connected. -/
theorem isConnected_of_mem_sides (T : IdealTriangle I D) {s : Set D} (hs : s ∈ T.sides) :
    IsConnected s := by
  obtain ⟨x, hx, rfl⟩ := (T.mem_sides_iff s).1 hs
  exact isConnected_connectedComponentIn_iff.2 hx

/-- Two different sides are disjoint. -/
theorem disjoint_of_mem_sides (T : IdealTriangle I D) {s s' : Set D} (hs : s ∈ T.sides)
    (hs' : s' ∈ T.sides) (h : s ≠ s') : Disjoint s s' := by
  obtain ⟨x, -, rfl⟩ := (T.mem_sides_iff s).1 hs
  obtain ⟨y, -, rfl⟩ := (T.mem_sides_iff s').1 hs'
  refine disjoint_left.2 fun z hz hz' => h ?_
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- The sides of an ideal triangle are the three sets of
`Surface.DiscBoundary.exists_arcs`. -/
theorem exists_sides_eq_range (T : IdealTriangle I D) :
    ∃ A : Fin 3 → Set D, Function.Injective A ∧ (∀ i, Nonempty (A i ≃ₜ ℝ)) ∧
      T.sides = range A := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hr, hl⟩ := T.isClosedDisc
  obtain ⟨A, hA, hAR, h⟩ :=
    DiscBoundary.exists_arcs hΦ hΨ hr hl T.vertex_injective T.vertex_mem_boundary
  exact ⟨A, hA, hAR, (Set.ext fun s => T.mem_sides_iff s).trans h⟩

/-- **An ideal triangle has exactly three sides.** -/
theorem ncard_sides (T : IdealTriangle I D) : T.sides.ncard = 3 := by
  obtain ⟨A, hA, -, h⟩ := exists_sides_eq_range T
  rw [h, ← image_univ, ncard_image_of_injective _ hA, ncard_univ, Nat.card_fin]

/-- **Every side is an open arc**: it is homeomorphic to the real line. -/
theorem nonempty_homeomorph_of_mem_sides (T : IdealTriangle I D) {s : Set D} (hs : s ∈ T.sides) :
    Nonempty (s ≃ₜ ℝ) := by
  obtain ⟨A, -, hAR, h⟩ := exists_sides_eq_range T
  rw [h] at hs
  obtain ⟨i, rfl⟩ := hs
  exact hAR i

/-- No side is compact: a side is an open arc, not a closed one and not the whole circle. -/
theorem not_isCompact_of_mem_sides (T : IdealTriangle I D) {s : Set D} (hs : s ∈ T.sides) :
    ¬ IsCompact s := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_mem_sides T hs
  intro h
  have : CompactSpace s := isCompact_iff_compactSpace.1 h
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) e.compactSpace

/-- The whole disc is not an ideal triangle, and neither is the disc without one or two
points: the complement of an ideal triangle is never contained in a set of two points. -/
theorem not_compl_carrier_subset_pair (T : IdealTriangle I D) (x y : D) :
    ¬ T.carrierᶜ ⊆ {x, y} := by
  intro h
  have h3 := ncard_compl_carrier T
  have h2 : T.carrierᶜ.ncard ≤ 2 :=
    (ncard_le_ncard h (toFinite _)).trans
      ((ncard_insert_le x {y}).trans (by rw [ncard_singleton]))
  omega

/-! ### The data of an ideal triangle -/

/-- An ideal triangle is determined by its orientation and its three vertices. -/
theorem eq_of_orientation_eq_of_vertex_eq {T T' : IdealTriangle I D}
    (ho : T.orientation = T'.orientation) (hv : T.vertex = T'.vertex) : T = T' := by
  have hc : T.carrier = T'.carrier := by rw [T.carrier_eq, T'.carrier_eq, hv]
  have hs : T.sides = T'.sides :=
    Set.ext fun s => by rw [T.mem_sides_iff, T'.mem_sides_iff, hv]
  cases T
  cases T'
  simp only [IdealTriangle.mk.injEq]
  exact ⟨ho, hv, hc, hs⟩

/-- The ideal triangle given by an orientation of a closed disc and three different points of
its boundary circle; the disc is known to be a closed disc since it has an ideal triangle
`T₀`. -/
def ofVertex (T₀ : IdealTriangle I D) (o : Manifold.Orientation I D) (p : Fin 3 → D)
    (hp : Function.Injective p) (hb : ∀ k, p k ∈ I.boundary D) : IdealTriangle I D where
  isClosedDisc := T₀.isClosedDisc
  orientation := o
  vertex := p
  vertex_injective := hp
  vertex_mem_boundary := hb
  carrier := (range p)ᶜ
  carrier_eq := rfl
  sides := {s | ∃ x ∈ I.boundary D \ range p, s = connectedComponentIn (I.boundary D \ range p) x}
  mem_sides_iff _ := Iff.rfl

/-- **An orientation of a closed disc and three different points of its boundary circle give
exactly one ideal triangle.**  Here the disc is a manifold that has an ideal triangle `T₀`. -/
theorem existsUnique_idealTriangle (T₀ : IdealTriangle I D) (o : Manifold.Orientation I D)
    (p : Fin 3 → D) (hp : Function.Injective p) (hb : ∀ k, p k ∈ I.boundary D) :
    ∃! T : IdealTriangle I D, T.orientation = o ∧ T.vertex = p :=
  ⟨ofVertex T₀ o p hp hb, ⟨rfl, rfl⟩, fun _ h =>
    eq_of_orientation_eq_of_vertex_eq h.1 h.2⟩

/-- **The orientation is part of the data.**  On a disc with an ideal triangle `T` there is
another ideal triangle with the same three vertices, hence the same points and the same sides:
the one with the reversed orientation. -/
theorem exists_ne_of_vertex_eq (T : IdealTriangle I D) :
    ∃ T' : IdealTriangle I D, T'.orientation = -T.orientation ∧ T'.vertex = T.vertex ∧
      T'.carrier = T.carrier ∧ T'.sides = T.sides ∧ T' ≠ T := by
  refine ⟨ofVertex T (-T.orientation) T.vertex T.vertex_injective T.vertex_mem_boundary, rfl, rfl,
    T.carrier_eq.symm, (Set.ext fun s => (T.mem_sides_iff s)).symm, fun h => ?_⟩
  have hne : Nonempty D := ⟨T.vertex 0⟩
  exact Manifold.Orientation.neg_ne_self T.orientation (congrArg IdealTriangle.orientation h)

/-! ### The closed unit disc over itself -/

/-- The ideal triangle in the closed unit disc of the plane, as a manifold over itself, with
the standard orientation of the plane, whose vertices are the points `(1, 0)`, `(-3/5, 4/5)`
and `(-3/5, -4/5)` of the unit circle. -/
noncomputable def unitDisc : IdealTriangle DiscBoundary.discModel DiscBoundary.UnitDisc where
  isClosedDisc := DiscBoundary.exists_contMDiff_unitDisc
  orientation := Manifold.Orientation.ofModel DiscBoundary.discModel
    ((Manifold.Orientation.euclidean 2).toFun 0)
  vertex := DiscBoundary.stdVertex
  vertex_injective := DiscBoundary.stdVertex_injective
  vertex_mem_boundary := DiscBoundary.stdVertex_mem_boundary
  carrier := (range DiscBoundary.stdVertex)ᶜ
  carrier_eq := rfl
  sides := {s | ∃ x ∈ DiscBoundary.discModel.boundary DiscBoundary.UnitDisc \
      range DiscBoundary.stdVertex,
    s = connectedComponentIn (DiscBoundary.discModel.boundary DiscBoundary.UnitDisc \
      range DiscBoundary.stdVertex) x}
  mem_sides_iff _ := Iff.rfl

/-- **The closed unit disc of the plane carries an ideal triangle.** -/
theorem nonempty_idealTriangle_unitDisc :
    Nonempty (IdealTriangle DiscBoundary.discModel DiscBoundary.UnitDisc) :=
  ⟨unitDisc⟩

/-- **Every orientation of the closed unit disc of the plane and every three different points
of the unit circle make exactly one ideal triangle.** -/
theorem existsUnique_idealTriangle_unitDisc
    (o : Manifold.Orientation DiscBoundary.discModel DiscBoundary.UnitDisc)
    (p : Fin 3 → DiscBoundary.UnitDisc) (hp : Function.Injective p)
    (hn : ∀ k, ‖(p k : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    ∃! T : IdealTriangle DiscBoundary.discModel DiscBoundary.UnitDisc,
      T.orientation = o ∧ T.vertex = p :=
  existsUnique_idealTriangle unitDisc o p hp fun k => by
    rw [DiscBoundary.boundary_unitDisc]
    exact hn k

/-- **An ideal triangle.**  The points of `unitDisc` are the points of the closed unit disc
of the plane other than `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)`. -/
theorem mem_unitDisc_carrier_iff (y : DiscBoundary.UnitDisc) :
    y ∈ unitDisc.carrier ↔ (y : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] ∧
      (y : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-(3 / 5), 4 / 5] ∧
      (y : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-(3 / 5), -(4 / 5)] := by
  rw [mem_carrier_iff]
  have hv : ∀ k, y ≠ unitDisc.vertex k ↔
      (y : EuclideanSpace ℝ (Fin 2)) ≠ DiscBoundary.stdPoint k := fun k =>
    not_congr Subtype.ext_iff
  simp only [hv, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [DiscBoundary.stdPoint]

/-- The sides of `unitDisc` lie on the unit circle. -/
theorem norm_eq_one_of_mem_unitDisc_sides {s : Set DiscBoundary.UnitDisc}
    (hs : s ∈ unitDisc.sides) {y : DiscBoundary.UnitDisc} (hy : y ∈ s) :
    ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have h : y ∈ DiscBoundary.discModel.boundary DiscBoundary.UnitDisc :=
    ((sUnion_sides unitDisc).subset ⟨s, hs, hy⟩).1
  rw [DiscBoundary.boundary_unitDisc] at h
  exact h

/-! ### The closed unit disc with charts in the half-plane -/

/-- The disc `Manifold.ClosedBall 2`, the closed unit disc as a surface with boundary with
charts in the half-plane, is diffeomorphic to the closed unit disc of the plane. -/
theorem exists_contMDiff_closedBall :
    ∃ (Φ : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
      (Ψ : EuclideanSpace ℝ (Fin 2) → Manifold.ClosedBall 2),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Ψ (Metric.closedBall 0 1) ∧
      range Φ = Metric.closedBall 0 1 ∧ ∀ x, Ψ (Φ x) = x := by
  refine ⟨Manifold.ClosedBall.val, fun y => Manifold.ClosedBall.mk (DiscBoundary.retraction y)
    (mem_closedBall_zero_iff.1 (DiscBoundary.retraction y).2), Manifold.ClosedBall.contMDiff_val,
    ?_, ?_, fun x => ?_⟩
  · exact (Manifold.ClosedBall.contMDiff_mk (f := DiscBoundary.discModel)
      DiscBoundary.discModel.contMDiff fun p => mem_closedBall_zero_iff.1 p.2).comp_contMDiffOn
      (DiscBoundary.discModel.contMDiffOn_symm.mono DiscBoundary.range_discModel.superset)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  · exact Manifold.ClosedBall.ext (DiscBoundary.retraction_of_norm_le x.norm_val_le)

/-- The points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of the boundary circle of the disc
`Manifold.ClosedBall 2`. -/
noncomputable def ballVertex (k : Fin 3) : Manifold.ClosedBall 2 :=
  Manifold.ClosedBall.mk (DiscBoundary.stdPoint k) (DiscBoundary.norm_stdPoint k).le

/-- The ideal triangle in the disc `Manifold.ClosedBall 2`, with its standard orientation,
whose vertices are the points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of the unit circle. -/
noncomputable def standard : IdealTriangle (𝓡∂ 2) (Manifold.ClosedBall 2) where
  isClosedDisc := exists_contMDiff_closedBall
  orientation := Manifold.ClosedBall.orientation 2
  vertex := ballVertex
  vertex_injective := fun _ _ h =>
    DiscBoundary.stdPoint_injective (congrArg Manifold.ClosedBall.val h)
  vertex_mem_boundary := fun k => by
    rw [Manifold.ClosedBall.boundary_eq]
    exact DiscBoundary.norm_stdPoint k
  carrier := (range ballVertex)ᶜ
  carrier_eq := rfl
  sides := {s | ∃ x ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) \ range ballVertex,
    s = connectedComponentIn ((𝓡∂ 2).boundary (Manifold.ClosedBall 2) \ range ballVertex) x}
  mem_sides_iff _ := Iff.rfl

/-- The three vertices of `standard` are the marked points of the disc of
`Surface.MarkedDisc`. -/
theorem range_ballVertex : range ballVertex = MarkedDisc.marks := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl ⟨by simp [ballVertex, DiscBoundary.stdPoint],
        by simp [ballVertex, DiscBoundary.stdPoint]⟩
    · exact Or.inr (Or.inl ⟨by simp [ballVertex, DiscBoundary.stdPoint],
        by simp [ballVertex, DiscBoundary.stdPoint]⟩)
    · exact Or.inr (Or.inr ⟨by simp [ballVertex, DiscBoundary.stdPoint],
        by simp [ballVertex, DiscBoundary.stdPoint]⟩)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨0, MarkedDisc.disc_ext (by simp [ballVertex, DiscBoundary.stdPoint, h0])
        (by simp [ballVertex, DiscBoundary.stdPoint, h1])⟩
    · exact ⟨1, MarkedDisc.disc_ext (by simp [ballVertex, DiscBoundary.stdPoint, h0])
        (by simp [ballVertex, DiscBoundary.stdPoint, h1])⟩
    · exact ⟨2, MarkedDisc.disc_ext (by simp [ballVertex, DiscBoundary.stdPoint, h0])
        (by simp [ballVertex, DiscBoundary.stdPoint, h1])⟩

/-- **An ideal triangle.**  The points of `standard` are those of the closed unit disc other
than `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)`. -/
theorem standard_carrier :
    standard.carrier = {y : Manifold.ClosedBall 2 | (y.val 0 = 1 ∧ y.val 1 = 0) ∨
      (y.val 0 = -(3 / 5) ∧ y.val 1 = 4 / 5) ∨ (y.val 0 = -(3 / 5) ∧ y.val 1 = -(4 / 5))}ᶜ := by
  rw [standard.carrier_eq]
  exact congrArg compl range_ballVertex

/-- **The model.**  The closed triangle of barycentric coordinates without its vertices,
`Surface.idealTriangle`, is homeomorphic to the ideal triangle `standard`, and under this
homeomorphism the sides of `standard` are exactly the images of the three sides
`Surface.idealTriangleSide k` of the model. -/
theorem exists_homeomorph_idealTriangle_standard :
    ∃ ψ : idealTriangle ≃ₜ standard.carrier, ∀ s : Set (Manifold.ClosedBall 2),
      s ∈ standard.sides ↔ ∃ k : Fin 3, s = (fun x => (ψ x : Manifold.ClosedBall 2)) ''
        ((Subtype.val : idealTriangle → Fin 3 → ℝ) ⁻¹' idealTriangleSide k) := by
  obtain ⟨h, hh⟩ := IdealTriangulationSanity.exists_homeomorph_disc_compl
  refine ⟨h.trans (Homeomorph.setCongr standard_carrier.symm), fun s => ?_⟩
  set ψ := h.trans (Homeomorph.setCongr standard_carrier.symm) with hψ
  set f : idealTriangle → Manifold.ClosedBall 2 := fun x => (ψ x : Manifold.ClosedBall 2) with hf
  have hfe : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp ψ.isEmbedding
  have hfv : ∀ x, f x = (h x).1 := fun x => rfl
  set S : Set idealTriangle := {x | ∃ k, (x : Fin 3 → ℝ) ∈ idealTriangleSide k} with hS
  have hSval : Subtype.val '' S = ⋃ l, idealTriangleSide l := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      exact mem_iUnion.2 ⟨k, hk⟩
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact ⟨⟨y, hk.1⟩, ⟨k, hk⟩, rfl⟩
  have hcomp : ∀ (x : idealTriangle) (k : Fin 3), (x : Fin 3 → ℝ) ∈ idealTriangleSide k →
      connectedComponentIn S x =
        (Subtype.val : idealTriangle → Fin 3 → ℝ) ⁻¹' idealTriangleSide k := by
    intro x k hk
    have h1 := DiscBoundary.image_connectedComponentIn_of_isEmbedding
      Topology.IsEmbedding.subtypeVal (show x ∈ S from ⟨k, hk⟩)
    rw [hSval, IdealTriangleSideSanity.connectedComponentIn_iUnion_eq hk] at h1
    have h2 := Subtype.val_injective.preimage_image (connectedComponentIn S x)
    rw [h1] at h2
    exact h2.symm
  have hfS : f '' S = (𝓡∂ 2).boundary (Manifold.ClosedBall 2) \ range standard.vertex := by
    ext y
    rw [Manifold.ClosedBall.boundary_eq]
    constructor
    · rintro ⟨x, ⟨k, hk⟩, rfl⟩
      have hc : f x ∈ standard.carrier := (ψ x).2
      rw [standard.carrier_eq] at hc
      exact ⟨(hh x).2 ⟨k, hk.2⟩, hc⟩
    · rintro ⟨hy1, hy2⟩
      have hyc : y ∈ standard.carrier := by
        rw [standard.carrier_eq]
        exact hy2
      have hfx : f (ψ.symm ⟨y, hyc⟩) = y := by
        rw [hf]
        simp
      obtain ⟨k, hk⟩ := (hh (ψ.symm ⟨y, hyc⟩)).1 (by
        rw [← hfv, hfx]
        exact hy1)
      exact ⟨ψ.symm ⟨y, hyc⟩, ⟨k, (ψ.symm ⟨y, hyc⟩).2, hk⟩, hfx⟩
  rw [standard.mem_sides_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hfS] at hy ⊢
    obtain ⟨x, ⟨k, hk⟩, rfl⟩ := hy
    have hxS : x ∈ S := ⟨k, hk⟩
    exact ⟨k, by
      rw [← DiscBoundary.image_connectedComponentIn_of_isEmbedding hfe hxS, hcomp x k hk]⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨x₀, hx₀⟩ := (IdealTriangleSideSanity.isConnected_idealTriangleSide k).nonempty
    have hx₀' : x₀ ∈ idealTriangle ∧ x₀ (k + 2) = 0 := hx₀
    have hxS : (⟨x₀, hx₀'.1⟩ : idealTriangle) ∈ S := ⟨k, hx₀⟩
    refine ⟨f ⟨x₀, hx₀'.1⟩, hfS ▸ mem_image_of_mem f hxS, ?_⟩
    rw [← hfS, ← DiscBoundary.image_connectedComponentIn_of_isEmbedding hfe hxS,
      hcomp ⟨x₀, hx₀'.1⟩ k hx₀]

/-- **Link with `Surface.IsIdealTriangle`.**  A smooth oriented surface that is an ideal
triangle in the sense of `Surface.IsIdealTriangle`, parametrised by the closed triangle without
its vertices, is homeomorphic to the ideal triangle `standard` of the closed unit disc, and
the points of its three edges are exactly those that go to the sides of `standard`. -/
theorem exists_homeomorph_standard_of_isIdealTriangle {F E₁ : Type*} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {D' : Type*} [TopologicalSpace D'] [ChartedSpace H' D']
    [IsManifold I' ∞ D'] {o : Manifold.Orientation I' D'} {τ : IdealTriangulation D' F E₁}
    (h : IsIdealTriangle o τ) :
    ∃ ψ : D' ≃ₜ standard.carrier, ∀ x : D',
      (∃ e, x ∈ τ.edgeSet e) ↔ (ψ x : Manifold.ClosedBall 2) ∈ ⋃₀ standard.sides := by
  obtain ⟨ψ₀, hψ₀⟩ := IdealTriangleSanity.exists_homeomorph_disc_compl h
  refine ⟨ψ₀.trans (Homeomorph.setCongr standard_carrier.symm), fun x => ?_⟩
  rw [sUnion_sides, Manifold.ClosedBall.boundary_eq, ← hψ₀ x]
  exact ⟨fun hx => ⟨hx, ((ψ₀.trans (Homeomorph.setCongr standard_carrier.symm)) x).2⟩,
    fun hx => hx.1⟩

end Surface.IdealTriangleOfDiscSanity
