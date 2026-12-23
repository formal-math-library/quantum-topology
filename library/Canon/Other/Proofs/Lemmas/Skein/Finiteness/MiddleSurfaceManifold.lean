import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleSurface
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The middle surface as an oriented manifold

The middle discs and rectangles of a graph model are the charts of an oriented surface, which is
given the topology of a subspace of the manifold.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon.Skein

open BandModel (Plane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- The point of the plane under a point of space. -/
def middlePlanePart (r : EuclideanSpace ℝ (Fin 3)) : Plane := !₂[r 0, r 1]

/-- Dropping the height is continuous. -/
lemma continuous_middlePlanePart : Continuous middlePlanePart := by
  unfold middlePlanePart; fun_prop

/-- Lifting and dropping the height. -/
@[simp] lemma middlePlanePart_liftPlane (p : Plane) (h : ℝ) :
    middlePlanePart (liftPlane p h) = p := by
  ext i; fin_cases i <;> simp [middlePlanePart]

/-- Lifting at a fixed height is smooth. -/
lemma contDiff_liftPlane (h : ℝ) : ContDiff ℝ ∞ (fun p : Plane => liftPlane p h) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [liftPlane] <;> fun_prop

namespace GraphModel

variable (Γ : GraphModel o)

/-- The coordinates of space about a piece of the middle surface. -/
def pieceBase : Γ.Vertex ⊕ Γ.Edge → EuclideanSpace ℝ (Fin 3) → M
  | .inl v => Γ.ball v
  | .inr e => Γ.tube e

/-- The factor by which heights over a piece are scaled. -/
def pieceScale : Γ.Vertex ⊕ Γ.Edge → ℝ
  | .inl _ => Γ.width
  | .inr _ => 1

/-- The scales are positive. -/
lemma pieceScale_pos (i : Γ.Vertex ⊕ Γ.Edge) : 0 < Γ.pieceScale i := by
  cases i <;> simp [pieceScale, Γ.width_pos]

/-- The coordinates about a piece are positive embeddings. -/
lemma isPositiveEmbedding_pieceBase (i : Γ.Vertex ⊕ Γ.Edge) :
    IsPositiveEmbedding o (Γ.pieceBase i) := by
  cases i
  exacts [Γ.isPositiveEmbedding_ball _, Γ.isPositiveEmbedding_tube _]

/-- A point over a piece in the coordinates about it. -/
lemma pieceMap_eq_base (i : Γ.Vertex ⊕ Γ.Edge) (p : Plane) (h : ℝ) :
    Γ.pieceMap i p h = Γ.pieceBase i (liftPlane p (Γ.pieceScale i * h)) := by
  cases i <;> simp [pieceMap, pieceBase, pieceScale]

/-- A piece of the middle surface, as a map to it. -/
def pieceIncl (i : Γ.Vertex ⊕ Γ.Edge) (p : Γ.middleDomain i) : Γ.middleSurface :=
  ⟨Γ.pieceMap i p 0, mem_iUnion.2 ⟨i, mem_image_of_mem _ p.2⟩⟩

/-- A piece is openly embedded in the middle surface. -/
theorem isOpenEmbedding_pieceIncl (i : Γ.Vertex ⊕ Γ.Edge) :
    Topology.IsOpenEmbedding (Γ.pieceIncl i) := by
  have hb := (Γ.isPositiveEmbedding_pieceBase i).1
  have hl : Topology.IsEmbedding fun p : Plane => liftPlane p (Γ.pieceScale i * 0) :=
    Function.LeftInverse.isEmbedding (fun p => middlePlanePart_liftPlane p _)
      continuous_middlePlanePart
      (contDiff_liftPlane _).continuous
  have hval : Topology.IsEmbedding (Subtype.val ∘ Γ.pieceIncl i) := by
    have : Subtype.val ∘ Γ.pieceIncl i = Γ.pieceBase i ∘
        (fun p : Plane => liftPlane p (Γ.pieceScale i * 0)) ∘ Subtype.val :=
      funext fun p => Γ.pieceMap_eq_base i p 0
    rw [this]
    exact hb.isEmbedding.comp (hl.comp .subtypeVal)
  have hemb : Topology.IsEmbedding (Γ.pieceIncl i) :=
    Topology.IsEmbedding.of_comp_iff .subtypeVal |>.1 hval
  refine ⟨hemb, ?_⟩
  set T := {r : EuclideanSpace ℝ (Fin 3) |
    middlePlanePart r ∈ Γ.middleDomain i ∧ |r 2| < Γ.pieceScale i} with hT
  have hTo : IsOpen T := ((Γ.middleDomain i).isOpen.preimage continuous_middlePlanePart).inter
    (isOpen_lt (show Continuous fun r : EuclideanSpace ℝ (Fin 3) => |r 2| by fun_prop)
      continuous_const)
  have hrange : range (Γ.pieceIncl i) = Subtype.val ⁻¹' (Γ.pieceBase i '' T) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨by simp, by simpa using Γ.pieceScale_pos i⟩, (Γ.pieceMap_eq_base i p 0).symm⟩
    · rintro ⟨r, ⟨hr, hr2⟩, hx⟩
      obtain ⟨j, q, hq, hxq⟩ := mem_iUnion.1 x.2
      set h := r 2 / Γ.pieceScale i with hh
      have hh1 : |h| ≤ 1 := by
        rw [hh, abs_div, abs_of_pos (Γ.pieceScale_pos i), div_le_one (Γ.pieceScale_pos i)]
        exact hr2.le
      have hlift : liftPlane (middlePlanePart r) (Γ.pieceScale i * h) = r := by
        rw [hh, mul_div_cancel₀ _ (Γ.pieceScale_pos i).ne']
        ext k; fin_cases k <;> simp [liftPlane, middlePlanePart]
      have heq : Γ.pieceMap i (middlePlanePart r) h = Γ.pieceMap j q 0 := by
        rw [pieceMap_eq_base, hlift, hx]; exact hxq.symm
      obtain ⟨h0, -⟩ := Γ.glued_of_pieceMap_eq hr hq hh1 (by simp) heq
      exact ⟨⟨_, hr⟩, Subtype.ext ((h0 ▸ heq).trans hxq)⟩
  rw [hrange]
  exact (hb.isOpenMap _ hTo).preimage continuous_subtype_val

/-- A middle domain is not empty. -/
instance nonempty_middleDomain (i : Γ.Vertex ⊕ Γ.Edge) : Nonempty (Γ.middleDomain i) :=
  ⟨⟨0, by cases i <;> simp [middleDomain]⟩⟩

/-- The plane coordinates of a piece of the middle surface. -/
def middleChart (i : Γ.Vertex ⊕ Γ.Edge) : OpenPartialHomeomorph Γ.middleSurface Plane :=
  ((Γ.isOpenEmbedding_pieceIncl i).toOpenPartialHomeomorph).symm.trans
    ((Γ.middleDomain i).openPartialHomeomorphSubtypeCoe inferInstance)

/-- The source of the coordinates of a piece is the piece. -/
lemma middleChart_source (i : Γ.Vertex ⊕ Γ.Edge) :
    (Γ.middleChart i).source = range (Γ.pieceIncl i) := by
  simp [middleChart]

/-- The target of the coordinates of a piece is its domain. -/
lemma middleChart_target (i : Γ.Vertex ⊕ Γ.Edge) :
    (Γ.middleChart i).target = (Γ.middleDomain i : Set Plane) := by
  simp [middleChart]

/-- The coordinates of a point of a piece. -/
lemma middleChart_pieceIncl (i : Γ.Vertex ⊕ Γ.Edge) (p : Γ.middleDomain i) :
    Γ.middleChart i (Γ.pieceIncl i p) = p := by
  simp [middleChart, (Γ.isOpenEmbedding_pieceIncl i).toOpenPartialHomeomorph_left_inv]

/-- The point with given coordinates in a piece. -/
lemma middleChart_symm {i : Γ.Vertex ⊕ Γ.Edge} {p : Plane} (hp : p ∈ Γ.middleDomain i) :
    (Γ.middleChart i).symm p = Γ.pieceIncl i ⟨p, hp⟩ := by
  conv_lhs => rw [show p = Γ.middleChart i (Γ.pieceIncl i ⟨p, hp⟩) from
    (Γ.middleChart_pieceIncl i ⟨p, hp⟩).symm]
  exact (Γ.middleChart i).left_inv (by rw [middleChart_source]; exact mem_range_self _)

/-- A point of the source of the coordinates of a piece is the point with these coordinates. -/
lemma pieceMap_middleChart {i : Γ.Vertex ⊕ Γ.Edge} {x : Γ.middleSurface}
    (hx : x ∈ (Γ.middleChart i).source) :
    Γ.middleChart i x ∈ Γ.middleDomain i ∧ Γ.pieceMap i (Γ.middleChart i x) 0 = x := by
  rw [middleChart_source] at hx
  obtain ⟨p, rfl⟩ := hx
  exact ⟨by rw [middleChart_pieceIncl]; exact p.2, by rw [middleChart_pieceIncl]; rfl⟩

/-- The coordinates of two pieces at a common point are glued. -/
lemma glued_middleChart {i j : Γ.Vertex ⊕ Γ.Edge} {x : Γ.middleSurface}
    (hi : x ∈ (Γ.middleChart i).source) (hj : x ∈ (Γ.middleChart j).source) :
    Γ.Glued i j (Γ.middleChart i x) (Γ.middleChart j x) :=
  (Γ.glued_of_pieceMap_eq (Γ.pieceMap_middleChart hi).1 (Γ.pieceMap_middleChart hj).1
    (by simp) (by simp)
    ((Γ.pieceMap_middleChart hi).2.trans (Γ.pieceMap_middleChart hj).2.symm)).2

/-- Near a common point the change between the coordinates of two pieces is smooth, with positive
Jacobian. -/
lemma exists_middleChart_change {i j : Γ.Vertex ⊕ Γ.Edge} {x : Γ.middleSurface}
    (hi : x ∈ (Γ.middleChart i).source) (hj : x ∈ (Γ.middleChart j).source) :
    ∃ g : Plane → Plane, ∃ L : Plane →L[ℝ] Plane, ContDiff ℝ ∞ g ∧
      HasFDerivAt g L (Γ.middleChart i x) ∧ 0 < LinearMap.det L.toLinearMap ∧
      Γ.middleChart j ∘ (Γ.middleChart i).symm =ᶠ[𝓝 (Γ.middleChart i x)] g := by
  obtain ⟨g, L, -, hg, hd, hdet, hev⟩ := Γ.exists_change_of_glued (Γ.pieceMap_middleChart hi).1
    (Γ.pieceMap_middleChart hj).1 (Γ.glued_middleChart hi hj)
  refine ⟨g, L, hg, hd, hdet, ?_⟩
  filter_upwards [hev, (Γ.middleDomain i).isOpen.mem_nhds (Γ.pieceMap_middleChart hi).1]
    with p ⟨hgp, hglue⟩ hp
  have : Γ.pieceIncl i ⟨p, hp⟩ = Γ.pieceIncl j ⟨g p, hgp⟩ :=
    Subtype.ext (Γ.pieceMap_eq_of_glued hp hgp hglue (by simp))
  rw [Function.comp_apply, Γ.middleChart_symm hp, this, middleChart_pieceIncl]

/-- A piece containing a given point of the middle surface. -/
lemma exists_mem_middleChart_source (x : Γ.middleSurface) :
    ∃ i, x ∈ (Γ.middleChart i).source := by
  obtain ⟨i, p, hp, hx⟩ := mem_iUnion.1 x.2
  exact ⟨i, by rw [middleChart_source]; exact ⟨⟨p, hp⟩, Subtype.ext hx⟩⟩

/-- The chosen piece at a point of the middle surface. -/
def middleIndex (x : Γ.middleSurface) : Γ.Vertex ⊕ Γ.Edge :=
  (Γ.exists_mem_middleChart_source x).choose

/-- A point lies in its chosen piece. -/
lemma mem_middleIndex_source (x : Γ.middleSurface) :
    x ∈ (Γ.middleChart (Γ.middleIndex x)).source :=
  (Γ.exists_mem_middleChart_source x).choose_spec

/-- The coordinates of the pieces make the middle surface a surface. -/
instance chartedSpaceMiddleSurface : ChartedSpace Plane Γ.middleSurface where
  atlas := range Γ.middleChart
  chartAt x := Γ.middleChart (Γ.middleIndex x)
  mem_chart_source := Γ.mem_middleIndex_source
  chart_mem_atlas _ := mem_range_self _

/-- The middle surface is smooth. -/
instance isManifoldMiddleSurface : IsManifold (𝓡 2) ∞ Γ.middleSurface := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  rintro p ⟨hp, hp'⟩
  obtain ⟨g, L, hg, -, -, hev⟩ := Γ.exists_middleChart_change
    ((Γ.middleChart i).map_target hp) hp'
  rw [(Γ.middleChart i).right_inv hp] at hev
  exact (hg.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The tangent coordinate change of the middle surface has positive determinant. -/
lemma det_tangentCoordChange_pos {x y : Γ.middleSurface} (hy : y ∈ (chartAt Plane x).source) :
    0 < LinearMap.det (tangentCoordChange (𝓡 2) y x y).toLinearMap := by
  obtain ⟨g, L, -, hd, hdet, hev⟩ := Γ.exists_middleChart_change (Γ.mem_middleIndex_source y) hy
  rw [tangentCoordChange_def]
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change 0 < LinearMap.det
    (fderiv ℝ (Γ.middleChart (Γ.middleIndex x) ∘ (Γ.middleChart (Γ.middleIndex y)).symm)
      (Γ.middleChart (Γ.middleIndex y) y)).toLinearMap
  rw [hev.fderiv_eq, hd.fderiv]
  exact hdet

/-- The orientation of the middle surface by its coordinates. -/
def middleOrientation : ManifoldOrientation (𝓡 2) Γ.middleSurface where
  orient _ := euclideanOrientation 2
  eventually_preserves x := by
    filter_upwards [(chartAt Plane x).open_source.mem_nhds (mem_chart_source Plane x)] with y hy
    exact (preservesOrientation_self_iff_det_pos _ _).2 (Γ.det_tangentCoordChange_pos hy)

end GraphModel

end Canon.Skein
