import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleSurfaceManifold

/-!
# The thickened middle surface inside the manifold

Raising the middle surface of a graph model along the heights of its balls and slabs embeds the
thickened surface in the manifold, preserving orientations.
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

namespace GraphModel

variable (Γ : GraphModel o)

/-- The point of the manifold over a point of the middle surface at a given height. -/
def thickMap (x : Γ.middleSurface × openUnitInterval) : M :=
  Γ.pieceMap (Γ.middleIndex x.1) (Γ.middleChart (Γ.middleIndex x.1) x.1) (2 * (x.2 : ℝ) - 1)

/-- A height of the thickening is at most one in absolute value after rescaling. -/
lemma abs_height_le (t : openUnitInterval) : |2 * (t : ℝ) - 1| ≤ 1 := by
  obtain ⟨h0, h1⟩ : (0 : ℝ) < t ∧ (t : ℝ) < 1 := t.2
  rw [abs_le]
  constructor <;> linarith

/-- The thickening map may be computed in any piece. -/
lemma thickMap_eq {i : Γ.Vertex ⊕ Γ.Edge} {x : Γ.middleSurface × openUnitInterval}
    (hi : x.1 ∈ (Γ.middleChart i).source) :
    Γ.thickMap x = Γ.pieceMap i (Γ.middleChart i x.1) (2 * (x.2 : ℝ) - 1) :=
  Γ.pieceMap_eq_of_glued (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source x.1)).1
    (Γ.pieceMap_middleChart hi).1 (Γ.glued_middleChart (Γ.mem_middleIndex_source x.1) hi)
    (abs_height_le x.2)

/-- The thickening map is injective. -/
theorem injective_thickMap : Function.Injective Γ.thickMap := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨hst, hglue⟩ := Γ.glued_of_pieceMap_eq
    (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source x)).1
    (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source y)).1 (abs_height_le s) (abs_height_le t) h
  obtain rfl : s = t := Subtype.ext (by linarith)
  have := Γ.pieceMap_eq_of_glued (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source x)).1
    (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source y)).1 hglue (h := 0) (by simp)
  rw [(Γ.pieceMap_middleChart (Γ.mem_middleIndex_source x)).2,
    (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source y)).2] at this
  rw [Subtype.ext this]

/-- The affine coordinates of space over a piece. -/
def pieceSpace (i : Γ.Vertex ⊕ Γ.Edge) (z : Plane × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  liftPlane z.1 (Γ.pieceScale i * (2 * z.2 - 1))

/-- The linear part of the affine coordinates of space over a piece. -/
def pieceLinear (i : Γ.Vertex ⊕ Γ.Edge) : Plane × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => liftPlane z.1 (2 * Γ.pieceScale i * z.2)
      map_add' := fun a b => by ext k; fin_cases k <;> simp [liftPlane] <;> ring
      map_smul' := fun c a => by ext k; fin_cases k <;> simp [liftPlane]; ring }

/-- The affine coordinates have the given linear part. -/
lemma hasFDerivAt_pieceSpace (i : Γ.Vertex ⊕ Γ.Edge) (z : Plane × ℝ) :
    HasFDerivAt (Γ.pieceSpace i) (Γ.pieceLinear i) z := by
  have h : Γ.pieceSpace i = fun w => liftPlane 0 (-Γ.pieceScale i) + Γ.pieceLinear i w := by
    funext w
    ext k
    fin_cases k <;> simp [pieceSpace, pieceLinear, liftPlane]; ring
  rw [h]
  exact ((Γ.pieceLinear i).hasFDerivAt).const_add _

/-- Near a point the thickening map is a chart followed by affine coordinates of space. -/
lemma thickMap_eventuallyEq (i : Γ.Vertex ⊕ Γ.Edge) {x : Γ.middleSurface × openUnitInterval}
    (hi : x.1 ∈ (Γ.middleChart i).source) :
    Γ.thickMap =ᶠ[𝓝 x] Γ.pieceBase i ∘ Γ.pieceSpace i ∘
      Prod.map (Γ.middleChart i) (Subtype.val : openUnitInterval → ℝ) := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((Γ.middleChart i).open_source.mem_nhds hi)] with y hy
  rw [Γ.thickMap_eq hy, Γ.pieceMap_eq_base]
  rfl

/-- The coordinates of a piece are smooth. -/
lemma contMDiffAt_middleChart {i : Γ.Vertex ⊕ Γ.Edge} {x : Γ.middleSurface}
    (hi : x ∈ (Γ.middleChart i).source) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (Γ.middleChart i) x :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (mem_range_self i : Γ.middleChart i ∈ atlas Plane Γ.middleSurface))).contMDiffAt
    ((Γ.middleChart i).open_source.mem_nhds hi)

/-- Space coordinates over a piece are smooth in the thickened plane. -/
lemma contDiff_pieceSpace (i : Γ.Vertex ⊕ Γ.Edge) : ContDiff ℝ ∞ (Γ.pieceSpace i) :=
  contDiff_euclidean.2 fun k => by fin_cases k <;> simp [pieceSpace, liftPlane] <;> fun_prop

/-- The thickening map is smooth. -/
theorem contMDiff_thickMap :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) I ∞ Γ.thickMap := fun x => by
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (Γ.thickMap_eventuallyEq _ (Γ.mem_middleIndex_source x.1))
  refine ((Γ.isPositiveEmbedding_pieceBase _).2.1 _).comp x ?_
  refine (contMDiff_iff_contDiff.2 (Γ.contDiff_pieceSpace _) _).comp x ?_
  exact ((Γ.contMDiffAt_middleChart (Γ.mem_middleIndex_source x.1)).comp x
    contMDiffAt_fst).prodMk_space
    ((contMDiff_subtype_val _).comp x contMDiffAt_snd)

/-- The thickening map preserves orientations. -/
theorem isOrientationPreserving_thickMap :
    IsOrientationPreserving (thickeningOrientation Γ.middleOrientation) o Γ.thickMap := fun x => by
  set i := Γ.middleIndex x.1
  have hi := Γ.mem_middleIndex_source x.1
  have hchart : HasMFDerivAt (𝓡 2) (𝓡 2) (Γ.middleChart i) x.1
      (ContinuousLinearMap.id ℝ Plane) := by
    have h := (contMDiffAt_extChartAt (I := 𝓡 2) (n := ∞) (x := x.1)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) x.2
      (ContinuousLinearMap.id ℝ ℝ) := by
    have h := (contMDiffAt_extChartAt (I := 𝓘(ℝ)) (n := ∞) (x := x.2)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  set z : Plane × ℝ := (Γ.middleChart i x.1, (x.2 : ℝ))
  have hspace : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Γ.pieceSpace i) z (Γ.pieceLinear i) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Γ.hasFDerivAt_pieceSpace i z).hasMFDerivAt
  have hbase := ((Γ.isPositiveEmbedding_pieceBase i).2.1.mdifferentiable (by simp)
    (Γ.pieceSpace i z)).hasMFDerivAt
  have hd : differential ((𝓡 2).prod 𝓘(ℝ)) I Γ.thickMap x =
      (differential (𝓡 3) I (Γ.pieceBase i) (Γ.pieceSpace i z)).comp
        ((Γ.pieceLinear i).comp
          ((ContinuousLinearMap.id ℝ Plane).prodMap (ContinuousLinearMap.id ℝ ℝ))) := by
    rw [differential, (Γ.thickMap_eventuallyEq i hi).mfderiv_eq]
    rw [(hbase.comp x (hspace.comp x (hchart.prodMap hval))).mfderiv, hchart.mfderiv,
      hval.mfderiv]
    rfl
  rw [hd]
  have hbase' := (Γ.isPositiveEmbedding_pieceBase i).preservesOrientation_differential
    (Γ.pieceSpace i z)
  rw [show Γ.thickMap x = Γ.pieceBase i (Γ.pieceSpace i z) from
    (Γ.thickMap_eventuallyEq i hi).self_of_nhds]
  refine PreservesOrientation.comp ?_ hbase'
  show PreservesOrientation _ (prodOrientation (euclideanOrientation 2)
    (heightOrientation.orient x.2)) _
  rw [heightOrientation_orient]
  refine preservesOrientation_plane_line (c := 2 * Γ.pieceScale i)
    (by linarith [Γ.pieceScale_pos i]) _ fun p t => ?_
  ext k
  fin_cases k <;> simp [pieceLinear, liftPlane]

end GraphModel

end Canon.Skein
