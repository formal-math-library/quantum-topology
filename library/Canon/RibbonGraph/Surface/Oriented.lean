/-
The oriented surface of an oriented atlas, as an object of the category of oriented surfaces.
-/
import Canon.FactorizationHomology.Surface
import Canon.RibbonGraph.Surface.Diagram
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.RibbonGraph.Surface.Oriented

/-!
# The oriented surface of an oriented atlas

A surface `M` whose atlas is oriented (`RibbonGraphB.IsOrientedAtlas`) has an orientation, the
one for which its charts preserve orientation, and so it is an oriented surface in the sense of
`FactorizationHomology.Surface`, the surfaces on which factorization homology is defined. The
construction changes the universe of the points, because the surfaces of factorization homology
with values in a category of large categories are taken in a higher universe.

## Main definitions

* `RibbonGraphB.orientedSurface M`: the surface `M` with the orientation of its oriented atlas,
  as a `FactorizationHomology.Surface`.
-/

open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RibbonGraphB

/-- The linear identification of `ℝ × ℝ` with the Euclidean plane that sends `(a, b)` to the
vector with coordinates `a` and `b`, in this order. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

section Lift

variable (M : Type v) [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The atlas of the copy `ULift M` of a surface `M` in a higher universe: its charts are the
charts of `M`, read through the bijection `ULift.down`. -/
@[reducible]
def liftChartedSpace : ChartedSpace (ℝ × ℝ) (ULift.{u} M) where
  atlas := {f | ∃ e ∈ atlas (ℝ × ℝ) M, f = Homeomorph.ulift.toOpenPartialHomeomorph ≫ₕ e}
  chartAt x := Homeomorph.ulift.toOpenPartialHomeomorph ≫ₕ chartAt (ℝ × ℝ) x.down
  mem_chart_source x := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.univ_inter, Set.mem_preimage]
    exact mem_chart_source (ℝ × ℝ) x.down
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ _, rfl⟩

omit [ChartedSpace (ℝ × ℝ) M] in
/-- The changes of charts of `ULift M` are those of `M`. -/
theorem lift_symm_trans (e e' : OpenPartialHomeomorph M (ℝ × ℝ)) :
    (Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e).symm ≫ₕ
      (Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e') = e.symm ≫ₕ e' := by
  refine OpenPartialHomeomorph.ext _ _ (fun x => rfl) (fun x => rfl) ?_
  ext x
  simp

/-- The copy `ULift M` of a manifold `M` is a manifold of the same smoothness. -/
theorem isManifold_lift (n : WithTop ℕ∞) [IsManifold 𝓘(ℝ, ℝ × ℝ) n M] :
    @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, ℝ × ℝ) n (ULift.{u} M) _ (liftChartedSpace M) := by
  let _ := liftChartedSpace.{u} M
  refine @IsManifold.mk' _ _ _ _ _ _ _ _ _ _ _ _ ⟨?_⟩
  rintro f f' ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  rw [lift_symm_trans]
  exact HasGroupoid.compatible he he'

/-- The atlas of the copy `ULift M` of a surface `M` with an oriented atlas is oriented. -/
theorem isOrientedAtlas_lift [IsOrientedAtlas M] :
    @IsOrientedAtlas (ULift.{u} M) _ (liftChartedSpace M) := by
  let _ := liftChartedSpace.{u} M
  refine ⟨?_⟩
  rintro f ⟨e, he, rfl⟩ f' ⟨e', he', rfl⟩ x hx
  rw [lift_symm_trans] at hx ⊢
  exact IsOrientedAtlas.det_pos e he e' he' x hx

end Lift

variable (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The oriented surface given by the oriented atlas of `M`, a Hausdorff and paracompact smooth
manifold modelled on the plane `ℝ × ℝ`, as a surface of `FactorizationHomology.Surface`, with
its points in the universe `max u v`.

Its points are those of `M`, as the type `ULift M`, and its charts are the charts of `M`, with
`(a, b)` in `ℝ × ℝ` read as the vector of the Euclidean plane with coordinates `a` and `b`, so
that the surface has no boundary. Its orientation is the one for which every chart of `M`
preserves orientation, from the surface to the Euclidean plane with its standard orientation,
`Manifold.Orientation.euclidean 2`; at each point it is read in the preferred chart there.

See more: standard textbooks
Convention: the orientation of a surface with an oriented atlas is the one that its charts carry over from the plane, where the basis `(1, 0)`, `(0, 1)` is positive; the points are lifted to the universe `max u v`, and the surface has no boundary. -/
def orientedSurface : FactorizationHomology.Surface.{max u v} false :=
  letI := liftChartedSpace.{u} M
  haveI := isManifold_lift.{u} M ∞
  haveI := isOrientedAtlas_lift.{u} M
  haveI : IsManifold 𝓘(ℝ, ℝ × ℝ) 1 (ULift.{u} M) := IsManifold.of_le (n := ∞) (by simp)
  { carrier := ULift.{u} M
    t2Space := Homeomorph.ulift.symm.t2Space
    paracompactSpace := Homeomorph.ulift.isClosedEmbedding.paracompactSpace
    model := ℝ × ℝ
    corners := 𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv
    range_corners := ⟨∅, by
      rw [ModelWithCorners.transContinuousLinearEquiv_range]
      simp⟩
    tangential :=
      { toFun := fun _ => (Manifold.Orientation.euclidean 2).toFun 0
        locally_const := fun x₀ => by
          filter_upwards [(chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)]
            with x hx
          let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
            Manifold.tangentCoordChangeEquiv
              (I := 𝓘(ℝ, ℝ × ℝ).transContinuousLinearEquiv planeEquiv) hx
          exact ⟨A, fun v => rfl,
            (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2
              (det_tangentCoordChange_pos planeEquiv hx)⟩ } }

end RibbonGraphB
