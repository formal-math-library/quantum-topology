import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlaneLoops
import Canon.Other.Proofs.Skein.Stated.Relations

/-!
# The round circle over the half plane

The exponential chart of the plane in the half plane is positive, so the round circle is a trivial
loop added to the empty tangle.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

open Closure

lemma isPositiveFrame_pair {v w : EuclideanSpace ℝ (Fin 2)} {g : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (h0 : g 0 = v) (h1 : g 1 = w) :
    IsPositiveFrame (euclideanOrientation 2) (fun i => g (Fin.cast finrank_euclideanSpace_fin i)) ↔
      0 < SmoothDisc.cross v w := by
  have e : g = ![v, w] := by
    funext i
    fin_cases i <;> simp [h0, h1]
  rw [e]
  exact SmoothDisc.isPositiveFrame_euclideanOrientation v w

lemma isPositivePlaneChart_expChart :
    IsPositivePlaneChart (ManifoldOrientation.halfSpace 2) expChart := by
  refine ⟨isOpenEmbedding_expChart, contMDiff_expChart, fun p => ?_⟩
  have hd : differential (𝓡 2) (𝓡∂ 2) expChart p = expChartDeriv p :=
    (hasMFDerivAt_expChart p).mfderiv
  simp only [hd]
  exact (isPositiveFrame_pair (g := fun j => expChartDeriv p (EuclideanSpace.single j (1 : ℝ)))
    rfl rfl).2
    (by simp [SmoothDisc.cross, Real.exp_pos])

lemma columnPiece_expChart (S : Set (EuclideanSpace ℝ (Fin 3))) :
    columnPiece (expChart ∘ Canon.Skein.planePoint) (1 / 2) (1 / 2) S = spacePoint '' S := rfl

lemma isColumn_expChart {K : Set (FramedPoint (EuclideanHalfSpace 2))}
    (hK : Disjoint (Bundle.TotalSpace.proj '' K) (spaceToThickening '' modelBox)) :
    IsColumn (expChart ∘ Canon.Skein.planePoint) modelBox (1 / 2) (1 / 2) K :=
  ⟨by norm_num, by norm_num, by norm_num, hK⟩

/-- The round circle as a stated tangle. -/
def smallCircleStated : StatedTangle (EuclideanHalfSpace 2) :=
  closedTangle smallCircle isVertical_smallCircle abs_height_smallCircle

lemma StatedTangle.support_empty {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    (StatedTangle.empty F).support = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  simp only [Tangle.support, mem_union, mem_iUnion] at hx
  rcases hx with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0

lemma StatedTangle.statedEnds_empty {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    (StatedTangle.empty F).statedEnds = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => p.1.elim0

lemma isStatedTrivialLoop_smallCircle :
    IsStatedTrivialLoop (ManifoldOrientation.halfSpace 2)
      (StatedTangle.empty (EuclideanHalfSpace 2)) smallCircleStated := by
  refine ⟨expChart, 1 / 2, 1 / 2, isPositivePlaneChart_expChart, ?_, ?_, ?_⟩
  · refine isColumn_expChart ?_
    rw [StatedTangle.support_empty, image_empty]
    exact empty_disjoint _
  · rw [smallCircleStated, support_closedTangle, StatedTangle.support_empty, empty_union,
      columnPiece_expChart,      smallCircle_image]
    have hsub : unknotModel ⊆ modelBox := by
      intro p hp i
      obtain ⟨h, h2⟩ := hp
      fin_cases i
      · show |p 0| < 1
        exact abs_lt.2 ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 1)]⟩
      · show |p 1| < 1
        exact abs_lt.2 ⟨by nlinarith [sq_nonneg (p 0)], by nlinarith [sq_nonneg (p 0)]⟩
      · show |p 2| < 1
        rw [h2]
        norm_num
    rw [inter_eq_left.2 hsub]
    rfl
  · rw [smallCircleStated, statedEnds_closedTangle, StatedTangle.statedEnds_empty]
    simp [columnEnds]

end Canon.Skein

end
