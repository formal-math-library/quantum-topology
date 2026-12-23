/-
The open ball spread over the levels of the trace of a surgery on the sphere.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TraceFilling
import Canon.Lemmas.TopManifold.DomainImage
import Canon.RozanskyWitten.Proofs.FramingDefect.Signature.TraceProfile

/-!
# The ball in the trace

The point `r • y` of the open ball goes to the point of the trace at the time `exitTime r (k y)`
over `y`, with `k` the weight of the tubes.  This is an open embedding, linear near the origin.

## Main definitions and results

* `ConjectureProofs.FramingDefect.traceBall g`
* `ConjectureProofs.FramingDefect.isOpenEmbedding_traceBall`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module
open BordismPresentation.Signature BordismPresentation.Signature.HandleCobordism
open Canon (coreCircle IsFramedSurgeryGluing SphereThree)
open Canon.Link.IsOpenTubeFamily (sphereTube)
open Schoenflies (sphereRetraction)

namespace ConjectureProofs.FramingDefect

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {N' : BordismB.ClosedOrientedManifold 3} {F : Canon.SpatialFramedLink}
  {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {σ' : Fin F.numComponents → Circle × ℂ → N'.carrier} {φ : SphereThree → N'.carrier}
  (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
    N'.toOther.orientation (sphereTube T) σ' φ)

/-- The point of the trace over a point of the handles and levels. -/
def traceInr (w : Carrier g) : (Filling.traceFilling g).carrier :=
  (Filling.ball.extendGluing (handleCobordism g)).inr w

/-- The point of the trace at a point of four-space. -/
def traceInl (x : E4) : (Filling.traceFilling g).carrier :=
  (Filling.ball.extendGluing (handleCobordism g)).inl x

theorem injective_traceInr : Injective (traceInr g) :=
  (Filling.ball.extendGluing (handleCobordism g)).inr_injective

theorem continuous_traceInr : Continuous (traceInr g) :=
  (Filling.ball.extendGluing (handleCobordism g)).continuous_inr

theorem continuous_traceInl : Continuous (traceInl g) :=
  (Filling.ball.extendGluing (handleCobordism g)).continuous_inl

/-- The origin is not over the handles and levels. -/
theorem traceInl_zero_ne (w : Carrier g) : traceInl g 0 ≠ traceInr g w := fun h => by
  obtain ⟨p, hp, -⟩ := (Filling.ball.inl_eq_inr_extend_iff (handleCobordism g)).1 h
  have hq : Real.exp p.1 • (p.2.val : E4) = 0 := (Filling.ball_endMap p.1 p.2).symm.trans hp
  have hn := congrArg norm hq
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_zero] at hn
  have h1 : ‖(p.2.val : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
  rw [h1, mul_one] at hn
  exact (Real.exp_pos _).ne' hn

/-- Below the time `-1` the levels are the polar coordinates of four-space. -/
theorem traceInr_level {u : ℝ} (hu : u ≤ -1) (y : SphereThree) :
    traceInr g (level g (u, y)) = traceInl g (Real.exp u • (y : E4)) := by
  have h : level g (u, y) = (handleCobordism g).inMap (u, y) := by
    show level g (u, y) = level g (-endProfile (-u), y)
    rw [isEndProfile_endProfile.eq_self _ (by linarith), neg_neg]
  exact ((congrArg (traceInr g) h).trans (Filling.ball.inr_inMap (handleCobordism g) (u, y))).trans
    (congrArg (traceInl g) (Filling.ball_endMap u y))

/-- The time and point over which a point of the ball goes. -/
def ballLevel (T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (x : E4) :
    ℝ × SphereThree :=
  (exitTime ‖x‖ (tubeWeight (L := F.toLink) T (sphereRetraction 3 x)), sphereRetraction 3 x)

open Classical in
/-- The point of the trace at a point of the ball. -/
def traceBall (x : E4) : (Filling.traceFilling g).carrier :=
  if x = 0 then traceInl g 0 else traceInr g (level g (ballLevel T x))

theorem traceBall_of_ne {x : E4} (hx : x ≠ 0) :
    traceBall g x = traceInr g (level g (ballLevel T x)) := by
  rw [traceBall, if_neg hx]

variable (hT : F.toLink.IsOpenTubeFamily T)

include hT in
/-- A time below the bound over a point is in the domain of the levels. -/
theorem mem_levelDomain_of_lt {u : ℝ} {y : SphereThree}
    (h : tubeWeight (L := F.toLink) T y < Real.exp (-u)) : (u, y) ∈ levelDomain g := by
  by_cases hy : y ∈ ⋃ i, coreCircle (sphereTube T i)
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
    rw [← hz, tubeWeight_sphereTube hT] at h
    refine .inl ?_
    have h2 : Real.exp 0 < Real.exp (-u) := by
      rw [Real.exp_zero]
      refine lt_trans ?_ h
      norm_num [coreWeight]
    linarith [Real.exp_lt_exp.1 h2]
  · exact .inr hy

include hT in
/-- A point of the ball off the origin goes below the bound. -/
theorem tubeWeight_lt_exp {x : E4} (hx : x ∈ ball (0 : E4) 1) :
    tubeWeight (L := F.toLink) T (sphereRetraction 3 x) < Real.exp (-(ballLevel T x).1) := by
  have hk := (tubeWeight_mem hT (sphereRetraction 3 x)).1
  have h1 := mem_ball_zero_iff.1 hx
  rw [show (ballLevel T x).1 = exitTime ‖x‖ _ from rfl, exitTime, neg_neg,
    Real.exp_log (exitGap_pos h1.le hk (.inl h1))]
  exact lt_max_of_lt_right (by linarith)

include hT in
/-- Near the origin the map is linear. -/
theorem traceBall_eq_of_norm_le {x : E4} (hx : ‖x‖ ≤ 1 / 4) :
    traceBall g x = traceInl g ((1 - ‖x‖)⁻¹ • x) := by
  by_cases h0 : x = 0
  · subst h0
    simp [traceBall]
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 h0
    have hk := (tubeWeight_mem hT (sphereRetraction 3 x)).2
    refine (traceBall_of_ne g h0).trans
      ((traceInr_level g (exitTime_le_neg_one hr hx hk) _).trans (congrArg (traceInl g) ?_))
    rw [exp_exitTime_of_le hr hx hk, Schoenflies.coe_sphereRetraction h0, smul_smul]
    congr 1
    field_simp

include hT in
/-- The map of the ball is continuous. -/
theorem continuousOn_traceBall : ContinuousOn (traceBall g) (ball (0 : E4) 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h0 : x = 0
  · subst h0
    refine ContinuousAt.congr (f := fun y => traceInl g ((1 - ‖y‖)⁻¹ • y))
      ((continuous_traceInl g).continuousAt.comp
        (((continuousAt_const.sub continuous_norm.continuousAt).inv₀ (by simp)).smul
          continuousAt_id)) ?_
    filter_upwards [closedBall_mem_nhds (0 : E4) (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    exact (traceBall_eq_of_norm_le g hT (mem_closedBall_zero_iff.1 hy)).symm
  · have h1 := mem_ball_zero_iff.1 hx
    have hret : ContinuousAt (sphereRetraction 3) x :=
      (Schoenflies.contMDiffAt_sphereRetraction h0).continuousAt
    have hlev : ContinuousAt (ballLevel (F := F) T) x := by
      refine ContinuousAt.prodMk ?_ hret
      exact ContinuousAt.comp (g := fun p : ℝ × ℝ => exitTime p.1 p.2)
        (f := fun y => (‖y‖, tubeWeight (L := F.toLink) T (sphereRetraction 3 y))) (x := x)
        (continuousAt_exitTime (norm_pos_iff.2 h0) h1.le
          (tubeWeight_mem hT (sphereRetraction 3 x)).1 (.inl h1))
        (continuous_norm.continuousAt.prodMk ((continuous_tubeWeight hT).continuousAt.comp hret))
    refine ContinuousAt.congr (f := fun y => traceInr g (level g (ballLevel T y))) ?_
      (eventually_ne_nhds h0 |>.mono fun y hy => (traceBall_of_ne g hy).symm)
    exact (continuous_traceInr g).continuousAt.comp (ContinuousAt.comp (g := level g)
      (f := ballLevel (F := F) T) (x := x) (isLocalDiffeomorphAt_level g
        (mem_levelDomain_of_lt g hT (tubeWeight_lt_exp hT hx))).contMDiffAt.continuousAt hlev)

include hT in
/-- The map of the ball is injective. -/
theorem injOn_traceBall : InjOn (traceBall g) (ball (0 : E4) 1) := by
  intro x hx x' hx' h
  by_cases h0 : x = 0 <;> by_cases h0' : x' = 0
  · rw [h0, h0']
  · rw [h0, traceBall_of_ne g h0', traceBall, if_pos rfl] at h
    exact absurd h (traceInl_zero_ne g _)
  · rw [h0', traceBall_of_ne g h0, traceBall, if_pos rfl] at h
    exact absurd h.symm (traceInl_zero_ne g _)
  · rw [traceBall_of_ne g h0, traceBall_of_ne g h0'] at h
    obtain ⟨hu, hy⟩ := Prod.ext_iff.1 (injOn_level g
      (mem_levelDomain_of_lt g hT (tubeWeight_lt_exp hT hx))
      (mem_levelDomain_of_lt g hT (tubeWeight_lt_exp hT hx')) (injective_traceInr g h))
    have hy' : sphereRetraction 3 x = sphereRetraction 3 x' := hy
    have hu' : exitTime ‖x‖ _ = exitTime ‖x'‖ _ := hu
    rw [hy'] at hu'
    have hr := exitTime_injOn (tubeWeight_mem hT _).1 ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hx⟩
      ⟨norm_pos_iff.2 h0', mem_ball_zero_iff.1 hx'⟩ hu'
    have he := congrArg Subtype.val hy'
    rw [Schoenflies.coe_sphereRetraction h0, Schoenflies.coe_sphereRetraction h0', hr] at he
    exact smul_right_injective E4 (inv_ne_zero (norm_ne_zero_iff.2 h0')) he

include hT in
/-- Below the bound every time over every point is the image of a point of the ball. -/
theorem level_mem_image_traceBall {u : ℝ} {y : SphereThree}
    (h : tubeWeight (L := F.toLink) T y < Real.exp (-u)) :
    traceInr g (level g (u, y)) ∈ traceBall g '' ball (0 : E4) 1 := by
  obtain ⟨r, hr, he⟩ := exists_exitTime_eq (tubeWeight_mem hT y).1 h
  have hn : ‖r • (y : E4)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.1 y.2, mul_one]
  have h0 : r • (y : E4) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact hr.1.ne hn
  refine ⟨r • (y : E4), mem_ball_zero_iff.2 (hn.trans_lt hr.2), ?_⟩
  rw [traceBall_of_ne g h0, ballLevel, hn, Schoenflies.sphereRetraction_smul hr.1,
    Schoenflies.sphereRetraction_coe, he]
  rfl

include hT in
/-- The map of the ball is an open embedding. -/
theorem isOpenEmbedding_traceBall :
    Topology.IsOpenEmbedding fun x : ↥(ball (0 : E4) 1) => traceBall g x := by
  have hc : Continuous fun x : ↥(ball (0 : E4) 1) => traceBall g x :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_traceBall g hT)
  have hi : Injective fun x : ↥(ball (0 : E4) 1) => traceBall g x := fun x y h =>
    Subtype.ext (injOn_traceBall g hT x.2 y.2 h)
  have : Nonempty ↥(ball (0 : E4) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  exact .of_continuous_injective_isOpenMap hc hi
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts
      (fun x => ⟨(isOpen_ball (x := (0 : E4))
        (ε := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _,
        mem_univ x⟩)
      (fun q => ⟨chartAt E4 q, mem_chart_source E4 q⟩) hc hi)

end ConjectureProofs.FramingDefect

end
