import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Models.ClosedBallRoundCircle
import Canon.Skein.HomotopicMulticurves
import Canon.Skein.MarkedSurfaceLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Skein.MarkedSurface.IsLoop`

* Examples in the closed unit disc, a compact oriented surface with boundary: the round circles
  of radius `0 < |r| < 1` about the centre are loops for any marked points; the boundary circle
  is a loop when no point is marked. Examples in the closed half-plane: the circles of radius
  one about `(a, 0)` with `1 < a`.
* A loop need not be injective: a loop on the circle traversed twice, `z ↦ x (z²)`, is a loop;
  so are the round circles of the disc and of the half-plane traversed twice.
* Non-examples: a constant map, whose differential vanishes; the boundary circle of the disc as
  soon as a point is marked, since it passes through every boundary point; in the half-plane,
  the circle about `(1, 0)` when its point of contact with the boundary line is marked.
* Properties: a loop is continuous, its image is compact, connected and disjoint from the marked
  points; it remains a loop when marked points are removed; the condition does not depend on the
  orientation.
* Link with the parametrised loops of `Skein.HomotopicMulticurves.MarkedCurve`, maps `ℝ → F` of
  period `1`: they are the loops on the circle, composed with `t ↦ exp (2 π i t)`.
-/

namespace Skein.MarkedSurface.LoopSanity

open Manifold
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B B' : Set F}
  {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] {x : C → F}

/-- A loop is a continuous map. -/
theorem continuous_of_isLoop {S : MarkedSurface F B} (h : S.IsLoop x) : Continuous x :=
  h.1.continuous

/-- The image of a loop is compact. -/
theorem isCompact_range_of_isLoop {S : MarkedSurface F B} (h : S.IsLoop x) :
    IsCompact (Set.range x) :=
  isCompact_range (continuous_of_isLoop h)

/-- The image of a loop is connected. -/
theorem isConnected_range_of_isLoop {S : MarkedSurface F B} (h : S.IsLoop x) :
    IsConnected (Set.range x) :=
  isConnected_range (continuous_of_isLoop h)

/-- A loop does not meet the marked points. -/
theorem disjoint_range_of_isLoop {S : MarkedSurface F B} (h : S.IsLoop x) :
    Disjoint (Set.range x) B := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, rfl⟩
  exact h.2.2 c

/-- A loop remains a loop when marked points are removed. -/
theorem isLoop_of_subset {S : MarkedSurface F B} (S' : MarkedSurface F B') (hB : B' ⊆ B)
    (h : S.IsLoop x) : S'.IsLoop x :=
  ⟨h.1, h.2.1, fun c hc => h.2.2 c (hB hc)⟩

/-- Being a loop does not depend on the orientation of the marked surface. -/
theorem isLoop_iff_of_marked (S S' : MarkedSurface F B) : S.IsLoop x ↔ S'.IsLoop x :=
  Iff.rfl

/-- A constant map is not a loop: its differential is zero. -/
theorem not_isLoop_const [Nonempty C] (S : MarkedSurface F B) (q : F) :
    ¬ S.IsLoop (fun _ : C => q) := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  have hinj := h.2.1 c
  rw [mfderiv_const] at hinj
  have h0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 :=
    hinj (a₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (a₂ := 0) rfl
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp) h0) 0
  simp at h1

end Properties

section Disc

open Manifold.ClosedBall

/-- The standard marked surface structure on the closed unit disc, for a finite set of points of
its boundary circle. -/
theorem nonempty_markedSurface_disc {B : Set (ClosedBall 2)} (hfin : B.Finite)
    (hB : ∀ p ∈ B, ‖p.val‖ = 1) : Nonempty (MarkedSurface (ClosedBall 2) B) :=
  ⟨⟨ClosedBall.orientation 2, hfin, fun p hp => (isBoundaryPoint_iff p).2 (hB p hp)⟩⟩

/-- **Example.** In the closed unit disc with any marked points, the round circle of radius
`0 < |r| < 1` about the centre is a loop. -/
theorem isLoop_roundCircle {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B) {r : ℝ}
    (hr : |r| < 1) (hr0 : r ≠ 0) : S.IsLoop (roundCircle r hr.le) := by
  refine ⟨contMDiff_roundCircle r hr.le, injective_mfderiv_roundCircle hr.le hr0, fun z hz => ?_⟩
  have h1 := (isBoundaryPoint_iff _).1 (S.subset_boundary hz)
  rw [norm_val_roundCircle] at h1
  exact hr.ne h1

/-- **Example.** The closed unit disc with one marked point on its boundary circle is a compact
marked surface in which the circle of radius `1 / 2` is a loop. -/
theorem exists_isLoop_disc_singleton (p : ClosedBall 2) (hp : ‖p.val‖ = 1) :
    ∃ S : MarkedSurface (ClosedBall 2) {p},
      S.IsLoop (roundCircle (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)) := by
  obtain ⟨S⟩ := nonempty_markedSurface_disc (Set.finite_singleton p) fun q hq => by
    rw [Set.mem_singleton_iff.1 hq]
    exact hp
  exact ⟨S, isLoop_roundCircle S (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)⟩

/-- **Example.** When no point is marked, the boundary circle of the closed unit disc is a
loop. -/
theorem isLoop_boundaryCircle (S : MarkedSurface (ClosedBall 2) ∅) :
    S.IsLoop (roundCircle 1 (by simp)) :=
  ⟨contMDiff_roundCircle 1 _, injective_mfderiv_roundCircle _ one_ne_zero, fun _ h => h⟩

/-- **Non-example.** As soon as a point is marked, the boundary circle of the closed unit disc
is not a loop: it passes through every point of the boundary, and the marked points lie there. -/
theorem not_isLoop_boundaryCircle {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B)
    (hB : B.Nonempty) : ¬ S.IsLoop (roundCircle 1 (by simp)) := by
  obtain ⟨p, hp⟩ := hB
  obtain ⟨z, hz⟩ := exists_roundCircle_one_eq p
    ((isBoundaryPoint_iff p).1 (S.subset_boundary hp))
  exact fun h => h.2.2 z (hz ▸ hp)

end Disc

section HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example.** In the closed half-plane with any marked points, the circle of radius one about
`(a, 0)` with `1 < a` is a loop. -/
theorem isLoop_halfPlane_roundCircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) {a : ℝ} (ha : 1 < a) :
    S.IsLoop (HalfPlane.roundCircle a ha.le) :=
  ⟨HalfPlane.contMDiff_roundCircle a ha.le, HalfPlane.injective_mfderiv_roundCircle a ha.le,
    fun z hz => HalfPlane.roundCircle_notMem_boundary ha z (S.subset_boundary hz)⟩

/-- **Non-example.** The circle of radius one about `(1, 0)` touches the boundary line of the
closed half-plane at the image of `-1`. When this point is marked, the circle is not a loop. -/
theorem not_isLoop_halfPlane_tangentCircle
    (S : MarkedSurface (EuclideanHalfSpace 2) {HalfPlane.roundCircle 1 le_rfl (-1)}) :
    ¬ S.IsLoop (HalfPlane.roundCircle 1 le_rfl) :=
  fun h => h.2.2 (-1) rfl

/-- **Example.** When no point is marked, the same circle is a loop, although it touches the
boundary line. -/
theorem isLoop_halfPlane_tangentCircle (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    S.IsLoop (HalfPlane.roundCircle 1 le_rfl) :=
  ⟨HalfPlane.contMDiff_roundCircle 1 le_rfl, HalfPlane.injective_mfderiv_roundCircle 1 le_rfl,
    fun _ h => h⟩

/-- **Non-example.** A constant map of the circle to the closed half-plane is not a loop. -/
theorem not_isLoop_halfPlane_const (S : MarkedSurface (EuclideanHalfSpace 2) ∅) :
    ¬ S.IsLoop (fun _ : Circle => HalfPlane.roundCircle 1 le_rfl 1) :=
  not_isLoop_const S _

end HalfPlane

section Link

open HomotopicMulticurves

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The vector space of the closed half-plane has dimension two. -/
theorem fact_finrank_halfPlane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_halfPlane

omit [T2Space F] [SecondCountableTopology F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Rescaling the parameter of a curve by a non-zero factor keeps its velocity non-zero. -/
theorem mfderiv_comp_mul_ne_zero {γ : ℝ → F} {a t : ℝ} (ha : a ≠ 0)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ (a * t)) (h : mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (a * t) ≠ 0) :
    mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun s => γ (a * s)) t ≠ 0 := by
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have hLt : ∀ s, L s = a * s := fun s => by simp [L]
  have hL : (fun s => γ (a * s)) = γ ∘ L := funext fun s => by rw [Function.comp_apply, hLt]
  have hγ' : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ (L t) := by rw [hLt]; exact hγ
  have hcomp : mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ ∘ L) t =
      (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (L t)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) L t) :=
    mfderiv_comp t hγ' L.mdifferentiableAt
  rw [hL, hcomp, L.mfderiv_eq, hLt]
  intro h0
  apply h
  refine ContinuousLinearMap.ext fun (v : ℝ) => ?_
  have h2 : L (a⁻¹ * v) = v := by rw [hLt, mul_inv_cancel_left₀ ha]
  have h1 : (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ (a * t)) (L (a⁻¹ * v)) = 0 :=
    congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (a⁻¹ * v)) h0
  rw [h2] at h1
  exact h1

/-- **Link with `MarkedCurve`.** A parametrised loop of `Skein.HomotopicMulticurves.MarkedCurve`, a
map `ℝ → F` of period `1`, descends along `t ↦ exp (2 π i t)` to a loop on the circle. -/
theorem isLoop_circleDescent_of_markedCurve (c : MarkedCurve (𝓡∂ 2) F B)
    (hc : c.loop = true) (S : MarkedSurface F B) :
    S.IsLoop (circleDescent fun t => c.toFun (t / (2 * π))) := by
  have hclosed : c.loop = true := hc
  have hpi : (2 * π) ≠ 0 := by positivity
  have hper : Function.Periodic (fun t => c.toFun (t / (2 * π))) (2 * π) := fun t => by
    have h1 : (t + 2 * π) / (2 * π) = t / (2 * π) + 1 := by field_simp
    change c.toFun ((t + 2 * π) / (2 * π)) = c.toFun (t / (2 * π))
    rw [h1]
    exact c.2.1 hclosed _
  have hsm : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun := by
    have h1 : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (MarkedCurve.domain c.loop) := c.2.2.2.1
    rw [hclosed, MarkedCurve.domain, if_pos rfl, contMDiffOn_univ] at h1
    exact h1
  have hne : ∀ t, mfderiv 𝓘(ℝ) (𝓡∂ 2) c.toFun t ≠ 0 := fun t => by
    have h1 : t ∈ MarkedCurve.domain c.loop → mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun
        (MarkedCurve.domain c.loop) t ≠ 0 := c.2.2.2.2.1 t
    rw [hclosed, MarkedCurve.domain, if_pos rfl, mfderivWithin_univ] at h1
    exact h1 (Set.mem_univ t)
  have hγ : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => c.toFun (t / (2 * π))) :=
    hsm.comp (contDiff_id.div_const (2 * π)).contMDiff
  have hdesc := contMDiff_circleDescent hγ hper
  refine ⟨hdesc, fun z => ?_, fun z => c.2.2.2.2.2.2 _ (Or.inl hclosed)⟩
  rw [← Circle.exp_arg z]
  refine injective_mfderiv_of_comp_circleExp ((hdesc _).mdifferentiableAt (by simp)) ?_
  have hcomp : (circleDescent (fun t => c.toFun (t / (2 * π))) ∘ Circle.exp) =
      fun s => c.toFun ((2 * π)⁻¹ * s) :=
    funext fun t => (circleDescent_exp hper t).trans (by rw [div_eq_inv_mul])
  rw [hcomp]
  exact mfderiv_comp_mul_ne_zero (inv_ne_zero hpi) ((hsm _).mdifferentiableAt (by simp)) (hne _)

/-- **Link with `MarkedCurve`.** Conversely a loop on the circle gives, along
`t ↦ exp (2 π i t)`, a parametrised loop of period `1`. -/
theorem exists_markedCurve_of_isLoop (S : MarkedSurface F B) {x : Circle → F} (h : S.IsLoop x) :
    ∃ c : MarkedCurve (𝓡∂ 2) F B, c.loop = true ∧
      ∀ t, c.toFun t = x (Circle.exp (2 * π * t)) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hsm : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (x ∘ Circle.exp) := h.1.comp contMDiff_circleExp
  have hsm' : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => x (Circle.exp (2 * π * t))) :=
    hsm.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨⟨(true, fun t => x (Circle.exp (2 * π * t))), fun _ t => ?_,
    fun h0 => absurd h0 (by simp), hsm'.contMDiffOn, fun t _ => ?_,
    fun h0 => absurd h0 (by simp), fun t _ => h.2.2 _⟩, rfl, fun t => rfl⟩
  · change x (Circle.exp (2 * π * (t + 1))) = x (Circle.exp (2 * π * t))
    rw [mul_add, mul_one, Circle.periodic_exp]
  · rw [MarkedCurve.domain, if_pos rfl, mfderivWithin_univ]
    exact mfderiv_comp_mul_ne_zero (γ := x ∘ Circle.exp) hpi
      ((hsm _).mdifferentiableAt (by simp))
      (mfderiv_comp_circleExp_ne_zero ((h.1 _).mdifferentiableAt (by simp)) (h.2.1 _))

end Link

section DoubledCircle

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- **A loop need not be injective.** A loop on the circle traversed twice, `z ↦ x (z²)`, is
again a loop, and it takes the same value at `1` and at `exp (π i) = -1`: a loop is an immersion
of a closed one-manifold and not an embedding. -/
theorem isLoop_comp_square {S : MarkedSurface F B} {x : Circle → F} (h : S.IsLoop x) :
    S.IsLoop (fun z : Circle => x (z * z)) ∧ ¬ Function.Injective fun z : Circle => x (z * z) := by
  have hcomp : ((fun z : Circle => x (z * z)) ∘ Circle.exp) = fun s => (x ∘ Circle.exp) (2 * s) :=
    funext fun t => by
      change x (Circle.exp t * Circle.exp t) = x (Circle.exp (2 * t))
      rw [two_mul, Circle.exp_add]
  have hsm : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (fun z : Circle => x (z * z)) := by
    have h1 : (fun z : Circle => x (z * z)) =
        circleDescent (fun s => (x ∘ Circle.exp) (2 * s)) := by
      rw [← hcomp, circleDescent_comp_exp]
    rw [h1]
    refine contMDiff_circleDescent ?_ fun t => ?_
    · exact (h.1.comp contMDiff_circleExp).comp (contDiff_const.mul contDiff_id).contMDiff
    · rw [mul_add, Function.comp_apply, Circle.exp_add, show 2 * (2 * π) = 2 * π + 2 * π by ring,
        Circle.exp_add, Circle.exp_two_pi, mul_one, mul_one]
      rfl
  refine ⟨⟨hsm, fun z => ?_, fun z => h.2.2 _⟩, fun hinj => ?_⟩
  · rw [← Circle.exp_arg z]
    refine injective_mfderiv_of_comp_circleExp ((hsm _).mdifferentiableAt (by simp)) ?_
    rw [hcomp]
    exact mfderiv_comp_mul_ne_zero two_ne_zero
      (((h.1.comp contMDiff_circleExp) _).mdifferentiableAt (by simp))
      (mfderiv_comp_circleExp_ne_zero ((h.1 _).mdifferentiableAt (by simp)) (h.2.1 _))
  · have h1 : Circle.exp π = Circle.exp 0 := hinj (by
      change x (Circle.exp π * Circle.exp π) = x (Circle.exp 0 * Circle.exp 0)
      rw [← Circle.exp_add, ← Circle.exp_add, add_zero, ← two_mul, Circle.exp_two_pi,
        Circle.exp_zero])
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h2
    rw [Complex.exp_pi_mul_I] at h2
    norm_num at h2

open Manifold.ClosedBall in
/-- **Example.** In the closed unit disc the round circle of radius `0 < |r| < 1` traversed
twice, `z ↦ r z²`, is a loop that is not injective. -/
theorem isLoop_doubledCircle {B : Set (ClosedBall 2)} (S : MarkedSurface (ClosedBall 2) B) {r : ℝ}
    (hr : |r| < 1) (hr0 : r ≠ 0) :
    S.IsLoop (fun z : Circle => roundCircle r hr.le (z * z)) ∧
      ¬ Function.Injective fun z : Circle => roundCircle r hr.le (z * z) :=
  isLoop_comp_square (isLoop_roundCircle S hr hr0)

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology in
/-- **Example.** In the closed half-plane the circle of radius one about `(a, 0)` with `1 < a`
traversed twice is a loop that is not injective. -/
theorem isLoop_halfPlane_doubledCircle {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) {a : ℝ} (ha : 1 < a) :
    S.IsLoop (fun z : Circle => HalfPlane.roundCircle a ha.le (z * z)) ∧
      ¬ Function.Injective fun z : Circle => HalfPlane.roundCircle a ha.le (z * z) :=
  isLoop_comp_square (isLoop_halfPlane_roundCircle S ha)

end DoubledCircle

end Skein.MarkedSurface.LoopSanity
