/-
The ball with one suture mapped into `S¹ × S` for surfaces `S`.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Manifold.Period
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Models.BallDrum
import Canon.Sutured.Models.ClosedReducible

/-!
# The ball as a product of a disc and an arc in `S¹ × S`

A smooth embedded plane `e : ℂ → S` in a surface turns the drum coordinates of the ball into a map
to `S¹ × S`, height `t` going to `exp (π i t)`.  It is smooth off the two corner circles, with
invertible differential, and minus the projection to the circle increases outwards on the upper
cap.

## Main definitions

* `Sutured.Test.CircleTimes S`: `S¹ × S` over the half-space.
* `Sutured.Test.drumSmoothSet`: the ball less the corner circles.
* `Sutured.Test.ballInclusion`: the map of the ball.
-/

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology Metric

noncomputable section

/-- The product of the circle and a surface, charted over the half-space. -/
abbrev CircleTimes (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] : Type :=
  EuclideanProdOverHalfSpace circleSphereCoord circleSphereCoord_inr_zero (Circle × S)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The point with the given coordinates. -/
def circleTimesMk (p : Circle × S) : CircleTimes S :=
  EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero _ ∞ p

/-- The two coordinates of a point. -/
def circleTimesCoord (y : CircleTimes S) : Circle × S :=
  (EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero _ ∞).symm y

@[simp] theorem circleTimesCoord_mk (p : Circle × S) : circleTimesCoord (circleTimesMk p) = p :=
  (EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero
    (Circle × S) ∞).symm_apply_apply p

@[simp] theorem circleTimesMk_coord (y : CircleTimes S) : circleTimesMk (circleTimesCoord y) = y :=
  (EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero
    (Circle × S) ∞).apply_symm_apply y

theorem circleTimesMk_injective : Function.Injective (circleTimesMk (S := S)) :=
  Function.LeftInverse.injective circleTimesCoord_mk

theorem contMDiff_circleTimesMk :
    ContMDiff ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (circleTimesMk (S := S)) :=
  (EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero _ ∞).contMDiff

theorem contMDiff_circleTimesCoord :
    ContMDiff (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ (circleTimesCoord (S := S)) :=
  (EuclideanProdOverHalfSpace.diffeomorph circleSphereCoord circleSphereCoord_inr_zero _
    ∞).symm.contMDiff

/-- The map of the drum. -/
def drumInclusion (e : ℂ → S) (p : ℂ × ℝ) : CircleTimes S :=
  circleTimesMk (Circle.exp (Real.pi * p.2), e p.1)

/-- The map of the ball. -/
def ballInclusion (e : ℂ → S) (x : ClosedBall 3) : CircleTimes S :=
  drumInclusion e (drumCoord x.val)

/-- The function dual to `{-1} × S`. -/
def ballDual (y : CircleTimes S) : ℂ :=
  -((circleTimesCoord y).1 : ℂ)

variable {e : ℂ → S}

theorem contMDiff_drumInclusion (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e) :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞ (drumInclusion e) := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 1) ∞ fun p : ℂ × ℝ => Circle.exp (Real.pi * p.2) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 2) ∞ fun p : ℂ × ℝ => e p.1 :=
    he.comp contDiff_fst.contMDiff
  exact contMDiff_circleTimesMk.comp (h1.prodMk h2)

theorem contMDiff_ballDual : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (ballDual (S := S)) :=
  ((ContinuousLinearMap.id ℝ ℂ).contDiff.neg.contMDiff).comp
    (contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_circleTimesCoord))

theorem ballDual_drumInclusion (p : ℂ × ℝ) :
    ballDual (drumInclusion e p) = -Complex.exp ((Real.pi * p.2 : ℝ) * Complex.I) := by
  simp [ballDual, drumInclusion, Circle.coe_exp]

/-- The differential of the map of the drum has no kernel. -/
theorem injective_mfderiv_drumInclusion (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e)
    (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) e z)) (p : ℂ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (drumInclusion e) p) := by
  set L := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (drumInclusion e) p
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) (drumInclusion e) p :=
    (contMDiff_drumInclusion he).mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 2) (fun y : CircleTimes S => (circleTimesCoord y).2)
      (drumInclusion e p) :=
    (contMDiff_snd.comp contMDiff_circleTimesCoord).mdifferentiableAt (by simp)
  have hdual : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ) (ballDual (S := S)) (drumInclusion e p) :=
    contMDiff_ballDual.mdifferentiableAt (by simp)
  have hB := mfderiv_comp p hsnd hd
  have hA := mfderiv_comp p hdual hd
  have hB' : ((fun y : CircleTimes S => (circleTimesCoord y).2) ∘ drumInclusion e) =
      e ∘ (Prod.fst : ℂ × ℝ → ℂ) := by
    funext q; simp [drumInclusion]
  rw [hB', mfderiv_comp p (he.mdifferentiableAt (by simp))
    ((contDiff_fst (n := ∞)).contMDiff.mdifferentiableAt (by simp))] at hB
  have hA' : (ballDual ∘ drumInclusion e) =
      fun q : ℂ × ℝ => -Complex.exp ((Real.pi * q.2 : ℝ) * Complex.I) := by
    funext q; exact ballDual_drumInclusion q
  rw [hA'] at hA
  refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
  have h1 := DFunLike.congr_fun hB w
  have h2 := DFunLike.congr_fun hA w
  replace h1 := h1.trans ((congrArg (fun v => mfderiv (𝓡∂ 3) (𝓡∂ 2)
    (fun y : CircleTimes S => (circleTimesCoord y).2) (drumInclusion e p) v) hw).trans (map_zero _))
  replace h2 := h2.trans ((congrArg (fun v => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ)
    (ballDual (S := S)) (drumInclusion e p) v) hw).trans (map_zero _))
  have hfst : w.1 = 0 := by
    have := (injective_iff_map_eq_zero _).1 (hi p.1) _ h1
    rw [mfderiv_eq_fderiv, fderiv_fst] at this
    exact this
  have hexp : HasFDerivAt (fun q : ℂ × ℝ => -Complex.exp ((Real.pi * q.2 : ℝ) * Complex.I))
      (-((Complex.exp ((Real.pi * p.2 : ℝ) * Complex.I)) •
        ((Complex.ofRealCLM.comp (Real.pi • ContinuousLinearMap.snd ℝ ℂ ℝ)).smulRight
          Complex.I))) p := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_mul Real.pi)).mul_const Complex.I).cexp.neg
    refine h.congr_fderiv ?_
    ext q <;> simp [mul_comm]
  rw [mfderiv_eq_fderiv, hexp.fderiv] at h2
  have h2' : -(Complex.exp ((Real.pi * p.2 : ℝ) * Complex.I) •
      (((Real.pi • w.2 : ℝ) : ℂ) • Complex.I)) = 0 := h2
  refine Prod.ext hfst ?_
  show w.2 = (0 : ℝ)
  simpa [Real.pi_ne_zero, Complex.exp_ne_zero, Complex.I_ne_zero] using h2' 

/-- The corners of the ball with one suture are the two circles at height `± 1 / √2`. -/
theorem mem_edgeCircles_iff (x : ClosedBall 3) :
    x ∈ (⋃ i, ballSutured.collar i '' {p | p.2 = 1 ∨ p.2 = -1}) ↔ drumDisc x.val = 0 := by
  rw [drumDisc_eq_zero_iff x.norm_val_le]
  constructor
  · intro h
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    have hS : Real.sqrt (1 + p.2 ^ 2) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by positivity)]; rcases hp with h | h <;> simp [h] <;> norm_num [Real.sq_sqrt]
    have hc : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
      rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
    have h2 : p.2 ^ 2 = 1 := by rcases hp with h | h <;> simp [h]
    constructor
    · show (bandPoint p) 0 ^ 2 + (bandPoint p) 1 ^ 2 = 1 / 2
      simp [bandPoint, mul_pow, hS]
      linarith
    · show (bandPoint p) 2 ^ 2 = 1 / 2
      simp [bandPoint, mul_pow, h2]
      norm_num
  · rintro ⟨h1, h2⟩
    have hs : ‖x.val‖ = 1 := norm_eq_one_of_sum_sq (by unfold drumRadiusSq at h1; linarith)
    have hw : (⟨Real.sqrt 2 * x.val 0, Real.sqrt 2 * x.val 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm]
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num)]
      unfold drumRadiusSq at h1; linarith
    refine mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (⟨_, hw⟩, Real.sqrt 2 * x.val 2), ?_, ?_⟩
    · refine sq_eq_one_iff.1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), h2]; norm_num
    · refine ClosedBall.ext ?_
      have : Real.sqrt (1 + (Real.sqrt 2 * x.val 2) ^ 2) = Real.sqrt 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), h2]; norm_num
      show bandPoint _ = _
      ext i
      fin_cases i <;> simp [bandPoint, this]

/-- The ball less the two circles on which the caps meet the band. -/
def drumSmoothSet : Set (ClosedBall 3) :=
  (⋃ i, ballSutured.collar i '' {p | p.2 = 1 ∨ p.2 = -1})ᶜ

theorem drumDisc_pos {x : ClosedBall 3} (hx : x ∈ drumSmoothSet) : 0 < drumDisc x.val :=
  lt_of_le_of_ne (drumDisc_nonneg x.norm_val_le) fun h => hx ((mem_edgeCircles_iff x).2 h.symm)

theorem contMDiffAt_drumCoord {x : ClosedBall 3} (hx : x ∈ drumSmoothSet) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y : ClosedBall 3 => drumCoord y.val) x :=
  (contDiffAt_drumCoord (drumDisc_pos hx) (drumDen_pos x.norm_val_le)).contMDiffAt.comp x
    (ClosedBall.contMDiff_val x)

theorem contMDiffAt_ballInclusion (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e) {x : ClosedBall 3}
    (hx : x ∈ drumSmoothSet) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (ballInclusion e) x :=
  ((contMDiff_drumInclusion he).contMDiffAt).comp x (contMDiffAt_drumCoord hx)

theorem bijective_mfderiv_ballInclusion (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e)
    (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) e z)) {x : ClosedBall 3}
    (hx : x ∈ drumSmoothSet) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (ballInclusion e) x) := by
  have hc : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) (fun y : ClosedBall 3 => drumCoord y.val) x :=
    (contMDiffAt_drumCoord hx).mdifferentiableAt (by simp)
  have hb : ‖(drumCoord x.val).1‖ ^ 2 < 2 :=
    lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) (norm_drumBase_le x.norm_val_le)) one_lt_two
  have hP : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) drumPoint
      (drumCoord x.val) := ((contDiffAt_drumPoint hb).differentiableAt (by simp)).mdifferentiableAt
  have hval : (drumPoint ∘ fun y : ClosedBall 3 => drumCoord y.val) = ClosedBall.val :=
    funext fun y => drumPoint_drumCoord y.norm_val_le
  have h1 := mfderiv_comp x hP hc
  rw [hval] at h1
  have hinj : Function.Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) (fun y : ClosedBall 3 => drumCoord y.val) x) := fun v w h =>
    (ClosedBall.bijective_mfderiv_val x).1
      ((DFunLike.congr_fun h1 v).trans ((congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) drumPoint (drumCoord x.val)) h).trans
        (DFunLike.congr_fun h1 w).symm))
  have h2 := mfderiv_comp x ((contMDiff_drumInclusion he).mdifferentiableAt (by simp)) hc
  have hI : Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (ballInclusion e) x) := by
    rw [show ballInclusion e = drumInclusion e ∘ fun y : ClosedBall 3 => drumCoord y.val from rfl,
      h2]
    exact (injective_mfderiv_drumInclusion he hi _).comp hinj
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (ballInclusion e) x).toLinearMap
  exact ⟨hI, (LinearMap.injective_iff_surjective (f := D)).1 hI⟩

theorem isPreconnected_compl_corners : IsPreconnected drumSmoothSet := by
  set O : Set (ClosedBall 3) := {y | ‖y.val‖ < 1} with hO
  have hOe : O = ClosedBall.val ⁻¹' ball 0 1 := by ext; simp [hO]
  have hsub : O ⊆ drumSmoothSet := fun y hy h => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    exact lt_irrefl _ (lt_of_le_of_lt (norm_bandPoint p).ge hy)
  have hpre : IsPreconnected O := by
    rw [hOe, ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset]
    · exact (convex_ball _ _).isPreconnected
    · exact fun v hv => ⟨ClosedBall.mk v (mem_ball_zero_iff.1 hv).le, rfl⟩
  refine hpre.subset_closure hsub fun y _ => ?_
  have hc : Continuous fun s : ℝ => ClosedBall.mk ((max (-1) (min 1 s)) • y.val) (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_one₀ (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
        (norm_nonneg _) y.norm_val_le) :=
    Continuous.subtype_mk (by fun_prop) _
  have h1 := hc.continuousWithinAt (s := Iio 1) (x := 1)
  have hy : ClosedBall.mk ((max (-1) (min 1 (1:ℝ))) • y.val) (by simp [y.norm_val_le]) = y :=
    ClosedBall.ext (by simp [ClosedBall.mk, ClosedBall.val])
  rw [← hy]
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  show ‖(max (-1) (min 1 s)) • y.val‖ < 1
  rw [min_eq_right hs.2.le, max_eq_right (by linarith [hs.1]), norm_smul, Real.norm_eq_abs,
    abs_of_pos hs.1]
  nlinarith [hs.1, hs.2, y.norm_val_le, norm_nonneg y.val]

/-- One of the two orientations of `S¹ × S` agrees with that of the ball. -/
theorem exists_orientation_ballInclusion (oY : Manifold.Orientation (𝓡∂ 3) (CircleTimes S))
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e)
    (hi : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) e z)) :
    ∃ o' : Manifold.Orientation (𝓡∂ 3) (CircleTimes S), (o' = oY ∨ o' = -oY) ∧
      ∀ x ∈ drumSmoothSet,
        (ClosedBall.orientation 3).PreservesAt o' (ballInclusion e) x := by
  have h0 : ClosedBall.mk (n := 3) 0 (by simp) ∈ drumSmoothSet := fun h => by
    have := (mem_edgeCircles_iff _).1 h
    simp [drumDisc, drumRadiusSq, ClosedBall.mk, ClosedBall.val] at this
  have hf := fun x hx => (contMDiffAt_ballInclusion (e := e) he (x := x) hx).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hb := fun x hx => bijective_mfderiv_ballInclusion he hi (x := x) hx
  rcases Orientation.preservesAt_or_neg (ClosedBall.orientation 3) oY (hb _ h0) with h | h
  · exact ⟨oY, Or.inl rfl, fun x hx =>
      h.of_isPreconnected isPreconnected_compl_corners hf hb h0 hx⟩
  · exact ⟨-oY, Or.inr rfl, fun x hx =>
      h.of_isPreconnected isPreconnected_compl_corners hf hb h0 hx⟩

theorem angularForm_apply {N : Type*} [TopologicalSpace N] {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN N] (F : N → ℂ) (x : N) (ν : TangentSpace J x) :
    Manifold.angularForm J F x (fun _ => ν) =
      (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (F x)) * mvfderiv J F x ν).im :=
  rfl

theorem angularForm_comp {N : Type*} [TopologicalSpace N] {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN N] {g : N → CircleTimes S} {x : N}
    (hg : MDifferentiableAt J (𝓡∂ 3) g x) (ν : TangentSpace J x) :
    Manifold.angularForm (𝓡∂ 3) ballDual (g x) (fun _ => mfderiv J (𝓡∂ 3) g x ν) =
      Manifold.angularForm J (ballDual ∘ g) x (fun _ => ν) := by
  have h := DFunLike.congr_fun (mfderiv_comp x
    (contMDiff_ballDual.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ)
      (ballDual (S := S)) (g x)) hg) ν
  rw [angularForm_apply, angularForm_apply]
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (ballDual (g x))) * z).im) h.symm

theorem angularForm_neg_exp {N : Type*} [TopologicalSpace N] {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN N] {h : N → ℝ} {x : N} (hh : MDifferentiableAt J 𝓘(ℝ, ℝ) h x)
    (ν : TangentSpace J x) :
    Manifold.angularForm J (fun y => -Complex.exp ((Real.pi * h y : ℝ) * Complex.I)) x
        (fun _ => ν) = mvfderiv J h x ν / 2 := by
  have hF : HasDerivAt (fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I))
      (-(Complex.exp ((Real.pi * h x : ℝ) * Complex.I) * (Real.pi * Complex.I))) (h x) := by
    have := (((hasDerivAt_id (h x)).const_mul Real.pi).ofReal_comp.mul_const Complex.I).cexp.neg
    simp only [id_eq, mul_one] at this
    exact this
  have hFm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I)) (h x) :=
    (hF.differentiableAt : DifferentiableAt ℝ
      (fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I)) (h x)).mdifferentiableAt
  have hcomp := DFunLike.congr_fun (mfderiv_comp x hFm hh) ν
  rw [angularForm_apply]
  have hv : mvfderiv J (fun y => -Complex.exp ((Real.pi * h y : ℝ) * Complex.I)) x ν =
      mvfderiv J h x ν •
        (-(Complex.exp ((Real.pi * h x : ℝ) * Complex.I) * (Real.pi * Complex.I))) := by
    refine hcomp.trans ?_
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I)) (h x)
      (mvfderiv J h x ν) = _
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I)) (h x)
      (mvfderiv J h x ν) = _
    rw [hF.hasFDerivAt.fderiv]
    rfl
  rw [hv]
  simp [Complex.exp_re, Complex.exp_im]
  field_simp
  linear_combination mvfderiv J h x ν * Real.sin_sq_add_cos_sq (Real.pi * h x)

theorem ballDual_regular (y : CircleTimes S) :
    Manifold.angularForm (𝓡∂ 3) ballDual y ≠ 0 := by
  obtain ⟨⟨w, s⟩, rfl⟩ : ∃ p, circleTimesMk p = y := ⟨_, circleTimesMk_coord y⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective w
  set c : ℝ → CircleTimes S := fun t => circleTimesMk (Circle.exp (Real.pi * t), s)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    contMDiff_circleTimesMk.comp
      ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
        contMDiff_const)
  have hca : c (a / Real.pi) = circleTimesMk (Circle.exp a, s) := by
    simp [c, mul_div_cancel₀ a Real.pi_ne_zero]
  rw [← hca]
  intro h
  have h1 := angularForm_comp (hc.mdifferentiableAt (by simp) (x := a / Real.pi)) (1 : ℝ)
  have h2 : (ballDual ∘ c) = fun t : ℝ => -Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
    funext t; simp [c, ballDual, Circle.coe_exp]
  have h3 := angularForm_neg_exp (J := 𝓘(ℝ, ℝ))
    (mdifferentiableAt_id : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (a / Real.pi)) (1 : ℝ)
  have h4 : mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (a / Real.pi) (1 : ℝ) = 1 := by
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (a / Real.pi)) (1 : ℝ) = (1 : ℝ)
    rw [mfderiv_id]
    rfl
  rw [h2] at h1
  rw [h] at h1
  have h5 : (0 : ℝ) = 1 / 2 := h1.trans (h3.trans (by rw [h4]))
  norm_num at h5

/-- Along the upper cap the height increases outwards. -/
theorem mvfderiv_drumHeight_pos {x : ClosedBall 3} (hx : x ∈ cap 1)
    (hc : x ∈ drumSmoothSet) (ν : TangentSpace (𝓡∂ 3) x)
    (hν : Manifold.IsOutwardPointing (𝓡∂ 3) x ν) :
    0 < mvfderiv (𝓡∂ 3) (fun y : ClosedBall 3 => drumHeight y.val) x ν := by
  set v := x.val with hv
  set w := mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → EuclideanSpace ℝ (Fin 3)) x ν with hw
  have hvw : 0 < ⟪w, v⟫ := (ClosedBall.isOutwardPointing_iff_inner_pos hx.1 ν).1 hν
  have hD := drumDisc_pos hc
  have hQ := drumDen_pos x.norm_val_le
  have ht : DifferentiableAt ℝ drumHeight v :=
    (contDiffAt_drumHeight hD hQ).differentiableAt (by simp)
  have hcomp : mvfderiv (𝓡∂ 3) (fun y : ClosedBall 3 => drumHeight y.val) x ν =
      fderiv ℝ drumHeight v w := by
    have := DFunLike.congr_fun (mfderiv_comp x ht.mdifferentiableAt
      ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp))) ν
    refine this.trans ?_
    show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) drumHeight v) w = _
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hcomp]
  set τ := fderiv ℝ drumHeight v w with hτ
  have hl : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hi : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (v + s • w) i) (w i) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hl
  have hh : HasDerivAt (fun s : ℝ => drumHeight (v + s • w)) τ 0 := by
    have := ht.hasFDerivAt
    rw [← show v + (0 : ℝ) • w = v by simp] at this
    simpa [hτ, Function.comp_def] using this.comp_hasDerivAt 0 hl
  have hp := ((hi 0).pow 2).add ((hi 1).pow 2)
  have hG := ((hp.mul ((hh.pow 2).pow 2)).add
    (((((hi 2).pow 2).add hp).sub_const 2).mul (hh.pow 2))).add ((hi 2).pow 2)
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < drumDisc (v + s • w) ∧ 0 < drumDen (v + s • w) := by
    have h1 : ContinuousAt (fun s : ℝ => drumDisc (v + s • w)) 0 := by
      unfold drumDisc drumRadiusSq; fun_prop
    have h2 : ContinuousAt (fun s : ℝ => drumDen (v + s • w)) 0 := by
      unfold drumDen drumDisc drumRadiusSq; fun_prop
    exact (h1.eventually (eventually_gt_nhds (by simpa using hD))).and
      (h2.eventually (eventually_gt_nhds (by simpa using hQ)))
  have huniq := (hG.congr_of_eventuallyEq (f₁ := fun _ : ℝ => (0 : ℝ))
    (hev.mono fun s hs => (drum_equation hs.2 hs.1.le).symm)).unique hzero
  have ht1 : drumHeight v = 1 := (drumHeight_eq_iff_mem_cap (one_pow 2) x).2 hx
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := sum_sq_of_norm_eq_one hx.1
  have hq : v 0 ^ 2 + v 1 ^ 2 < 1 / 2 := by
    refine lt_of_le_of_ne (half_le_sq_of_mem_cap (one_pow 2) hx) fun h => hc ?_
    rw [mem_edgeCircles_iff, drumDisc_eq_zero_iff x.norm_val_le, drumRadiusSq]
    exact ⟨h, by linarith⟩
  have hinner : ⟪w, v⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  simp [ht1] at huniq
  rw [hinner] at hvw
  nlinarith

end

end Sutured.Test
