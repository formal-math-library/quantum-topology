/-
Curves on the closures of the ball with one suture, and the surfaces of these closures.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Sutured.Models.BallClosure
import Canon.Sutured.Models.SurfaceDiscs

/-!
# The surfaces in the closures of the ball on `S¹ × S² ` and on the three-torus

The surface of the closure of the ball on `S¹ × S` is `{-1} × S`.  When `S` is a torus the
meridian through the angle `π` misses the disc and does not separate; when `S` is a sphere every
curve in the lower hemisphere bounds a disc there and separates.

## Main results

* `Sutured.Test.surface_ballClosure`: the surface.
* `Sutured.Test.not_isConnected_sphere_diff`: curves off the upper hemisphere separate.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Set Topology Metric Manifold

noncomputable section

attribute [local instance] finrank_real_complex_fact'

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- `{-1} × S` is a copy of `S`. -/
def levelHomeomorph (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] :
    {y : CircleTimes S | (circleTimesCoord y).1 = Circle.exp Real.pi} ≃ₜ S where
  toFun y := (circleTimesCoord y.1).2
  invFun s := ⟨circleTimesMk (Circle.exp Real.pi, s), by simp⟩
  left_inv y := Subtype.ext <| by
    conv_rhs => rw [← circleTimesMk_coord y.1]
    exact congrArg circleTimesMk (Prod.ext y.2.symm rfl)
  right_inv s := by simp
  continuous_toFun :=
    continuous_snd.comp (contMDiff_circleTimesCoord.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    (contMDiff_circleTimesMk.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

variable [T2Space S] [CompactSpace S] [BoundarylessManifold (𝓡∂ 2) S] {e : ℂ → S}
  (he : IsOpenEmbedding e) (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e) {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) (hp : ∀ y : S, Surface.IsPlanarAt y)
  (oY : Manifold.Orientation (𝓡∂ 3) (CircleTimes S))
  (hor : ∀ x ∈ ballSutured.cornersᶜ,
    (ClosedBall.orientation 3).PreservesAt oY (ballInclusion e) x)

/-- The surface of the closure is `{-1} × S`. -/
theorem surface_ballClosure :
    (ballClosure he hs hS hp oY hor).surface =
      {y | (circleTimesCoord y).1 = Circle.exp Real.pi} :=
  image_union_eq (one_pow 2)

/-- The two copies of a set of points of the auxiliary surface. -/
theorem image_sideInclusion_level {σ : ℝ} (hσ : σ ^ 2 = 1) (R : Set (DiscComplement e)) :
    sideInclusion e '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ R} =
      (fun s => circleTimesMk (Circle.exp Real.pi, s)) '' (Subtype.val '' R) := by
  have habs : σ ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one σ).1 hσ.le)
  ext y
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p.2, mem_image_of_mem _ h2, by simp [sideInclusion, h1, exp_pi_mul_eq_exp_pi hσ]⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨(⟨σ, habs⟩, r), ⟨rfl, hr⟩, by simp [sideInclusion, exp_pi_mul_eq_exp_pi hσ]⟩

theorem surface_diff_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (R : Set (DiscComplement e)) :
    {y : CircleTimes S | (circleTimesCoord y).1 = Circle.exp Real.pi} \
        sideInclusion e '' {p | (p.1 : ℝ) = σ ∧ p.2 ∈ R} =
      (fun s => circleTimesMk (Circle.exp Real.pi, s)) '' (Subtype.val '' R)ᶜ := by
  rw [image_sideInclusion_level hσ]
  ext y
  constructor
  · rintro ⟨hy, hR⟩
    have hy' : circleTimesMk (Circle.exp Real.pi, (circleTimesCoord y).2) = y := by
      conv_rhs => rw [← circleTimesMk_coord y]
      exact congrArg circleTimesMk (Prod.ext hy.symm rfl)
    exact ⟨_, fun h => hR ⟨_, h, hy'⟩, hy'⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simp, ?_⟩
    rintro ⟨s', hs', h⟩
    rw [show s' = s from congrArg Prod.snd (circleTimesMk_injective h)] at hs'
    exact hs hs'

/-- The closed lower hemisphere, parametrised by the plane. -/
def southPlane (z : ℂ) : OverHalfSpace 2 UnitSphere2 :=
  OverHalfSpace.diffeomorph 2 UnitSphere2 ∞
    ⟨!₂[spherePlaneVec z 0, spherePlaneVec z 1, -spherePlaneVec z 2],
      mem_sphere_zero_iff_norm.2 (norm_eq_one_of_sum_sq (by
        simpa using sum_sq_of_norm_eq_one (norm_spherePlaneVec z)))⟩

theorem isOpenEmbedding_southPlane : IsOpenEmbedding southPlane := by
  let flip : UnitSphere2 ≃ₜ UnitSphere2 :=
    { toFun := fun p => ⟨!₂[p.1 0, p.1 1, -p.1 2], mem_sphere_zero_iff_norm.2
        (norm_eq_one_of_sum_sq (by simpa using sum_sq_of_norm_eq_one (norm_eq_of_mem_sphere p)))⟩
      invFun := fun p => ⟨!₂[p.1 0, p.1 1, -p.1 2], mem_sphere_zero_iff_norm.2
        (norm_eq_one_of_sum_sq (by simpa using sum_sq_of_norm_eq_one (norm_eq_of_mem_sphere p)))⟩
      left_inv := fun p => Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun p => Subtype.ext (by ext i; fin_cases i <;> simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).toHomeomorph.isOpenEmbedding.comp
    (flip.isOpenEmbedding.comp isOpenEmbedding_spherePlaneS)

/-- The complement of the open upper hemisphere is the image of the disc by the other plane. -/
theorem southPlane_image_closedBall :
    southPlane '' closedBall (0 : ℂ) 1 =
      ((⋃ _ : Fin 1, spherePlane '' ball (0 : ℂ) 1) ∪ (∅ : Set (OverHalfSpace 2 UnitSphere2)))ᶜ
          := by
  have hz : ∀ z : ℂ, 0 ≤ spherePlaneVec z 2 ↔ ‖z‖ ≤ 1 := fun z => by
    have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    simp [spherePlaneVec, le_inv_mul_iff₀ h, sq_le_one_iff₀ (norm_nonneg z)]
  ext y
  obtain ⟨p, rfl⟩ := (OverHalfSpace.diffeomorph 2 UnitSphere2 ∞).surjective y
  rw [iUnion_const, union_empty, mem_compl_iff]
  constructor
  · rintro ⟨z, hzb, h⟩ ⟨w, hw, h'⟩
    have hp := congrArg (fun q : UnitSphere2 => q.1 2) ((OverHalfSpace.diffeomorph 2 UnitSphere2
        ∞).injective h)
    have hp' := congrArg (fun q : UnitSphere2 => q.1 2) ((OverHalfSpace.diffeomorph 2 UnitSphere2
        ∞).injective h')
    simp [spherePlaneS] at hp hp'
    have h1 := (hz z).2 (mem_closedBall_zero_iff.1 hzb)
    have h2 := (hz w).2 (mem_ball_zero_iff.1 hw).le
    have h3 : spherePlaneVec w 2 = 0 := by linarith
    have h4 := one_add_spherePlaneVec_two w
    rw [h3] at h4
    have h5 : ‖w‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg w)).2 (mem_ball_zero_iff.1 hw)
    rw [add_zero, eq_div_iff (by positivity)] at h4
    linarith
  · intro h
    have hp2 : p.1 2 ≤ 0 := by
      by_contra hlt
      obtain ⟨w, rfl⟩ : p ∈ range spherePlaneS := by
        rw [range_spherePlaneS]; show -1 < p.1 2; linarith [not_le.1 hlt]
      refine h ⟨w, mem_ball_zero_iff.2 (lt_of_not_ge fun hw => hlt ?_), rfl⟩
      have h0 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
      have h4 := one_add_spherePlaneVec_two w
      have : (1 : ℝ) ≤ ‖w‖ ^ 2 := one_le_pow₀ hw
      show spherePlaneVec w 2 ≤ 0
      rw [eq_div_iff h0.ne'] at h4
      nlinarith
    set v : EuclideanSpace ℝ (Fin 3) := !₂[p.1 0, p.1 1, -p.1 2]
    have hv : ‖v‖ = 1 := norm_eq_one_of_sum_sq (by
      simpa [v] using sum_sq_of_norm_eq_one (norm_eq_of_mem_sphere p))
    have hvv := spherePlaneVec_spherePlaneInv hv (by simp [v]; linarith)
    refine ⟨spherePlaneInv v, mem_closedBall_zero_iff.2 ((hz _).1 ?_), ?_⟩
    · rw [hvv]; simp [v]; linarith
    · refine congrArg _ (Subtype.ext ?_)
      show !₂[spherePlaneVec _ 0, spherePlaneVec _ 1, -spherePlaneVec _ 2] = p.1
      rw [hvv]
      ext i; fin_cases i <;> simp [v]

/-- A curve in the closed lower hemisphere separates the sphere. -/
theorem not_isConnected_sphere_diff (c : C(Circle, DiscComplement spherePlane))
    (hc : IsEmbedding c) : ¬ IsConnected (Subtype.val '' range c)ᶜ := by
  have hR := isOpenEmbedding_southPlane
  have hmem : ∀ z, ∃ w : closedBall (0 : ℂ) 1, southPlane w = (c z).1 := fun z => by
    have hz : (c z).1 ∈ southPlane '' closedBall (0 : ℂ) 1 :=
      (Set.ext_iff.1 southPlane_image_closedBall _).2 (c z).2
    obtain ⟨w, hw, h⟩ := hz
    exact ⟨⟨w, hw⟩, h⟩
  choose k hk using hmem
  have hkC : Continuous k := by
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    refine hR.isInducing.continuous_iff.2 ?_
    rw [show southPlane ∘ (Subtype.val ∘ k) = Subtype.val ∘ c from funext hk]
    exact continuous_subtype_val.comp c.continuous
  have hki : Function.Injective k := fun z z' h =>
    hc.injective (Subtype.ext (by rw [← hk, ← hk, h]))
  obtain ⟨f, hf, hfC⟩ := Surface.IsSimpleClosedCurve.boundsDisk_closedBall
    (C := range k) ⟨k, (hkC.isClosedEmbedding hki).isEmbedding, rfl⟩
  set F : ℂ → ℂ := Function.extend Subtype.val (fun z => (f z : ℂ)) 0 with hF
  have hFz : ∀ z : closedBall (0 : ℂ) 1, F z = f z := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hU : IsOpen (F '' ball 0 1) := by
    refine Brouwer.isOpen_image_of_injOn isOpen_ball ?_ ?_
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_).mono ball_subset_closedBall
      have : (closedBall (0 : ℂ) 1).domRestrict F = fun z => (f z : ℂ) := funext hFz
      exact this ▸ continuous_subtype_val.comp hf.continuous
    · intro a ha b hb h
      have := (hFz ⟨a, ball_subset_closedBall ha⟩).symm.trans
        (h.trans (hFz ⟨b, ball_subset_closedBall hb⟩))
      exact congrArg Subtype.val (hf.injective (Subtype.ext this))
  set U := southPlane '' (F '' ball 0 1)
  set K := southPlane '' range (fun z => (f z : ℂ))
  have hK : IsClosed K :=
    ((isCompact_range (continuous_subtype_val.comp hf.continuous)).image hR.continuous).isClosed
  intro hconn
  have hC : Subtype.val '' range c =
      southPlane '' ((fun z => (f z : ℂ)) '' {z | ‖(z : ℂ)‖ = 1}) := by
    rw [show (fun z => (f z : ℂ)) = Subtype.val ∘ f from rfl, image_comp, hfC, ← range_comp,
      ← range_comp, ← range_comp]
    exact congrArg range (funext fun z => (hk z).symm)
  have hUC : U ⊆ (Subtype.val '' range c)ᶜ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ hmem
    rw [hC] at hmem
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hmem
    have h := (hR.injective hz').trans (hFz ⟨a, ball_subset_closedBall ha⟩)
    rw [mem_ball_zero_iff] at ha
    have := congrArg Subtype.val (hf.injective (Subtype.ext h))
    simp only at this
    rw [mem_ofPred_eq, this] at hz
    exact ha.ne hz
  have hKU : K ∩ (Subtype.val '' range c)ᶜ ⊆ U := by
    rintro _ ⟨⟨_, ⟨z, rfl⟩, rfl⟩, hz⟩
    refine ⟨_, ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2)
      fun h => hz ?_), hFz z⟩, rfl⟩
    exact hC ▸ ⟨_, ⟨z, h, rfl⟩, rfl⟩
  have hN : spherePlane 0 ∉ K := by
    rintro ⟨w, ⟨z, rfl⟩, h⟩
    have : spherePlane 0 ∈ southPlane '' closedBall (0 : ℂ) 1 := ⟨_, (f z).2, h⟩
    rw [southPlane_image_closedBall, iUnion_const, union_empty] at this
    exact this ⟨0, by simp, rfl⟩
  have hNC : spherePlane 0 ∈ (Subtype.val '' range c)ᶜ := by
    rintro ⟨y, -, hy⟩
    have := y.2
    rw [hy, iUnion_const, union_empty] at this
    exact this ⟨0, by simp, rfl⟩
  have hne : ((Subtype.val '' range c)ᶜ ∩ U).Nonempty :=
    ⟨_, hUC ⟨F 0, ⟨0, by simp, rfl⟩, rfl⟩, ⟨F 0, ⟨0, by simp, rfl⟩, rfl⟩⟩
  obtain ⟨x, hx, hxU, hxK⟩ := hconn.isPreconnected U Kᶜ (hR.isOpenMap _ hU) hK.isOpen_compl
    (fun x hx => (em (x ∈ K)).imp (fun h => hKU ⟨h, hx⟩) id) hne ⟨_, hNC, hN⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hxU
  exact hxK ⟨_, ⟨⟨a, ball_subset_closedBall ha⟩, rfl⟩,
    congrArg southPlane (hFz ⟨a, ball_subset_closedBall ha⟩).symm⟩

theorem meridian_notMem_range (z : Circle) :
    TorusOverHalfSpace.ofProd (Circle.exp Real.pi, z) ∉ range torusPlane := by
  rintro ⟨u, h⟩
  have h1 := congrArg Prod.fst (TorusOverHalfSpace.ofProd.injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨h2, h3⟩ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (norm_shrink_lt u))
  have hp := Real.pi_gt_three
  rcases lt_trichotomy m 0 with hm' | rfl | hm'
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
    nlinarith
  · simp at hm; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith

/-- The meridian of the torus at angle `π`. -/
def torusMeridian : C(Circle, DiscComplement torusPlane) where
  toFun := Set.codRestrict (fun z => TorusOverHalfSpace.ofProd (Circle.exp Real.pi, z)) _
    fun z => by
      rw [iUnion_const, union_empty]
      exact fun h => meridian_notMem_range z (image_subset_range _ _ h)
  continuous_toFun := (TorusOverHalfSpace.ofProd.continuous.comp
    (continuous_const.prodMk continuous_id)).codRestrict _

theorem isConnected_compl_torusMeridian :
    IsConnected (Subtype.val '' range torusMeridian)ᶜ := by
  have h : (Subtype.val '' range torusMeridian)ᶜ = TorusOverHalfSpace.ofProd ''
      ((Circle.exp '' Ioo (-Real.pi) Real.pi) ×ˢ (univ : Set Circle)) := by
    ext y
    obtain ⟨⟨a, b⟩, rfl⟩ := TorusOverHalfSpace.ofProd.surjective y
    change TorusOverHalfSpace.ofProd (a, b) ∉ _ ↔ TorusOverHalfSpace.ofProd (a, b) ∈
      TorusOverHalfSpace.ofProd '' _
    refine Iff.trans ?_ (Function.Injective.mem_set_image TorusOverHalfSpace.ofProd.injective).symm
    constructor
    · intro h
      refine ⟨⟨Complex.arg a, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩,
        Circle.exp_arg a⟩, trivial⟩
      intro harg
      refine h ⟨_, ⟨b, rfl⟩, ?_⟩
      show TorusOverHalfSpace.ofProd (Circle.exp Real.pi, b) = _
      rw [← harg, Circle.exp_arg]
    · rintro ⟨⟨t, ht, rfl⟩, -⟩ ⟨_, ⟨z, rfl⟩, h⟩
      have h1 : Circle.exp Real.pi = Circle.exp t :=
        congrArg Prod.fst (TorusOverHalfSpace.ofProd.injective h)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have hp := Real.pi_pos
      rcases lt_trichotomy m 0 with hm' | rfl | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith [ht.1, ht.2]
      · simp at hm; linarith [ht.2]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith [ht.1, ht.2]
  rw [h]
  exact (((isConnected_Ioo (neg_lt_self Real.pi_pos)).image _
    Circle.exp.continuous.continuousOn).prod isConnected_univ).image _
      TorusOverHalfSpace.ofProd.continuous.continuousOn

end

end Sutured.Test
