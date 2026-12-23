/-
A chart of the glued surface of an S-move on the flat torus.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Disc
import Canon.Lemmas.FurtherTheory.SMoveTorus.StandardBody
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# The torus chart

The sphere without the discs of the two glued circles maps onto the glued surface, by the gluing
map off the first hole and by its disc on it.  It maps onto the torus by the straightened band,
and the two maps identify the same points, so the two quotients are homeomorphic.

## Main results

* `BordismPresentation.ModularFunctor.exists_isTorusChart`.
-/

open Set Function Metric Topology OnePoint
open scoped ComplexConjugate Manifold
open BordismB BordismB.ParametrizedSurface Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} (P : StandardSphere S 3)
  (G : Gluing S (P.order 1) (P.order 2) T)

/-- A surface homeomorphic to the torus is connected. -/
theorem connectedSpace_of_homeomorph {X : Type*} [TopologicalSpace X]
    (ι : X ≃ₜ Manifold.FlatTorus 2) : ConnectedSpace X :=
  have : ConnectedSpace (Manifold.FlatTorus 2) :=
    surjective_torusPoint.connectedSpace continuous_torusPoint
  ι.symm.surjective.connectedSpace ι.symm.continuous

/-- The points of the sphere in the closed disc of the first hole. -/
def firstDisc : Set (OnePoint ℂ) :=
  (fun z : ℂ => (z : OnePoint ℂ)) '' closedBall 0 (1 / 2)

theorem mem_twoHoled_of_mem_firstDisc {x : OnePoint ℂ} (h : x ∈ firstDisc) : x ∈ twoHoled := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_closedBall_zero_iff] at hz
  refine coe_mem_twoHoled.2 ⟨?_, ?_⟩
  · have h := norm_sub_norm_le (2 : ℂ) z
    rw [norm_sub_rev, Complex.norm_ofNat] at h
    linarith
  · have h := norm_sub_norm_le (4 : ℂ) z
    rw [norm_sub_rev, Complex.norm_ofNat] at h
    linarith

open Classical in
/-- The map of the sphere without two discs onto the glued surface. -/
def sphereGlued (j : T.index) (x : OnePoint ℂ) : T.surface.carrier :=
  if x ∈ firstDisc then T.disc j (2 * x.elim 0 id) else G.toFun (P.model x)

theorem exists_keep_eq : ∃ j, G.keep j = P.order 0 ∧ ∀ i, i = j := by
  have h0 : P.order 0 ∈ range G.keep := by
    rw [G.range_keep]
    simp
  obtain ⟨j, hj⟩ := h0
  refine ⟨j, hj, fun i => G.injective_keep (hj.symm ▸ ?_)⟩
  have hi : G.keep i ∈ ({P.order 1, P.order 2}ᶜ : Set S.index) :=
    G.range_keep ▸ mem_range_self i
  obtain ⟨k, hk⟩ := P.order.surjective (G.keep i)
  rw [← hk] at hi ⊢
  fin_cases k <;> simp at hi ⊢

variable {P G} {j : T.index} (hj : G.keep j = P.order 0)

theorem sphereGlued_disc {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    sphereGlued P G j z = T.disc j (2 * z) := by
  rw [sphereGlued, if_pos ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩]
  rfl

include hj in
theorem sphereGlued_body {x : OnePoint ℂ} (hx : P.model x ∈ S.body) :
    sphereGlued P G j x = G.toFun (P.model x) := by
  by_cases h : x ∈ firstDisc
  · obtain ⟨z, hz, rfl⟩ := h
    rw [mem_closedBall_zero_iff] at hz
    rw [sphereGlued_disc hz]
    have hz' : ¬ ‖z‖ < 1 / 2 := fun hlt =>
      ((model_mem_body_iff P _).1 hx).2 ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
    have hw : 2 * z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat]
      linarith [le_of_not_gt hz']
    rw [← G.toFun_disc j _ hw, hj, P.disc_eq 0 _ (sphere_subset_closedBall hw)]
    congr 3
    simp
  · rw [sphereGlued, if_neg h]

theorem body_or_mem_ball {x : OnePoint ℂ} (hx : x ∈ twoHoled) :
    P.model x ∈ S.body ∨ ∃ z : ℂ, ‖z‖ < 1 / 2 ∧ x = (z : OnePoint ℂ) := by
  by_cases h : x ∈ (fun z : ℂ => (z : OnePoint ℂ)) '' ball 0 (1 / 2)
  · obtain ⟨z, hz, rfl⟩ := h
    exact Or.inr ⟨z, mem_ball_zero_iff.1 hz, rfl⟩
  · exact Or.inl ((model_mem_body_iff P x).2 ⟨hx, h⟩)

theorem disc_notMem_body {w : ℂ} (hw : ‖w‖ < 1) : T.disc j w ∉ T.body := fun h =>
  h (mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_ball_zero_iff.2 hw)⟩)

include hj in
/-- The glued surface identifies exactly the reflected points. -/
theorem sphereGlued_eq_iff {x y : OnePoint ℂ} (hx : x ∈ twoHoled) (hy : y ∈ twoHoled) :
    sphereGlued P G j x = sphereGlued P G j y ↔ x = y ∨ IsReflected x y ∨ IsReflected y x := by
  have hT : ∀ x, P.model x ∈ S.body → G.toFun (P.model x) ∈ T.body := fun x hx =>
    G.image_body ▸ mem_image_of_mem _ hx
  have hball : ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖2 * z‖ < 1 := fun z hz => by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hno : ∀ (x y : OnePoint ℂ), IsReflected x y → P.model x ∈ S.body ∧ P.model y ∈ S.body := by
    rintro x y h
    obtain ⟨w, hw, h1, h2⟩ := seam_iff.2 h
    rw [h1, h2]
    exact ⟨disc_mem_body_of_mem_sphere _ hw, disc_mem_body_of_mem_sphere _ (by simpa using hw)⟩
  have main : ∀ x y, P.model x ∈ S.body → P.model y ∈ S.body →
      (sphereGlued P G j x = sphereGlued P G j y ↔
        x = y ∨ IsReflected x y ∨ IsReflected y x) := by
    intro x y hx hy
    rw [sphereGlued_body hj hx, sphereGlued_body hj hy, G.toFun_eq_iff _ hx _ hy,
      seam_iff, seam_iff, P.model.injective.eq_iff]
  rcases body_or_mem_ball (P := P) hx with hxb | ⟨z, hz, rfl⟩ <;>
    rcases body_or_mem_ball (P := P) hy with hyb | ⟨v, hv, rfl⟩
  · exact main x y hxb hyb
  · refine iff_of_false (fun h => ?_) ?_
    · rw [sphereGlued_body hj hxb, sphereGlued_disc hv.le] at h
      exact disc_notMem_body (hball v hv) (h ▸ hT x hxb)
    · have hn : P.model (v : OnePoint ℂ) ∉ S.body := fun h =>
        ((model_mem_body_iff P _).1 h).2 ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
      rintro (rfl | h | h)
      exacts [hn hxb, hn (hno _ _ h).2, hn (hno _ _ h).1]
  · refine iff_of_false (fun h => ?_) ?_
    · rw [sphereGlued_body hj hyb, sphereGlued_disc hz.le] at h
      exact disc_notMem_body (hball z hz) (h.symm ▸ hT y hyb)
    · have hn : P.model (z : OnePoint ℂ) ∉ S.body := fun h =>
        ((model_mem_body_iff P _).1 h).2 ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
      rintro (rfl | h | h)
      exacts [hn hyb, hn (hno _ _ h).1, hn (hno _ _ h).2]
  · rw [sphereGlued_disc hz.le, sphereGlued_disc hv.le]
    constructor
    · intro h
      have := T.injOn_disc j (mem_closedBall_zero_iff.2 (hball z hz).le)
        (mem_closedBall_zero_iff.2 (hball v hv).le) h
      exact Or.inl (by rw [mul_left_cancel₀ two_ne_zero this])
    · rintro (h | h | h)
      · rw [OnePoint.coe_injective h]
      · exact absurd (hno _ _ h).1
          fun k => ((model_mem_body_iff P _).1 k).2 ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
      · exact absurd (hno _ _ h).2
          fun k => ((model_mem_body_iff P _).1 k).2 ⟨z, mem_ball_zero_iff.2 hz, rfl⟩

include hj in
theorem continuousOn_sphereGlued : ContinuousOn (sphereGlued P G j) twoHoled := by
  have hsub : twoHoled ⊆ firstDisc ∪ {x | P.model x ∈ S.body} := fun x hx => by
    rcases body_or_mem_ball (P := P) hx with h | ⟨z, hz, rfl⟩
    exacts [Or.inr h, Or.inl ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩]
  refine ContinuousOn.mono ?_ hsub
  refine ContinuousOn.union_of_isClosed ?_ ?_
    ((isCompact_closedBall (0 : ℂ) _).image OnePoint.continuous_coe).isClosed ?_
  · have e : ContinuousOn (fun z : ℂ => sphereGlued P G j z) (closedBall 0 (1 / 2)) := by
      refine ((T.continuousOn_disc j).comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => ?_).congr fun z hz => sphereGlued_disc (mem_closedBall_zero_iff.1 hz)
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [Pi.mul_apply, norm_mul, Complex.norm_ofNat, id_eq]
      linarith
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff.2 e
  · exact (G.continuousOn_toFun.comp P.model.continuous.continuousOn fun x hx => hx).congr
      fun x hx => sphereGlued_body hj hx
  · have : {x | P.model x ∈ S.body} = twoHoled ∩
        ((fun z : ℂ => (z : OnePoint ℂ)) '' ball 0 (1 / 2))ᶜ := ext fun x => model_mem_body_iff P x
    rw [this]
    exact isClosed_twoHoled.inter
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

include hj in
theorem surjOn_sphereGlued (huniq : ∀ i, i = j) : SurjOn (sphereGlued P G j) twoHoled univ := by
  intro q _
  by_cases hq : q ∈ T.body
  · rw [← G.image_body] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨x, rfl⟩ := P.model.surjective p
    exact ⟨x, ((model_mem_body_iff P x).1 hp).1, sphereGlued_body hj hp⟩
  · obtain ⟨i, w, hw, rfl⟩ : ∃ i, ∃ w ∈ ball (0 : ℂ) 1, T.disc i w = q := by
      simpa [body] using hq
    obtain rfl := huniq i
    have hz : ‖w / 2‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.1 hw]
    refine ⟨((w / 2 : ℂ) : OnePoint ℂ), mem_twoHoled_of_mem_firstDisc
      ⟨_, mem_closedBall_zero_iff.2 hz, rfl⟩, ?_⟩
    rw [sphereGlued_disc hz]
    congr 1
    ring

variable (P G)

/-- The two quotients of the sphere without two discs are homeomorphic. -/
theorem exists_gluedTorusHomeo {j : T.index} (hj : G.keep j = P.order 0) (huniq : ∀ i, i = j) :
    ∃ ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2,
      ∀ x ∈ twoHoled, ι (sphereGlued P G j x) = sphereTorus x := by
  have : CompactSpace twoHoled := isCompact_iff_compactSpace.1 isClosed_twoHoled.isCompact
  let g : C(twoHoled, T.surface.carrier) :=
    ⟨fun x => sphereGlued P G j x, (continuousOn_sphereGlued hj).domRestrict⟩
  let f : C(twoHoled, Manifold.FlatTorus 2) :=
    ⟨fun x => sphereTorus x, continuousOn_sphereTorus.domRestrict⟩
  have hq : IsQuotientMap g := g.continuous.isClosedMap.isQuotientMap g.continuous fun q =>
    let ⟨x, hx, he⟩ := surjOn_sphereGlued hj huniq (mem_univ q)
    ⟨⟨x, hx⟩, he⟩
  have hf : Function.FactorsThrough f g := fun x y h =>
    (sphereTorus_eq_iff x.2 y.2).2 ((sphereGlued_eq_iff hj x.2 y.2).1 h)
  obtain ⟨F, hF'⟩ : ∃ F : C(T.surface.carrier, Manifold.FlatTorus 2), F.comp g = f :=
    ⟨hq.lift f hf, hq.lift_comp f hf⟩
  have hF : ∀ x (hx : x ∈ twoHoled), F (sphereGlued P G j x) = sphereTorus x := fun x hx =>
    congrFun (congrArg DFunLike.coe hF') ⟨x, hx⟩
  have hbij : Bijective F := by
    refine ⟨fun a b h => ?_, fun q => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := surjOn_sphereGlued hj huniq (mem_univ a)
      obtain ⟨y, hy, rfl⟩ := surjOn_sphereGlued hj huniq (mem_univ b)
      rw [hF x hx, hF y hy] at h
      exact (sphereGlued_eq_iff hj hx hy).2 ((sphereTorus_eq_iff hx hy).1 h)
    · obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ q)
      exact ⟨_, hF x hx⟩
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), hF⟩

/-- **The glued surface has a torus chart.** -/
theorem exists_isTorusChart :
    ∃ ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2, IsTorusChart P G ι := by
  obtain ⟨j, hj, huniq⟩ := exists_keep_eq P G
  obtain ⟨ι, hι⟩ := exists_gluedTorusHomeo P G hj huniq
  have hbody : ∀ x, P.model x ∈ S.body → ι (G.toFun (P.model x)) = sphereTorus x := fun x hx => by
    rw [← sphereGlued_body hj hx]
    exact hι x ((model_mem_body_iff P x).1 hx).1
  have hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, ι (T.disc j w) = torusPoint (-(1 / 10 : ℝ) • w) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hz : ‖w / 2‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    rw [← sphereTorus_half hw, ← hι _ (mem_twoHoled_of_mem_firstDisc
      ⟨_, mem_closedBall_zero_iff.2 hz, rfl⟩), sphereGlued_disc hz,
      show (2 : ℂ) * (w / 2) = w by ring]
  have himage : ∀ A : Set (OnePoint ℂ), (∀ x ∈ A, P.model x ∈ S.body) →
      ι '' (G.toFun '' (P.model '' A)) = sphereTorus '' A := fun A hA => by
    rw [image_image, image_image]
    exact image_congr fun x hx => hbody x (hA x hx)
  have := connectedSpace_of_homeomorph ι
  have hpres : T.surface.orientation.HomeomorphPreserves (Manifold.FlatTorus.orientation 2) ι := by
    refine homeomorphPreserves_of_preservesOrientationAt
      ((T.continuousOn_disc j).continuousAt (closedBall_mem_nhds _ one_pos))
      (T.preserves_disc j 0 (mem_ball_self one_pos)) ?_
    have hL : IsOrientationPreservingAt (fun w : ℂ => -(1 / 10 : ℝ) • w) 0 := by
      refine ((-(1 / 10 : ℝ)) • ContinuousLinearMap.id ℝ ℂ).isOrientationPreservingAt_of_det_pos
        ?_ 0
      show 0 < LinearMap.det ((-(1 / 10 : ℝ)) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
      rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
      norm_num
    refine ((preservesOrientationAt_torusPoint _).comp_right hL).congr ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
    exact (hdisc w hw).symm
  refine ⟨ι, hpres, fun z hz => hbody _ hz, fun i w hw => huniq i ▸ hdisc w hw, ?_, ?_⟩
  · rw [← image_circle, seamCurve]
    have e : S.disc (P.order 1) '' sphere 0 1 =
        P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' sphere 2 (1 / 2)) := by
      rw [image_image]
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨2 + w / 2, ?_, ?_⟩
        · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_div,
            mem_sphere_zero_iff_norm.1 hw, Complex.norm_ofNat]
        · rw [P.disc_eq 1 w (sphere_subset_closedBall hw)]
          norm_num
      · rintro ⟨z, hz, rfl⟩
        rw [mem_sphere, dist_eq_norm] at hz
        have hw : 2 * (z - 2) ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_mul, hz, Complex.norm_ofNat]
          norm_num
        refine ⟨_, hw, ?_⟩
        rw [P.disc_eq 1 _ (sphere_subset_closedBall hw)]
        norm_num
    rw [e, himage]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere, dist_eq_norm] at hz
    exact (seam_iff (P := P).2 ⟨z, hz, rfl, rfl⟩).elim fun w hw =>
      hw.2.1 ▸ disc_mem_body_of_mem_sphere _ hw.1
  · rw [← image_segment, segmentCurve, himage]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine (model_mem_body_iff P _).2 ⟨coe_mem_twoHoled.2 ⟨?_, ?_⟩, ?_⟩
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      exact le_abs.2 (Or.inl (by simp; linarith))
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      exact le_abs.2 (Or.inr (by simp; linarith))
    · rintro ⟨v, hv, he⟩
      rw [OnePoint.coe_injective he] at hv
      have := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hv))
      simp at this
      linarith

end BordismPresentation.ModularFunctor

end
