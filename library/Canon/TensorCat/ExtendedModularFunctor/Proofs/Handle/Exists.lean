/-
Handle cobordisms of gluings exist.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Top

/-!
# Existence of handle maps

For every gluing and every model of the surface to be glued the space of a handle, with the top as
a model of the glued surface, receives a handle map from the cylinder.

## Main results

* `BordismPresentation.ModularFunctor.exists_isHandleMap`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Filter Metric Topology AlgebraicTopology BordismB BordismB.ParametrizedSurface
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A height and a point of the plane, from coordinates about a vertical. -/
def heightCoords :
    (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun p := (p.2, planeEquiv p.1)
  invFun p := (planeEquiv.symm p.2, p.1)
  left_inv _ := Prod.ext (planeEquiv.symm_apply_apply _) rfl
  right_inv _ := Prod.ext rfl (planeEquiv.apply_symm_apply _)
  contMDiff_toFun :=
    contDiff_snd.contMDiff.prodMk (planeEquiv.contDiff.comp contDiff_fst).contMDiff
  contMDiff_invFun :=
    (planeEquiv.symm.contDiff.contMDiff.comp contMDiff_snd).prodMk_space contMDiff_fst

variable {S T : ParametrizedSurface} {a b : S.index} {X : SmoothModel S}

namespace DiscPlanes

variable (P : DiscPlanes X) (G : Gluing S a b T) (sp : (P.site G.ne).SpaceBordism)

/-- Below the radius `1/4` the cylinder stands straight over the discs. -/
private theorem toAmbient_disc (i : S.index) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) (s : ℝ) :
    P.toAmbient G.ne (X.disc i z, s) = (P.site G.ne).place
      (-1 + s * (1 + topLevel ((P.site G.ne).footSq (P.plane i z))), P.plane i z) := by
  rw [← P.plane_eq i z (mem_closedBall_zero_iff.2 (by linarith))]
  simp only [toAmbient, cylinder, P.moved_plane_of_le i _ hz]
  rfl

/-- Over the feet the height of the cylinder is the time less `1`. -/
theorem toAmbient_disc_glued {i : S.index} (hi : i = a ∨ i = b) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4)
    (s : ℝ) :
    P.toAmbient G.ne (X.disc i z, s) = (P.site G.ne).place (-1 + s, P.plane i z) := by
  have h : topLevel ((P.site G.ne).footSq (P.plane i z)) = 0 := topLevel_eq_zero_iff.2 <| by
    rw [P.footSq_plane G.ne hi]
    nlinarith [norm_nonneg z]
  refine (P.toAmbient_disc G i hz s).trans
    (congrArg (fun w => (P.site G.ne).place (w, P.plane i z)) ?_)
  rw [h]
  ring

/-- Over a disc which stays the cylinder rises at half speed. -/
theorem toAmbient_disc_keep (j : T.index) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) {s : ℝ} (hs : s ≤ 1) :
    P.toAmbient G.ne (X.disc (G.keep j) z, s) =
      (P.site G.ne).slabMap (-1 + 1 / 2 * s, P.plane (G.keep j) z) := by
  have h : topLevel ((P.site G.ne).footSq (P.plane (G.keep j) z)) = -(1 / 2) := topLevel_of_ge <| by
    rw [P.footSq_plane_of_ne G.ne (keep_ne_glued G j).1 (keep_ne_glued G j).2]
    norm_num
  refine (P.toAmbient_disc G _ hz s).trans (((P.site G.ne).place_of_neg ?_).trans
    (congrArg (fun w => (P.site G.ne).slabMap (w, P.plane (G.keep j) z)) ?_))
  · show -1 + s * (1 + _) < (0 : ℝ)
    rw [h]
    linarith
  · rw [h]
    ring

/-- A map into the space of the handle is regular where it is regular in the ambient manifold and
inside the space. -/
theorem isLocalDiffeomorphAt_of_incl {g : ℂ × ℝ → sp.bordism.carrier}
    {h : ℂ × ℝ → (P.site G.ne).Ambient} {p : ℂ × ℝ} (he : sp.incl ∘ g =ᶠ[𝓝 p] h)
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ h p)
    (hl : (P.site G.ne).level (h p) < 0) (hs : (P.site G.ne).heightSq (h p) < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ g p := by
  have hg : ContinuousAt g p :=
    (sp.continuous_incl.isClosedEmbedding sp.injective_incl).isInducing.continuousAt_iff.2
      (hh.contMDiffAt.continuousAt.congr he.symm)
  have e : sp.incl (g p) = h p := he.eq_of_nhds
  exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (sp.regular_incl (g p) (e ▸ hl) (e ▸ hs))
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hh he.symm) hg

end DiscPlanes

/-- **Every gluing has a handle map**, from every model of the surface to be glued. -/
theorem exists_isHandleMap (G : Gluing S a b T) (X : SmoothModel S) :
    ∃ (Y : SmoothModel T) (B : BordismB X.surface Y.surface)
      (q : X.surface.carrier × ℝ → B.carrier), IsHandleMap G X Y B q (1 / 4) := by
  obtain ⟨P⟩ := nonempty_discPlanes X
  let K := P.site G.ne
  obtain ⟨sp⟩ := K.nonempty_spaceBordism
  obtain ⟨F, hFb, hFd⟩ := P.exists_topHomeo G sp
  have hFo := P.homeomorphPreserves_top G sp F hFb
  obtain ⟨q, hq, hqc, hqs, hiff, hbot⟩ := P.exists_cylinderMap G.ne sp
  have h1 : ∀ x : X.surface.carrier, (x, (1 : ℝ)) ∈
      (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1 := fun x =>
    ⟨trivial, right_mem_Icc.2 zero_le_one⟩
  have hbody : ∀ x ∈ S.body, q (X.homeo x, 1) = sp.bordism.outEnd (F (G.toFun x)) := fun x hx =>
    sp.injective_incl (((hq _ (h1 _)).trans (hFb x hx).symm).trans (sp.incl_outEnd _).symm)
  have hdisc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      q (X.disc (G.keep j) z, 1) = sp.bordism.outEnd (F (T.disc j z)) := fun j z hz =>
    sp.injective_incl (((hq _ (h1 _)).trans (hFd j z hz).symm).trans (sp.incl_outEnd _).symm)
  obtain ⟨βX, hβX, hL⟩ := X.isLagrangian
  have hβN := sp.top.isIntersectionForm_otherCupForm
  have hLN := (carried_lagrangian_eq_of_quotient G X F sp.bordism q hqc hqs hiff hbot hbody
    hdisc).1
  let Y : SmoothModel T :=
    { surface := sp.top
      homeo := F
      preserves := hFo
      smooth := fun j z hz => P.isLocalDiffeomorphAt_top_disc G sp F hFd j hz
      isLagrangian := ⟨_, hβN, hLN ▸ sp.bordism.isLagrangianB_pushLagrangian hβX hβN hL⟩ }
  have hle : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → ‖z‖ ≤ 1 / 4 := fun h =>
    (mem_ball_zero_iff.1 h).le
  have hhalf : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 4 → ‖planeEquiv z‖ < 1 / 2 := fun h => by
    rw [norm_planeEquiv]
    linarith
  have hcoord : ∀ {t : ℝ}, 0 ≤ t → (Manifold.halfLineMk t).1 0 = t := fun h => by
    simp [Manifold.halfLineMk, h]
  refine ⟨Y, sp.bordism, q, ⟨by norm_num, by norm_num, hqc, hqs, hiff, hbot, hbody, hdisc, ?_, ?_,
    ?_, ?_⟩⟩
  · -- the incoming collar
    refine ⟨min sp.width (1 / 2), lt_min sp.width_pos (by norm_num), fun i z hz t ht => ?_⟩
    have htw : t < sp.width := ht.2.trans_le (min_le_left _ _)
    have ht1 : t < 1 / 2 := ht.2.trans_le (min_le_right _ _)
    refine sp.injective_incl (((hq _ ⟨trivial, ht.1, by linarith⟩).trans ?_).trans
      (sp.incl_inCollar (Manifold.halfLineMk t, X.disc i z)
        (by simpa only [hcoord ht.1] using htw)).symm)
    show P.toAmbient G.ne (X.disc i z, t) =
      K.slabMap (K.bottomWeight (X.disc i z) * (Manifold.halfLineMk t).1 0 - 1, X.disc i z)
    rw [hcoord ht.1, ← P.plane_eq i z (mem_closedBall_zero_iff.2 (by linarith [hle hz])),
      P.plane_eq i z (mem_closedBall_zero_iff.2 (by linarith [hle hz]))]
    by_cases hi : i = a ∨ i = b
    · have hσ : K.bottomWeight (P.plane i z) = 1 := by
        show 1 / 2 - cutoff (K.footSq (P.plane i z)) = 1
        rw [cutoff_of_le (m := K.footSq (P.plane i z)) (by
          rw [P.footSq_plane G.ne hi]
          nlinarith [norm_nonneg z, hle hz])]
        norm_num
      rw [P.toAmbient_disc_glued G hi (hle hz),
        ← P.plane_eq i z (mem_closedBall_zero_iff.2 (by linarith [hle hz]))]
      refine ((P.site G.ne).place_of_neg (show -1 + t < (0 : ℝ) by linarith)).trans
        (congrArg (fun w => K.slabMap (w, P.plane i z)) ?_)
      rw [hσ]
      ring
    · obtain ⟨j, rfl⟩ : i ∈ range G.keep := by
        rw [G.range_keep]
        exact hi
      have hσ : K.bottomWeight (P.plane (G.keep j) z) = 1 / 2 := by
        show 1 / 2 - cutoff (K.footSq (P.plane (G.keep j) z)) = 1 / 2
        rw [cutoff_of_ge (m := K.footSq (P.plane (G.keep j) z)) (by
          rw [P.footSq_plane_of_ne G.ne (keep_ne_glued G j).1 (keep_ne_glued G j).2]
          norm_num)]
        norm_num
      rw [P.toAmbient_disc_keep G j (hle hz) (by linarith),
        ← P.plane_eq _ z (mem_closedBall_zero_iff.2 (by linarith [hle hz]))]
      refine congrArg (fun w => K.slabMap (w, P.plane (G.keep j) z)) ?_
      rw [hσ]
      ring
  · -- the outgoing collar
    refine ⟨min sp.width (1 / 16), lt_min sp.width_pos (by norm_num), fun j z hz t ht => ?_⟩
    have htw : t < sp.width := ht.2.trans_le (min_le_left _ _)
    have ht1 : t < 1 / 16 := ht.2.trans_le (min_le_right _ _)
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith [hle hz])
    obtain ⟨ha, hb⟩ := keep_ne_glued G j
    refine sp.injective_incl (((hq _ ⟨trivial, by linarith, by linarith [ht.1]⟩).trans ?_).trans
      (sp.incl_outCollar (Manifold.halfLineMk t, F (T.disc j z))
        (by simpa only [hcoord ht.1] using htw)).symm)
    show P.toAmbient G.ne (X.disc (G.keep j) z, 1 - t) =
      K.move ((Manifold.halfLineMk t).1 0, sp.topMap (F (T.disc j z)))
    have hm : 1 / 8 ≤ K.footSq (P.plane (G.keep j) z) :=
      (show (1 / 8 : ℝ) ≤ 1 by norm_num).trans_eq (P.footSq_plane_of_ne G.ne ha hb z).symm
    rw [hFd j z hz1, P.toAmbient_top_keep G j hz1, hcoord ht.1,
      P.toAmbient_disc_keep G j (hle hz) (by linarith [ht.1])]
    refine Eq.trans ?_ (K.move_slabMap_flat (by rw [abs_of_nonneg ht.1]; exact ht1.le) hm).symm
    refine congrArg (fun w => K.slabMap (w, P.plane (G.keep j) z)) ?_
    ring
  · -- the other verticals
    rintro j p ⟨hp, hp'⟩
    obtain ⟨ha, hb⟩ := keep_ne_glued G j
    let s := HandleSite.affineLine (-1) (d := 1 / 2) (by norm_num)
    have hmem : (s p.2, P.plane (G.keep j) (planeEquiv.symm (planeEquiv p.1))) ∈ K.slabDomain :=
      ⟨show (-2 : ℝ) < -1 + 1 / 2 * p.2 by linarith [hp'.1],
        show -1 + 1 / 2 * p.2 < (0 : ℝ) by linarith [hp'.2]⟩
    have hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (P.plane (G.keep j) ∘ planeEquiv.symm)
        (planeEquiv p.1) :=
      IsLocalDiffeomorphAt.comp (𝓡 2) X.surface.carrier
        (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph _)
        (P.smooth_plane _ (by
          show planeEquiv.symm (planeEquiv p.1) ∈ _
          rw [planeEquiv.symm_apply_apply]
          exact ball_subset_ball (by norm_num) hp))
    refine P.isLocalDiffeomorphAt_of_incl G sp
      (h := K.slabMap ∘ Prod.map s (P.plane (G.keep j) ∘ planeEquiv.symm) ∘ heightCoords) ?_
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.Ambient
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X.surface.carrier)
          (heightCoords.isLocalDiffeomorph p) ((s.isLocalDiffeomorph p.2).prodMap hd))
        (K.slabMap_regular hmem).1) ?_ ?_
    · filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds (show p ∈ _ from ⟨hp, hp'⟩)]
        with w hw
      show sp.incl (q (X.disc (G.keep j) w.1, w.2)) =
        K.slabMap (-1 + 1 / 2 * w.2, P.plane (G.keep j) (planeEquiv.symm (planeEquiv w.1)))
      rw [hq _ ⟨trivial, Ioo_subset_Icc_self hw.2⟩, planeEquiv.symm_apply_apply]
      exact P.toAmbient_disc_keep G j (hle hw.1) hw.2.2.le
    · show K.level (K.slabMap (s p.2, P.plane (G.keep j) (planeEquiv.symm (planeEquiv p.1)))) < 0
      refine (K.level_slabMap hmem).trans_lt ?_
      rw [cutoff_of_ge ((show (1 / 8 : ℝ) ≤ 1 by norm_num).trans_eq
        (P.footSq_plane_of_ne G.ne ha hb _).symm)]
      show 1 / 4 - (-1 + 1 / 2 * p.2) ^ 2 + 0 < (0 : ℝ)
      nlinarith [hp'.1, hp'.2]
    · show K.heightSq (K.slabMap (s p.2, P.plane (G.keep j) (planeEquiv.symm (planeEquiv p.1)))) < 1
      refine (K.heightSq_slabMap hmem).trans_lt ?_
      show (-1 + 1 / 2 * p.2) ^ 2 < (1 : ℝ)
      nlinarith [hp'.1, hp'.2]
  · -- the arc
    rintro p ⟨hp, hp'⟩
    let s := HandleSite.affineLine (-1) (one_ne_zero (α := ℝ))
    have hmem : (s p.2, planeEquiv p.1) ∈ HandleSite.tubeDomain :=
      ⟨show |(-1 : ℝ) + 1 * p.2| < 2 from abs_lt.2 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩,
        hhalf (hle hp)⟩
    refine P.isLocalDiffeomorphAt_of_incl G sp
      (h := K.tubeMap ∘ Prod.map s id ∘ heightCoords) ?_
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) K.Ambient
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × EuclideanSpace ℝ (Fin 2))
          (heightCoords.isLocalDiffeomorph p)
          ((s.isLocalDiffeomorph p.2).prodMap
            ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph _)))
        (K.tubeMap_regular hmem).1) ?_ ?_
    · filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds (show p ∈ _ from ⟨hp, hp'⟩)]
        with w hw
      show sp.incl (arcMap X a b q w) = K.tubeMap (-1 + 1 * w.2, planeEquiv w.1)
      rw [arcMap]
      split_ifs with hu
      · rw [hq _ ⟨trivial, hw.2.1.le, hu⟩]
        refine (P.toAmbient_disc_glued G (Or.inl rfl) (hle hw.1) _).trans ?_
        rw [← P.site_disc_false G.ne]
        refine ((P.site G.ne).place_false ⟨by linarith [hw.2.1], by linarith⟩
          (hhalf (hle hw.1))).trans (congrArg (fun u => K.tubeMap (u, planeEquiv w.1)) ?_)
        ring
      · have hr : ‖seamReflection w.1‖ ≤ 1 / 4 := by
          rw [norm_seamReflection]
          exact hle hw.1
        rw [hq _ ⟨trivial, by linarith [hw.2.2], by linarith⟩]
        refine (P.toAmbient_disc_glued G (Or.inr rfl) hr _).trans ?_
        rw [← P.site_disc_true G.ne]
        refine ((P.site G.ne).place_true ⟨by linarith [hw.2.2], by linarith⟩ (hhalf hr)).trans ?_
        rw [← flip_planeEquiv, flip_flip]
        refine congrArg (fun u => K.tubeMap (u, planeEquiv w.1)) ?_
        ring
    · show K.level (K.tubeMap (s p.2, planeEquiv p.1)) < 0
      rw [K.level_tubeMap hmem, cutoff_of_le (by
        rw [norm_planeEquiv]
        nlinarith [norm_nonneg p.1, hle hp])]
      nlinarith [sq_nonneg (s p.2)]
    · show K.heightSq (K.tubeMap (s p.2, planeEquiv p.1)) < 1
      rw [K.heightSq_tubeMap hmem]
      show (-1 + 1 * p.2) ^ 2 < (1 : ℝ)
      nlinarith [hp'.1, hp'.2]

end BordismPresentation.ModularFunctor

end
