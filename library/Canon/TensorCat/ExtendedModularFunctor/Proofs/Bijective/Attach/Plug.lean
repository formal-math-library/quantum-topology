/-
A band glued in the place of a circle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PlugMap

/-!
# Gluing a band along a circle

Gluing one hole of the band to a circle of a surface gives the surface back, with the other hole
in the place of the circle.  The collapse differs from the inclusion of the surface only inside a
disc, so the Lagrangian subspace is unchanged.

## Main definitions

* `BordismPresentation.ModularFunctor.plugGluing`: the gluing.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB BordismB.ParametrizedSurface BordismB.StereoSphere
open Metric Set Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface} {D : S.index → ℂ → S.surface.carrier}
  (hD : ∀ j, IsOpenEmbedding (D j)) (hDe : ∀ j, EqOn (D j) (S.disc j) (closedBall 0 1))
  (hDd : Pairwise fun j k => Disjoint (range (D j)) (range (D k))) (i : S.index)
  {σ : Fin 2 ≃ Fin 2} {e : S2 ≃ₜ S2}
  (he : IsDiscHomeo (S := pairSphere) (T := pairSphere) σ e)

/-- The circles of the surface among those of the surface with the band: the circle `i` is the
hole which goes to it. -/
def plugKeep (i : S.index) (σ : Fin 2 ≃ Fin 2) (j : S.index) : (bandUnion S).index :=
  open Classical in if j = i then .inr (σ.symm 1) else .inl j

include hDe hDd in
/-- The discs of the other circles lie off the plane. -/
theorem disc_notMem_range {j : S.index} (hj : j ≠ i) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    S.disc j z ∉ range (D i) :=
  disjoint_left.1 (hDd hj) ⟨z, hDe j hz⟩

include he in
/-- The hole which goes to the radius `16` is on that radius. -/
theorem glued_disc_of_norm_eq {z : ℂ} (hz : ‖z‖ = 16) :
    -16 / z ∈ closedBall (0 : ℂ) 1 ∧
      pairSphere.disc (σ.symm 0) (-16 / z) = e.symm (pairPoint z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ by norm_num)
  have hv : -16 / z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
  refine ⟨hv, e.injective (((apply_disc_glued he hv).trans ?_).trans (e.apply_symm_apply _).symm)⟩
  rw [pairFlip_pairPoint (div_ne_zero (by norm_num) hz0)]
  congr 1
  field_simp

variable (σ e) in
/-- The collapse on the plane of the circle. -/
def plugCollapsePlane (p : Unit × ℂ) :
    (bandUnion S).Pinched (.inl i) (.inr (σ.symm 0)) :=
  if ‖p.2‖ ≤ 16 then (bandUnion S).pinch _ _ (.inr (e.symm (pairPoint p.2)))
  else (bandUnion S).pinch _ _ (.inl ((squeezeHomeo (hD i)).symm (D i p.2)))

include hDe in
/-- The point which the squeeze takes to the radius `16`. -/
theorem squeezeHomeo_symm_of_norm_eq {z : ℂ} (hz : ‖z‖ = 16) :
    ∃ w ∈ closedBall (0 : ℂ) 1, (squeezeHomeo (hD i)).symm (D i z) = S.disc i w := by
  have hw : z / 16 ∈ closedBall (0 : ℂ) 1 := by simp [hz]
  refine ⟨z / 16, hw, (squeezeHomeo (hD i)).injective ?_⟩
  rw [Homeomorph.apply_symm_apply, ← hDe i hw, squeezeHomeo_apply,
    squeezeFactor_of_le_one (mem_closedBall_zero_iff.1 hw)]
  congr 1
  rw [Complex.real_smul]
  push_cast
  ring

include he hDe in
theorem continuous_plugCollapsePlane : Continuous (plugCollapsePlane hD i σ e) := by
  refine Continuous.if_le ?_ ?_ (continuous_norm.comp continuous_snd) continuous_const
    fun p hp => ?_
  · exact ((bandUnion S).pinch _ _).continuous.comp (continuous_inr.comp
      (e.symm.continuous.comp (continuous_pairPoint.comp continuous_snd)))
  · exact ((bandUnion S).pinch _ _).continuous.comp (continuous_inl.comp
      ((squeezeHomeo (hD i)).symm.continuous.comp ((hD i).continuous.comp continuous_snd)))
  · obtain ⟨hv, hd⟩ := glued_disc_of_norm_eq he hp
    obtain ⟨w, hw, hwe⟩ := squeezeHomeo_symm_of_norm_eq hD hDe i hp
    exact pinch_eq_of_mem (Or.inr ⟨_, hv, congrArg Sum.inr hd⟩)
      (Or.inl ⟨w, hw, congrArg Sum.inl hwe.symm⟩)

variable (σ e) in
/-- The collapse before its continuity. -/
def plugCollapseFun (x : S.surface.carrier) : (bandUnion S).Pinched (.inl i) (.inr (σ.symm 0)) :=
  editPlane (hD i) (plugCollapsePlane hD i σ e)
    (fun p : Unit × S.surface.carrier =>
      (bandUnion S).pinch _ _ (.inl ((squeezeHomeo (hD i)).symm p.2))) ((), x)

include he hDe in
theorem continuous_plugCollapseFun : Continuous (plugCollapseFun hD i σ e) :=
  (continuous_editPlane (hD i) _ _ 17 (continuous_plugCollapsePlane hD hDe i he)
    (((bandUnion S).pinch _ _).continuous.comp (continuous_inl.comp
      ((squeezeHomeo (hD i)).symm.continuous.comp continuous_snd)))
    fun _ z hz => if_neg (by linarith : ¬ ‖z‖ ≤ 16)).comp (Continuous.prodMk_right ())

/-- The collapse near the circle. -/
theorem plugCollapseFun_of_le {z : ℂ} (hz : ‖z‖ ≤ 16) :
    plugCollapseFun hD i σ e (D i z) =
      (bandUnion S).pinch _ _ (.inr (e.symm (pairPoint z))) :=
  (editPlane_apply (hD i) _ _ () z).trans (if_pos hz)

/-- The collapse away from the circle. -/
theorem plugCollapseFun_of_notMem {x : S.surface.carrier}
    (hx : x ∉ D i '' closedBall 0 16) : plugCollapseFun hD i σ e x =
      (bandUnion S).pinch _ _ (.inl ((squeezeHomeo (hD i)).symm x)) := by
  by_cases hr : x ∈ range (D i)
  · obtain ⟨z, rfl⟩ := hr
    exact (editPlane_apply (hD i) _ _ () z).trans
      (if_neg fun h => hx (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h)))
  · exact editPlane_of_notMem (hD i) _ _ () hr

include he hDe in
theorem plugCollapseFun_plugMap {x : (bandUnion S).surface.carrier}
    (hx : x ∈ (bandUnion S).body) :
    plugCollapseFun hD i σ e (plugMap (hD i) e x) = (bandUnion S).pinch _ _ x := by
  rcases x with x | p
  · rw [plugMap_inl]
    by_cases hm : squeezeHomeo (hD i) x ∈ D i '' closedBall 0 16
    · obtain ⟨z, hz, hzx⟩ := hm
      obtain ⟨w, rfl⟩ : x ∈ range (D i) := by
        by_contra h
        rw [squeezeHomeo_of_notMem (hD i) h] at hzx
        exact h ⟨z, hzx⟩
      rw [squeezeHomeo_apply] at hzx
      obtain rfl := (hD i).injective hzx
      rw [mem_closedBall_zero_iff] at hz
      have h16 := le_antisymm hz (sixteen_le_norm_squeeze
        (one_le_norm_of_mem_body (hDe i) (inl_mem_body_surfaceSum.1 hx)))
      have hw : w ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (norm_eq_one_of_squeeze h16).le
      obtain ⟨hv, hd⟩ := glued_disc_of_norm_eq he h16
      rw [squeezeHomeo_apply, plugCollapseFun_of_le hD i h16.le]
      exact pinch_eq_of_mem (Or.inr ⟨_, hv, congrArg Sum.inr hd⟩)
        (Or.inl ⟨w, hw, congrArg Sum.inl (hDe i hw).symm⟩)
    · rw [plugCollapseFun_of_notMem hD i hm, Homeomorph.symm_apply_apply]
  · obtain ⟨z, hz, hpz⟩ := exists_pairPoint_eq he (inr_mem_body_surfaceSum.1 hx)
    exact ((congrArg (plugCollapseFun hD i σ e) (plugMap_inr_of_eq (hD i) e hpz)).trans
      (plugCollapseFun_of_le hD i hz.2)).trans
      (congrArg (fun q => (bandUnion S).pinch _ _ (.inr q))
        ((congrArg e.symm hpz).trans (e.symm_apply_apply p)))

include he hDe hDd in
theorem plugCollapseFun_disc (j : S.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    plugCollapseFun hD i σ e (S.disc j z) =
      (bandUnion S).pinch _ _ ((bandUnion S).disc (plugKeep i σ j) z) := by
  by_cases hj : j = i
  · subst hj
    rw [plugKeep, if_pos rfl, ← hDe j hz, plugCollapseFun_of_le hD j
      ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))]
    exact congrArg (fun q => (bandUnion S).pinch _ _ (.inr q))
      ((congrArg e.symm (apply_disc_kept he hz).symm).trans (e.symm_apply_apply _))
  · have hn := disc_notMem_range hDe hDd i hj hz
    rw [plugKeep, if_neg hj, plugCollapseFun_of_notMem hD i fun h => hn (image_subset_range _ _ h)]
    refine congrArg (fun q => (bandUnion S).pinch _ _ (.inl q)) ((squeezeHomeo (hD i)).injective ?_)
    rw [Homeomorph.apply_symm_apply, squeezeHomeo_of_notMem (hD i) hn]

theorem range_plugKeep :
    range (plugKeep i σ) = ({.inl i, .inr (σ.symm 0)}ᶜ : Set (bandUnion S).index) := by
  classical
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    simp only [plugKeep, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    split_ifs with hj <;> simp [hj]
  · intro hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases x with j | k
    · exact ⟨j, if_neg fun h => hx.1 (congrArg Sum.inl h)⟩
    · refine ⟨i, (if_pos rfl).trans (congrArg Sum.inr ?_)⟩
      have hk : σ k ≠ 0 := fun h => hx.2 (congrArg Sum.inr (σ.eq_symm_apply.2 h))
      exact σ.symm_apply_eq.2 (by omega)

include hDe hDd he in
theorem plugMap_disc (j : S.index) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    plugMap (hD i) e ((bandUnion S).disc (plugKeep i σ j) w) = S.disc j w := by
  have hw' := sphere_subset_closedBall hw
  by_cases hj : j = i
  · subst hj
    rw [plugKeep, if_pos rfl]
    exact (plugMap_inr_of_eq (hD j) e (apply_disc_kept he hw').symm).trans (hDe j hw')
  · rw [plugKeep, if_neg hj]
    exact squeezeHomeo_of_notMem (hD i) (disc_notMem_range hDe hDd i hj hw')

/-- **The band glued by one hole to the circle `i` gives the surface back.** -/
def plugGluing : Gluing (bandUnion S) (.inl i) (.inr (σ.symm 0)) S where
  ne := Sum.inl_ne_inr
  keep := plugKeep i σ
  injective_keep j k h := by
    classical
    simp only [plugKeep] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact Sum.inl_injective h
  range_keep := range_plugKeep i
  toFun := plugMap (hD i) e
  continuousOn_toFun := continuousOn_plugMap (hD i) he
  image_body := image_plugMap (hD i) he (hDe i) fun _ hz =>
    mem_body_of_one_le_norm hD hDe hDd i hz
  toFun_eq_iff _ hx _ hy := plugMap_eq_iff (hD i) he (hDe i) hx hy
  toFun_disc j _ hw := plugMap_disc hD hDe hDd i he j hw
  preserves := preserves_plugMap (hD i) he (hDe i)
  collapse := ⟨plugCollapseFun hD i σ e, continuous_plugCollapseFun hD hDe i he⟩
  collapse_toFun _ hx := plugCollapseFun_plugMap hD hDe i he hx
  collapse_disc j _ hz := plugCollapseFun_disc hD hDe hDd i he j hz
  lagrangian_eq := by
    let ιS : C(S.surface.carrier, (bandUnion S).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
    let q := (bandUnion S).pinch (.inl i) (.inr (σ.symm 0))
    have hC : singularCohomologyB.map ℝ ℝ 1
        (⟨plugCollapseFun hD i σ e, continuous_plugCollapseFun hD hDe i he⟩ :
          C(S.surface.carrier, _)) = singularCohomologyB.map ℝ ℝ 1 (q.comp ιS) := by
      refine map_eq_of_eqOn_compl_disc (hD i) (R := 31) (by norm_num) fun x hx => ?_
      refine (plugCollapseFun_of_notMem hD i
        fun h => hx (image_mono (closedBall_subset_closedBall (by norm_num)) h)).trans ?_
      refine congrArg (fun y => q (Sum.inl y)) ((squeezeHomeo (hD i)).injective ?_)
      rw [Homeomorph.apply_symm_apply, squeezeHomeo_of_notMem_disc (hD i) hx]
    have hL : (bandUnion S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 q) =
        S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (q.comp ιS)) := by
      have : Subsingleton (singularCohomologyB ℝ pairSphere.surface.carrier ℝ 1) :=
        subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
      ext y
      refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · rw [Submodule.mem_comap, singularCohomologyB.map_comp]
        exact h.1
      · rw [Submodule.mem_comap, singularCohomologyB.map_comp] at h
        exact h
      · exact (congrArg (· ∈ pairSphere.lagrangian) (Subsingleton.elim _ 0)).mpr
          (Submodule.zero_mem _)
    have hsurj : Surjective (singularCohomologyB.map ℝ ℝ 1 (q.comp ιS)) := by
      let r : C((bandUnion S).surface.carrier, S.surface.carrier) :=
        ⟨Sum.elim id fun _ => D i 0, continuous_id.sumElim continuous_const⟩
      intro c
      obtain ⟨y, hy⟩ := surjective_map_pinch (bandUnion S)
        (Sum.inl_ne_inr : (Sum.inl i : (bandUnion S).index) ≠ .inr (σ.symm 0))
        (singularCohomologyB.map ℝ ℝ 1 r c)
      refine ⟨y, ?_⟩
      rw [singularCohomologyB.map_comp, LinearMap.comp_apply, hy, ← LinearMap.comp_apply,
        ← singularCohomologyB.map_comp, show r.comp ιS = ContinuousMap.id _ from rfl,
        singularCohomologyB.map_id, LinearMap.id_apply]
    rw [hC, hL, Submodule.map_comap_eq_of_surjective hsurj]

end BordismPresentation.ModularFunctor

end
