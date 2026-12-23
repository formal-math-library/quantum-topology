/-
The map of surfaces induced by a map of four-manifolds which keeps the three pieces.
-/
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.PlaneCoordinate
import Canon.Lemmas.Manifold.CylinderDiffeomorph
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Manifold.OrientedManifold
import Canon.Manifold.Orientation.Euclidean
import Canon.Trisection.Manifold

/-!
# Maps of surfaces of sector tubes

A local diffeomorphism of four-manifolds which carries the core of a sector tube into that of
another restricts to a local diffeomorphism of the cores.  When it also carries the pieces into
the pieces it fixes, across the core, the three rays to first order, so that the restriction
preserves orientations.

## Main results

* `HandleCalculus.isLocalDiffeomorphAt_surfaceMap`.
* `HandleCalculus.preservesAt_surfaceMap`.
-/

open Set Function Metric Filter Topology Module
open Trisection Trisection.SphereTrisection
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A linear map of the plane keeping the three rays is a multiple of the identity. -/
theorem eq_smul_of_rayDir {L : E2 →ₗ[ℝ] E2}
    (hL : ∀ c, ∃ s : ℝ, 0 ≤ s ∧ L (rayDir c) = s • rayDir c) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v, L v = r • v := by
  choose s hs hLs using hL
  obtain ⟨h1, h2, h3, h4⟩ := sin_cos_third
  have hsum : rayDir 2 = -(rayDir 0 + rayDir 1) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [rayDir, polar, startAngle, h1, h2, show 2 * π * 2 / 3 = 4 * π / 3 by ring,
      h3, h4]
    ring
  have e : s 2 • rayDir 2 = -(s 0 • rayDir 0 + s 1 • rayDir 1) := by
    rw [← hLs, ← hLs, ← hLs, hsum, map_neg, map_add]
  have e0 := congrArg (fun w : E2 => w 0) e
  have e1 := congrArg (fun w : E2 => w 1) e
  simp [rayDir, polar, startAngle, h1, h2, show 2 * π * 2 / 3 = 4 * π / 3 by ring, h3, h4] at e0 e1
  have h3' : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h21 : s 2 = s 1 := by nlinarith
  have h10 : s 1 = s 0 := by linarith
  refine ⟨s 0, hs 0, fun v => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_add_rayDir v
  rw [map_add, map_smul, map_smul, hLs, hLs, h10, smul_add, smul_comm (s 0) a, smul_comm (s 0) b]

variable {S S' : Manifold.OrientedManifold.{0} (𝓡 2)} {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : S.carrier × E2 → X.carrier} {Φ' : S'.carrier × E2 → X'.carrier}
  {P : Fin 3 → Set X.carrier} {P' : Fin 3 → Set X'.carrier} {j : X.carrier → X'.carrier}
  {α : S.carrier → S'.carrier} {x : S.carrier}

section Tubes

variable (h : IsSectorTube P Φ) (h' : IsSectorTube P' Φ')
  (hj : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (Φ (x, 0)))
  (hα : ∀ᶠ z in 𝓝 x, j (Φ (z, 0)) = Φ' (α z, 0))
include h h' hj hα

/-- The change of tubes near a point of the core. -/
theorem exists_tubeChange :
    ∃ κ : S.carrier × E2 → S'.carrier × E2,
      IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ κ (x, 0) ∧
      κ (x, 0) = (α x, 0) ∧ (∀ᶠ z in 𝓝 x, κ (z, 0) = (α z, 0)) ∧
      ∀ᶠ p in 𝓝 (x, 0), Φ' (κ p) = j (Φ p) := by
  obtain ⟨Q, hQ, heq⟩ := h'.isLocalDiffeomorph (α x, 0)
  have hx := hα.self_of_nhds
  have htg : j (Φ (x, 0)) ∈ Q.target := hx ▸ (heq hQ) ▸ Q.map_source hQ
  have hev : ∀ᶠ p in 𝓝 (x, (0 : E2)), Φ' (Q.symm (j (Φ p))) = j (Φ p) := by
    have hc : ContinuousAt (j ∘ Φ) (x, 0) :=
      hj.contMDiffAt.continuousAt.comp h.isOpenEmbedding.continuous.continuousAt
    filter_upwards [hc.preimage_mem_nhds (Q.open_target.mem_nhds htg)] with p hp
    exact (heq (Q.toPartialEquiv.map_target hp)).trans (Q.toPartialEquiv.right_inv hp)
  have hκ0 : Q.symm (j (Φ (x, 0))) = (α x, 0) :=
    h'.isOpenEmbedding.injective (hev.self_of_nhds.trans hx)
  refine ⟨Q.symm ∘ j ∘ Φ, ?_, hκ0, ?_, hev⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorph _) hj)
      ⟨Q.symm, htg, fun _ _ => rfl⟩
  · filter_upwards [hα, ((continuous_id.prodMk continuous_const).continuousAt
      (x := x)).tendsto.eventually hev] with z hz hz'
    exact h'.isOpenEmbedding.injective (hz'.trans hz)

/-- The map of the cores is smooth at the point. -/
theorem contMDiffAt_surfaceMap : ContMDiffAt (𝓡 2) (𝓡 2) ∞ α x := by
  obtain ⟨κ, hκ, -, hcore, -⟩ := exists_tubeChange h h' hj hα
  refine (contMDiff_fst.contMDiffAt.comp x (hκ.contMDiffAt.comp x
    (contMDiffAt_id.prodMk contMDiffAt_const))).congr_of_eventuallyEq ?_
  filter_upwards [hcore] with z hz
  exact (congrArg Prod.fst hz).symm

omit h h' hj hα in
/-- The differential of a change of tubes on the directions of the core. -/
theorem mfderiv_tubeChange_horizontal {κ : S.carrier × E2 → S'.carrier × E2}
    (hκ : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (x, 0))
    (hcore : ∀ᶠ z in 𝓝 x, κ (z, 0) = (α z, 0)) (hαd : MDifferentiableAt (𝓡 2) (𝓡 2) α x)
    (v : E2) :
    (mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (x, 0) :
        (E2 × E2) →L[ℝ] (E2 × E2)) (v, 0) =
      ((mfderiv (𝓡 2) (𝓡 2) α x : E2 →L[ℝ] E2) v, 0) := by
  set L : (E2 × E2) →L[ℝ] (E2 × E2) := mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (x, 0)
  set ι : S.carrier → S.carrier × E2 := fun z => (z, 0) with hι
  have h1 : κ ∘ ι =ᶠ[𝓝 x] fun z => (α z, (0 : E2)) := hcore
  have h3 := mfderiv_comp x (f := ι) (g := κ) hκ
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have a1 : mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) ι x v = (v, 0) := by
    rw [hι, mfderiv_prod_left]
    rfl
  have a2 : mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun z => (α z, (0 : E2))) x v =
      (mfderiv (𝓡 2) (𝓡 2) α x v, 0) := by
    rw [mfderiv_prodMk hαd mdifferentiableAt_const, mfderiv_const]
    rfl
  exact (congrArg L a1).symm.trans
    ((DFunLike.congr_fun h3 v).symm.trans ((DFunLike.congr_fun h1.mfderiv_eq v).trans a2))

/-- The differential of the map of the cores is bijective. -/
theorem bijective_mfderiv_surfaceMap : Bijective (mfderiv (𝓡 2) (𝓡 2) α x) := by
  obtain ⟨κ, hκ, -, hcore, -⟩ := exists_tubeChange h h' hj hα
  have hhor := mfderiv_tubeChange_horizontal (hκ.mdifferentiableAt (by simp)) hcore
    ((contMDiffAt_surfaceMap h h' hj hα).mdifferentiableAt (by simp))
  set A : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) α x with hA
  have hinj : Injective A := fun v w e => congrArg Prod.fst
    ((hκ.bijective_mfderiv (by simp)).1
      ((hhor v).trans ((congrArg (fun u => ((u, 0) : E2 × E2)) e).trans (hhor w).symm)))
  exact ⟨hinj, A.toLinearMap.injective_iff_surjective.1 hinj⟩

/-- The map of the cores is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_surfaceMap : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ α x := by
  have hev : ∀ᶠ z in 𝓝 x, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (Φ (z, 0)) := by
    obtain ⟨Q, hQ, heq⟩ := hj
    exact (((h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).tendsto
      x).eventually (Q.open_source.mem_nhds hQ)).mono fun z hz => ⟨Q, hz, heq⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (bijective_mfderiv_surfaceMap h h' hj hα)
  filter_upwards [hev, eventually_eventually_nhds.2 hα] with z hz hz'
  exact contMDiffAt_surfaceMap h h' hz hz'

/-- The map of the cores preserves orientation when the map keeps the pieces and orientation. -/
theorem preservesAt_surfaceMap
    (hpr : (S.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ)
    (hpr' : (S'.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X'.orientation Φ')
    (hor : X.orientation.PreservesAt X'.orientation j (Φ (x, 0)))
    (hmem : ∀ᶠ p in 𝓝 (Φ (x, 0)), ∀ c, p ∈ P c → j p ∈ P' c) :
    S.orientation.PreservesAt S'.orientation α x := by
  obtain ⟨κ, hκ, hκ0, hcore, hev⟩ := exists_tubeChange h h' hj hα
  have hκd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (x, 0) :=
    hκ.mdifferentiableAt (by simp)
  have hαd : MDifferentiableAt (𝓡 2) (𝓡 2) α x :=
    (contMDiffAt_surfaceMap h h' hj hα).mdifferentiableAt (by simp)
  -- the change of tubes preserves orientation
  have hpres : (S.orientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (S'.orientation.prod (Manifold.Orientation.euclidean 2)) κ (x, 0) := by
    rcases Manifold.Orientation.preservesAt_or_neg
      (S.orientation.prod (Manifold.Orientation.euclidean 2))
      (S'.orientation.prod (Manifold.Orientation.euclidean 2))
      (hκ.bijective_mfderiv (by simp)) with hp | hp
    · exact hp
    refine absurd ?_ ((hor.comp (hpr (x, 0)) (hj.mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))).not_neg)
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.PreservesAt.comp ?_ hp
        ((h'.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hκd) hev
    exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (hpr' _)
  -- its differential
  set L : (E2 × E2) →L[ℝ] (E2 × E2) :=
    mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (x, 0) with hL
  set A : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) α x with hA
  have hhor : ∀ v, L (v, 0) = (A v, 0) := mfderiv_tubeChange_horizontal hκd hcore hαd
  have hray : ∀ c, ∃ s : ℝ, 0 ≤ s ∧ (L (0, rayDir c)).2 = s • rayDir c := fun c => by
    let γ : ℝ → S.carrier × E2 := fun t => (x, t • rayDir c)
    have hγ0 : γ 0 = (x, 0) := by simp [γ]
    have hline : HasDerivAt (fun t : ℝ => t • rayDir c) (rayDir c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (rayDir c)
    have hγd : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).prod (𝓡 2)) γ 0 :=
      mdifferentiableAt_const.prodMk hline.differentiableAt.mdifferentiableAt
    have d1 : mfderiv 𝓘(ℝ) ((𝓡 2).prod (𝓡 2)) γ 0 (1 : ℝ) = (0, rayDir c) := by
      rw [mfderiv_prodMk mdifferentiableAt_const hline.differentiableAt.mdifferentiableAt,
        mfderiv_const, mfderiv_eq_fderiv]
      have hd1 : fderiv ℝ (fun t : ℝ => t • rayDir c) 0 1 = rayDir c := by
        rw [fderiv_apply_one_eq_deriv, hline.deriv]
      exact Prod.ext rfl hd1
    have hκ' : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (γ 0) := by
      rw [hγ0]
      exact hκd
    have hκL : mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) κ (γ 0) = L := by
      rw [hγ0]
    have hcd : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).prod (𝓡 2)) (κ ∘ γ) 0 := hκ'.comp 0 hγd
    have hfd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (Prod.snd ∘ κ ∘ γ) 0 :=
      mdifferentiableAt_snd.comp 0 hcd
    have d2 : mfderiv 𝓘(ℝ) (𝓡 2) (Prod.snd ∘ κ ∘ γ) 0 (1 : ℝ) = (L (0, rayDir c)).2 := by
      have e1 := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡 2).prod (𝓡 2))
        (I'' := 𝓡 2) (f := κ ∘ γ) (g := Prod.snd) 0 mdifferentiableAt_snd hcd) (1 : ℝ)
      have e2 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hκ' hγd) (1 : ℝ)
      refine e1.trans ?_
      rw [mfderiv_snd]
      show Prod.snd _ = _
      exact congrArg Prod.snd (e2.trans ((congrArg _ d1).trans (DFunLike.congr_fun hκL _)))
    have hder : HasDerivAt (fun t => (κ (γ t)).2) (L (0, rayDir c)).2 0 := by
      have h5 : DifferentiableAt ℝ (Prod.snd ∘ κ ∘ γ) 0 :=
        mdifferentiableAt_iff_differentiableAt.1 hfd
      rw [mfderiv_eq_fderiv] at d2
      have h6 := h5.hasDerivAt
      rw [← fderiv_apply_one_eq_deriv] at h6
      exact d2 ▸ h6
    refine eq_smul_rayDir_of_hasDerivAt hder (by rw [hγ0, hκ0]) c (σ := fun _ => 0)
      tendsto_const_nhds ?_
    have hγc : Tendsto γ (𝓝[>] 0) (𝓝 (x, 0)) := hγ0 ▸
      ((continuous_const.prodMk (continuous_id.smul continuous_const)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds)
    filter_upwards [hγc.eventually hev,
      hγc.eventually ((h.isOpenEmbedding.continuous.tendsto _).eventually hmem),
      self_mem_nhdsWithin] with t ht htm (ht0 : 0 < t)
    have hsec : ∀ d, (γ t).2 ∈ Trisection.sector d → (κ (γ t)).2 ∈ Trisection.sector d :=
      fun d hd => by
        have h1 : γ t ∈ Φ ⁻¹' P d := (h.preimage_eq d).ge ⟨mem_univ _, hd⟩
        have h2 : κ (γ t) ∈ Φ' ⁻¹' P' d := by
          rw [mem_preimage, ht]
          exact htm d h1
        exact ((h'.preimage_eq d).le h2).2
    obtain ⟨h1, h2⟩ := smul_rayDir_mem_ray c ht0.le
    obtain ⟨s, hs, e⟩ := mem_ray.1 (show (κ (γ t)).2 ∈ ray c from ⟨hsec _ h1, hsec _ h2⟩)
    exact ⟨s, by simpa using hs, e⟩
  obtain ⟨r, hr, hvert⟩ := eq_smul_of_rayDir
    (L := ((ContinuousLinearMap.snd ℝ _ _).comp
      (L.comp (ContinuousLinearMap.inr ℝ _ _))).toLinearMap)
    hray
  have hLbij : Bijective L := hκ.bijective_mfderiv (by simp)
  have hr0 : 0 < r := by
    refine hr.lt_of_ne fun h0 => ?_
    obtain ⟨⟨v, w⟩, hvw⟩ := hLbij.2 ((0 : E2), rayDir 0)
    have : (L (v, w)).2 = r • w := by
      rw [show ((v, w) : E2 × E2) = (v, 0) + (0, w) by
        simp, map_add, hhor, Prod.snd_add, zero_add]
      exact hvert w
    rw [hvw, ← h0, zero_smul] at this
    exact one_ne_zero ((norm_rayDir 0).symm.trans (by rw [show rayDir 0 = 0 from this, norm_zero]))
  -- deform the differential to the product
  have hprod : (S.orientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (S'.orientation.prod (Manifold.Orientation.euclidean 2))
      (Prod.map α (id : E2 → E2)) (x, 0) := by
    have hd : mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (Prod.map α (id : E2 → E2)) (x, 0) =
        A.prodMap (ContinuousLinearMap.id ℝ E2) := by
      rw [mfderiv_prodMap hαd mdifferentiableAt_id, mfderiv_id]
      rfl
    have hc : Manifold.CarriesOrientation (E := E2 × E2) (E' := E2 × E2)
        ((S.orientation.prod (Manifold.Orientation.euclidean 2)).toFun (x, 0))
        ((S'.orientation.prod (Manifold.Orientation.euclidean 2)).toFun (α x, 0)) L := by
      have := Manifold.Orientation.preservesAt_iff_carriesOrientation.1 hpres
      rwa [hκ0] at this
    refine Manifold.Orientation.preservesAt_iff_carriesOrientation.2 ?_
    rw [hd]
    refine hc.of_segment fun s hs => ?_
    have hval : ∀ v w, ((1 - s) • L + s • A.prodMap
        (ContinuousLinearMap.id ℝ E2)) (v, w) =
        (A v + (1 - s) • (L (0, w)).1, ((1 - s) * r + s) • w) := fun v w => by
      have e : L (v, w) = (A v + (L (0, w)).1, r • w) := by
        rw [show ((v, w) : E2 × E2) = (v, 0) + (0, w)
          by simp, map_add, hhor]
        exact Prod.ext rfl ((zero_add _).trans (hvert w))
      simp [e, add_smul, smul_smul, smul_add]
      rw [add_right_comm, ← add_smul, sub_add_cancel, one_smul]
    have hne : (1 - s) * r + s ≠ 0 := by
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa using hr0.ne'
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hr]
    have hAb : Bijective (⇑A) := bijective_mfderiv_surfaceMap h h' hj hα
    refine ⟨fun p q e => ?_, fun p => ?_⟩
    · rw [hval, hval, Prod.ext_iff] at e
      have e2 : p.2 = q.2 := smul_right_injective _ hne e.2
      have e1 := e.1
      simp only [e2] at e1
      exact Prod.ext (hAb.1 (add_right_cancel e1)) e2
    · set w := ((1 - s) * r + s)⁻¹ • p.2
      obtain ⟨v, hv⟩ := hAb.2 (p.1 - (1 - s) • (L (0, w)).1)
      refine ⟨(v, w), ?_⟩
      rw [hval, show A v = p.1 - (1 - s) • (L (0, w)).1 from hv, sub_add_cancel,
        smul_inv_smul₀ hne]
  exact hprod.fst_of_prodMap (Manifold.Orientation.preservesAt_id _ _)
    (bijective_mfderiv_surfaceMap h h' hj hα) hαd
    mdifferentiableAt_id


end Tubes

end HandleCalculus

end
