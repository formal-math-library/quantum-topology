import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc
import Canon.Knot.Complement
import Canon.Lemmas.Checks.Virtual.VerticalCut
import Canon.Lemmas.Links.Proofs.Skein.SmoothDisc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Surface.CurveInDisc
import Canon.Lemmas.Virtual.TorusIrreducible
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Irreducible links and essential annuli

A link in a thickened surface is irreducible exactly when no annulus in its complement that is
isotopic to a vertical one is essential: each such annulus bounds a ball in the complement.

If the surface cannot be cut along any circle off the projection of the link, then each such circle
lies in an open disc off the projection, and in an open disc a circle bounds a disc, by the smooth
Schoenflies theorem.

## Main results

* `Virtual.SurfaceLink.exists_isSmoothDisc_frontier_eq`: circles in an open disc of a surface.
* `Virtual.SurfaceLink.exists_isSmoothDisc_of_forall_not_isVerticalDestabilisation`: circles off the
  projection.
* `Virtual.SurfaceLink.isIrreducible_iff_forall_annulus`.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Virtual.SurfaceLink

/-- A smooth circle in a smooth open disc of a surface is the boundary of a smooth closed disc in
that open disc. -/
theorem exists_isSmoothDisc_frontier_eq (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
    {Θ : ℂ → P.S} (hΘ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) P.model ∞ Θ) (hi : Injective Θ)
    (hc : c.carrier ⊆ range Θ) :
    ∃ D, IsSmoothDisc P.model D ∧ frontier D = c.carrier ∧ D ⊆ range Θ := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  let γ : ℝ → P.S := fun t => c 0 (2 * Real.pi * t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) P.model ∞ γ :=
    (c.contMDiff 0).comp (contDiff_const.mul contDiff_id).contMDiff
  have hγr : range γ = c.carrier := by
    ext y
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨0, _, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨t / (2 * Real.pi), by
        simp only [γ, mul_div_cancel₀ _ hπ, Subsingleton.elim i 0]⟩
  have himm : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) P.model γ t) := fun t => by
    refine (injective_iff_map_eq_zero _).2 fun (r : ℝ) hr => by_contra fun hr0 : r ≠ 0 => ?_
    refine Surface.CircleImmersion.mfderiv_comp_mul_ne_zero (c.contMDiff 0) hπ
      (t := t) (c.mfderiv_ne_zero 0 _) (ContinuousLinearMap.ext fun v : ℝ => ?_)
    have h := (mfderiv 𝓘(ℝ, ℝ) P.model γ t).map_smul (v / r) r
    rw [hr, smul_zero] at h
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) P.model γ t) (div_mul_cancel₀ v hr0).symm).trans h
  obtain ⟨l, hl, hlc⟩ := Published.Links.SmoothDisc.exists_isLoop_comp_eq hΘ hi hγ
    (fun t => by simp only [γ, mul_add, mul_one, c.periodic 0 _]) himm
    (fun t t' h => by
      obtain ⟨-, k, hk⟩ := c.injective h
      exact ⟨-k, mul_left_cancel₀ hπ (by push_cast; linear_combination -hk)⟩)
    (hγr.trans_subset hc)
  obtain ⟨Φ, hΦ⟩ := Standardisation.exists_disc_param hl
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hd : IsLocalDiffeomorph (𝓡 2) P.model ∞ (Θ ∘ Φ ∘ L) := fun x =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.trans Φ).isLocalDiffeomorph x).comp
      (K := P.model) (P := P.S) (hΘ (Φ (L x)))
  have hdi : Injective (Θ ∘ Φ ∘ L) := hi.comp (Φ.injective.comp L.injective)
  refine ⟨_, ⟨_, hd.contMDiff, hdi, fun z => ((hd z).mfderivToContinuousLinearEquiv
    (by simp)).injective, rfl⟩, ?_, (image_subset_range _ _).trans (range_comp_subset_range _ _)⟩
  have hcl : IsClosed ((Θ ∘ Φ ∘ L) '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hd.contMDiff.continuous).isClosed
  rw [← image_preimage_eq_of_subset (hcl.frontier_subset.trans (image_subset_range _ _)),
    hd.isOpenMap.preimage_frontier_eq_frontier_preimage hd.contMDiff.continuous,
    preimage_image_eq _ hdi, frontier_closedBall _ one_ne_zero, image_comp, image_comp,
    L.image_sphere, map_zero, ← hγr, Standardisation.image_sphere_of_param hΦ, ← range_comp]
  exact congrArg range (funext hlc)

/-- If a link in a thickened surface has no vertical destabilisation, then each circle off its
projection is the boundary of a disc off the projection. -/
theorem exists_isSmoothDisc_of_forall_not_isVerticalDestabilisation (P : SurfaceLink)
    (h : ∀ Q, ¬P.IsVerticalDestabilisation Q) (c : Knot.Link P.model P.S 1)
    (hc : ∀ p ∈ P.link.carrier, p.1 ∉ c.carrier) :
    ∃ D, IsSmoothDisc P.model D ∧ frontier D = c.carrier ∧ ∀ p ∈ P.link.carrier, p.1 ∉ D := by
  obtain ⟨X, e, -⟩ := Checks.VerticalCut.exists_closedOrientedManifold P.finrank_eq P.orientation
  obtain ⟨hγ, hγr⟩ := Checks.VerticalCut.isLoop_knot c e
  set K : Set X.carrier := (fun p => e p.1) '' P.link.carrier
  have hKc : IsClosed K :=
    (P.link.isCompact_carrier.image (e.continuous.comp continuous_fst)).isClosed
  have hK : ∀ Z : Set X.carrier, IsClopen Z → Z.Nonempty → (Z ∩ K).Nonempty := by
    rintro Z hZ ⟨x, hx⟩
    obtain ⟨i, t, hit⟩ := P.meets (e.symm x, 0)
    exact ⟨_, (hZ.preimage (e.continuous.comp continuous_fst)).connectedComponent_subset
      (show e (e.symm x) ∈ Z by simpa) hit, _, P.link.apply_mem_carrier i t, rfl⟩
  have hcut : ∀ δ : ℝ → X.carrier, Skein.KCF.IsLoop (𝓡 2) δ → Disjoint (range δ) K →
      ∃ x ∉ range δ, Disjoint (connectedComponentIn (range δ)ᶜ x) K := by
    intro δ hδ hδK
    by_contra! hno
    have hπ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have hδ' : Skein.KCF.IsLoop P.model (e.symm ∘ δ) :=
      hδ.comp (fun t => e.symm.isLocalDiffeomorph _) e.symm.injective.injOn
    let d : Knot.Link P.model P.S 1 :=
      { toFun := fun _ t => (e.symm ∘ δ) ((2 * Real.pi)⁻¹ * t)
        contMDiff' := fun _ => hδ'.contMDiff.comp (contDiff_const.mul contDiff_id).contMDiff
        periodic' := fun _ t => by
          simp only [mul_add]
          rw [inv_mul_cancel₀ (by positivity)]
          exact hδ'.periodic _
        mfderiv_ne_zero' := fun _ t => Surface.CircleImmersion.mfderiv_comp_mul_ne_zero
          hδ'.contMDiff hπ (hδ'.mfderiv_ne_zero _)
        injective' := fun i j s t h => by
          obtain ⟨k, hk⟩ := hδ'.eq_add_int _ _ h
          refine ⟨Subsingleton.elim i j, -k, mul_left_cancel₀ hπ ?_⟩
          push_cast
          field_simp at hk ⊢
          linarith }
    have hd : ∀ y, y ∈ d.carrier ↔ e y ∈ range δ := fun y => by
      rw [Knot.Link.mem_carrier]
      constructor
      · rintro ⟨i, t, rfl⟩
        exact ⟨_, (e.apply_symm_apply _).symm⟩
      · rintro ⟨t, ht⟩
        refine ⟨0, 2 * Real.pi * t, ?_⟩
        show e.symm (δ ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) = y
        rw [inv_mul_cancel_left₀ (by positivity), ht, e.symm_apply_apply]
    have hdP : ∀ i t, (P.link i t).1 ∉ d.carrier := fun i t hit =>
      disjoint_left.1 hδK ((hd _).1 hit) ⟨_, P.link.apply_mem_carrier i t, rfl⟩
    obtain ⟨Q, g, hn, hcut, hlink⟩ := Checks.VerticalCut.exists_isCutAlong P d hdP fun x hx => by
      have hx' : e x ∉ range δ := fun h => hx ((hd x).2 h)
      obtain ⟨_, hz, p, hp, rfl⟩ := not_disjoint_iff.1 (hno (e x) hx')
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      refine ⟨i, t, (isPreconnected_connectedComponentIn.image e.symm
        e.symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨e x, mem_connectedComponentIn hx', e.symm_apply_apply x⟩ ?_
          ⟨_, hz, e.symm_apply_apply _⟩⟩
      rintro _ ⟨z, hz, rfl⟩ hzd
      exact connectedComponentIn_subset _ _ hz (e.apply_symm_apply z ▸ (hd _).1 hzd)
    exact h Q ⟨d, g, hn, hcut, hdP, hlink⟩
  obtain ⟨Θ, hΘ, hΘi, hcΘ, hΘK⟩ := Surface.exists_disc_of_isLoop X hK hcut hKc hγ (by
    rw [hγr, disjoint_comm, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, hyp⟩
    exact hc p hp (e.injective hyp ▸ hy))
  let κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  obtain ⟨D, hD, hDc, hDr⟩ := P.exists_isSmoothDisc_frontier_eq c (Θ := e.symm ∘ Θ ∘ κ)
    (fun z => (κ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (K := P.model)
      (P := P.S) ((hΘ (κ z)).comp (K := P.model) (P := P.S) (e.symm.isLocalDiffeomorph _)))
    (e.symm.injective.comp (hΘi.comp κ.injective)) fun y hy => by
      obtain ⟨v, hv⟩ := hcΘ (hγr.symm.subset (mem_image_of_mem e hy))
      exact ⟨κ.symm v, by simp [hv]⟩
  refine ⟨D, hD, hDc, fun p hp hpD => ?_⟩
  obtain ⟨z, hz⟩ := hDr hpD
  exact disjoint_left.1 hΘK (mem_range_self (κ z)) ⟨p, hp, by simp [← hz]⟩

/-- **Irreducible links have no essential annuli**: a link in a thickened surface is irreducible
exactly when each annulus which misses it and is isotopic to a vertical one bounds a thickened
disc, a ball, which misses it. -/
theorem isIrreducible_iff_forall_annulus (P : SurfaceLink) :
    P.IsIrreducible ↔ ∀ (c : Knot.Link P.model P.S 1)
      (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
        (P.S × unitInterval)),
      ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
        (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2) →
      ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞ →
      Disjoint (ψ 1 '' (c.carrier ×ˢ univ)) P.link.carrier →
      ∃ D, IsSmoothDisc P.model D ∧ frontier D = c.carrier ∧
        Disjoint (ψ 1 '' (D ×ˢ univ)) P.link.carrier := by
  -- what the moved set misses is missed by the link moved back
  have hback : ∀ (ψ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval)) (A : Set P.S), Disjoint (ψ '' (A ×ˢ univ)) P.link.carrier ↔
        ∀ p ∈ ψ.symm '' P.link.carrier, p.1 ∉ A := by
    intro ψ A
    rw [disjoint_comm, disjoint_left, forall_mem_image]
    refine forall₂_congr fun q _ =>
      not_congr ⟨?_, fun hq => ⟨_, ⟨hq, trivial⟩, ψ.apply_symm_apply q⟩⟩
    rintro ⟨p, hp, rfl⟩
    rw [ψ.symm_apply_apply]
    exact hp.1
  constructor
  · intro h c ψ hψ hψ0 hdisj
    obtain ⟨h₁, h₂, hiso⟩ := P.exists_isIsotopic_mapDiffeo hψ hψ0
    set L := P.link.mapDiffeo (ψ 1).symm
    have hLc : L.carrier = (ψ 1).symm '' P.link.carrier := Knot.Link.carrier_mapDiffeo _ _
    rw [hback, ← hLc] at hdisj
    obtain ⟨D, hD, hDc, hDL⟩ :=
      (P.withLink L h₁ h₂).exists_isSmoothDisc_of_forall_not_isVerticalDestabilisation
        (fun Q hQ => h ⟨Q, hiso.isDestabilisation hQ.isDestabilisation⟩) c hdisj
    exact ⟨D, hD, hDc, (hback _ _).2 (hLc ▸ hDL)⟩
  · rintro h ⟨Q, c, ψ, g, hψ, hψ0, hdisj, hcut, hlink⟩
    obtain ⟨D, ⟨d, hd, -, hdm, rfl⟩, hDc, hD⟩ := h c ψ hψ hψ0 hdisj
    rw [hback] at hdisj hD
    set D := d '' closedBall 0 1
    refine false_of_isCutAlong_of_disjoint hcut hdisj hlink isOpen_interior ?_
      (hDc ▸ disjoint_interior_frontier) ?_ fun p hp hpD => hD p hp (interior_subset hpD)
    · let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] P.E := (mfderiv (𝓡 2) P.model d 0).toLinearMap
      have hA : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (finrank_euclideanSpace_fin.trans P.finrank_eq.symm)).1 (hdm 0)
      have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun y => hd y) ⟨hdm 0, hA⟩
      exact ⟨d 0, mem_interior_iff_mem_nhds.2 (hloc.map_nhds_eq' ▸
        Filter.image_mem_map (closedBall_mem_nhds 0 one_pos))⟩
    · rw [← hDc, ← closure_eq_interior_union_frontier]
      exact closure_mono interior_subset

end Virtual.SurfaceLink
