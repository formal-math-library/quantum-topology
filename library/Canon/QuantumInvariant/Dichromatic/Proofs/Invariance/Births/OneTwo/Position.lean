/-
A ball in a manifold read in space off a surgery link.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands

/-!
# A ball read in space

A surgery onto a manifold can be followed by a motion supported in an embedded copy of space, so
that a given compact part of that copy comes from space off the surgery link.  Loops outside the
copy are read as before.

## Main results

* `HandleCalculus.exists_gluing_reading`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree AmbientIsotopy)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F K : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
  {T : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) Y.carrier}

/-- An embedded copy of space has a point off the new cores and off the image of the pole that
comes from space off the surgery link. -/
theorem exists_point_off_cores (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {E : E3 → Y.carrier}
    (hE : Topology.IsOpenEmbedding E) :
    ∃ x₀ y, y ∉ F.toLink.image ∧ ψ (toSphereThree y) = E x₀ := by
  set B : Set Y.carrier := (⋃ i, range fun t => σ i (t, 0)) ∪ {ψ SphereThree.northPole}
  have hB : interior B = ∅ := by
    refine Canon.interior_eq_empty_of_subset_curves (I := 𝓡 3)
      (γ := fun (i : Option (Fin F.numComponents)) (t : ℝ) =>
        i.elim (ψ SphereThree.northPole) fun i => σ i (t, 0))
      (s := fun _ => univ) (by simp) (fun i t _ => ?_) ?_
    · cases i with
      | none => exact contMDiffAt_const
      | some i =>
        exact ((g.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
          (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)).of_le
            (by simp)
    · rintro y (hy | rfl)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨some i, t, mem_univ t, rfl⟩
      · exact mem_iUnion.2 ⟨none, 0, mem_univ _, rfl⟩
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := not_subset.1 fun hsub : range E ⊆ B => by
    have h : E 0 ∈ interior B := interior_mono hsub
      (hE.isOpen_range.interior_eq.symm ▸ mem_range_self (0 : E3))
    rw [hB] at h
    exact h
  obtain ⟨y, hy, hyE⟩ := g.exists_spatial_eq (y := E x₀) (fun e => hx₀ (.inr e))
    fun i t e => hx₀ (.inl (mem_iUnion.2 ⟨i, t, e⟩))
  exact ⟨x₀, y, hy, hyE⟩

/-- **A ball read in space.**  After a motion supported in an embedded copy of space a compact
part of it comes from space off the surgery link and off loops read outside the copy. -/
theorem exists_gluing_reading (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hd : Disjoint K.toFramedLink.image F.toFramedLink.image)
    (hread : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band i t) = T i t)
    {E : E3 → Y.carrier} (hE : Topology.IsOpenEmbedding E) (hEs : ContMDiff (𝓡 3) (𝓡 3) ∞ E)
    (hEd : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) E p)) (hT : ∀ i t, (T i t).proj ∉ range E)
    {B : Set E3} (hB : IsCompact B) :
    ∃ (ψ' : SphereThree → Y.carrier) (σ' : Fin F.numComponents → ℝ × ℂ → Y.carrier),
      F.toLink.IsSurgeryGluing Y.orientation τ ψ' σ' ∧
      (∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K.toFramedLink.band i t) = T i t) ∧
      ∃ (G : E3 → E3) (U : Set E3), IsOpen U ∧ B ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧ InjOn G U ∧
        (∀ x ∈ U, Bijective (fderiv ℝ G x)) ∧
        ∀ x ∈ U, G x ∉ F.toFramedLink.image ∧ G x ∉ K.toFramedLink.image ∧
          ψ' (toSphereThree (G x)) = E x := by
  obtain ⟨x₀, y, hy, hyE⟩ := exists_point_off_cores g hE
  -- space coordinates near the point
  have hloc := isLocalDiffeomorphAt_gluing g hy
  set ξ : E3 → E3 := hloc.localInverse ∘ E
  have hξ₀ : ξ x₀ = y := by
    show hloc.localInverse (E x₀) = y
    rw [← hyE]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hsrc : E x₀ ∈ hloc.localInverse.source := hyE ▸ hloc.localInverse_mem_source
  have hξc : ContinuousAt ξ x₀ := (hloc.localInverse_contMDiffOn.continuousOn.continuousAt
    (hloc.localInverse_open_source.mem_nhds hsrc)).comp hEs.continuous.continuousAt
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (hEs.continuous.continuousAt.preimage_mem_nhds (hloc.localInverse_open_source.mem_nhds hsrc))
    (hξc.preimage_mem_nhds (F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds
      (by rw [hξ₀]; exact hy))))
  -- the motion
  obtain ⟨R, hR, hBR⟩ := hB.isBounded.subset_ball_lt 0 x₀
  set r : ℝ := min 1 (s / R)
  have hr₀ : 0 < r := lt_min one_pos (div_pos hs hR)
  obtain ⟨H, C, hC, hHC, hHr⟩ :=
    Canon.exists_ambientIsotopy_shrinkBall R hr₀ (min_le_left _ _)
  have hH' : ∀ t x, x ∉ C → H.invFun t x = x := fun t x hx => by
    conv_lhs => rw [← hHC t x hx]
    exact H.left_inv t x
  set χ : E3 → Y.carrier := E ∘ fun p => x₀ + p
  have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ χ :=
    hEs.comp (contDiff_const.add contDiff_id).contMDiff
  have hχd : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) χ p) := fun p => by
    have hadd : HasMFDerivAt (𝓡 3) (𝓡 3) (fun p : E3 => x₀ + p) p
        (ContinuousLinearMap.id ℝ E3) := ((hasFDerivAt_id p).const_add x₀).hasMFDerivAt
    rw [((hEs.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hadd).mfderiv]
    exact (hEd _).comp bijective_id
  have hHd : ∀ t p, Bijective (mfderiv (𝓡 3) (𝓡 3) (H.invFun t) p) := fun t p => by
    have hb := Canon.bijective_differential (I := 𝓡 3) (J := 𝓡 3)
      (({ toFun := H.invFun t
          invFun := H.toFun t
          left_inv := H.right_inv t
          right_inv := H.left_inv t
          contMDiff_toFun := (H.smooth_inv_at t).contMDiff
          contMDiff_invFun := (H.smooth_at t).contMDiff } :
            E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3).isLocalDiffeomorph p) (by simp)
    exact hb
  obtain ⟨Φ, hΦs, hΦE, hΦid, hΦout⟩ := Canon.exists_diffeomorph_extend (I := 𝓡 3) (J := 𝓡 3)
    (hE.comp (Homeomorph.addLeft x₀).isOpenEmbedding) hχs hχd (g := H.invFun)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact H.smooth_inv.contMDiff)
    (fun t => ⟨LeftInverse.injective (H.right_inv t),
      RightInverse.surjective (H.left_inv t)⟩)
    hHd hC hH'
  have h0 : ∀ x, Φ 0 x = x := hΦid 0 (funext fun x => H.symm.map_zero x)
  have hD : Canon.IsOrientationPreserving Y.orientation Y.orientation (Φ 1) := fun x =>
    Canon.Manifold.preservesOrientation_slice (I := 𝓡 3) Y.orientation
      (G := fun q : ℝ × Y.carrier => Φ q.1 q.2) (S := univ) isOpen_univ hΦs.contMDiffOn
      (fun y _ => h0 y) (fun t y _ => Canon.bijective_differential (I := 𝓡 3) (J := 𝓡 3)
        ((Φ t).isLocalDiffeomorph y) (by simp)) 1 (mem_univ x)
  have g' := g.comp_orientationPreserving (Φ 1) hD
  -- the coordinates
  set A : E3 → E3 := fun x => x₀ + r • (x - x₀)
  have hA : ∀ x ∈ ball x₀ R, A x ∈ ball x₀ s := fun x hx => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hx) hr₀) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans_eq
      (div_mul_cancel₀ _ hR.ne')
  have hread' : ∀ x ∈ ball x₀ R, Φ 1 (ψ (toSphereThree (ξ (A x)))) = E x := fun x hx => by
    have h1 : ψ (toSphereThree (ξ (A x))) = E (A x) :=
      hloc.localInverse_right_inv (hball (hA x hx)).1
    have h2 : H.invFun 1 (r • (x - x₀)) = x - x₀ := by
      rw [← hHr _ (mem_ball_iff_norm.1 hx).le, H.left_inv]
    rw [h1]
    exact (hΦE 1 _).trans ((congrArg χ h2).trans (by simp [χ]))
  have hKband : ∀ i t, tangentMap (𝓡 3) (𝓡 3) ((⇑(Φ 1) ∘ ψ) ∘ toSphereThree)
      (K.toFramedLink.band i t) = T i t := fun i t => by
    set b := K.toFramedLink.band i t
    have hb : b.proj ∉ F.toLink.image := fun hm => disjoint_left.1 hd
      (K.toFramedLink.proj_band_mem_image _ t) ((image_toFramedLink F).symm ▸ hm)
    have hc := (isLocalDiffeomorphAt_gluing g hb).mdifferentiableAt (by simp)
    have hp : (ψ ∘ toSphereThree) b.proj = (T i t).proj :=
      congrArg Bundle.TotalSpace.proj (hread i t)
    rw [Function.comp_assoc, tangentMap_comp_at _ ((Φ 1).contMDiff.mdifferentiableAt (by simp)) hc,
      hread i t]
    have hnot : (T i t).proj ∉ χ '' C := fun h => hT i t (by
      obtain ⟨p, -, e⟩ := h
      exact ⟨_, e⟩)
    have hev : ⇑(Φ 1) =ᶠ[𝓝 (T i t).proj] id := eventually_of_mem
      ((hC.image hχs.continuous).isClosed.isOpen_compl.mem_nhds hnot) fun y hy => hΦout 1 y hy
    refine Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (Φ 1) _ _ = _
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  refine ⟨_, _, g', hKband, fun x => ξ (A x), ball x₀ R, isOpen_ball, hBR, fun x hx => ?_,
    fun a ha b hb e => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_, hread' x hx⟩⟩
  · have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ξ (A x) := (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds (hball (hA x hx)).1)).comp _ (hEs _)
    exact ((contMDiffAt_iff_contDiffAt.1 h1).comp x (contDiffAt_const.add
      ((contDiffAt_id.sub contDiffAt_const).const_smul r))).contDiffWithinAt
  · refine hE.injective ?_
    rw [← hread' a ha, ← hread' b hb]
    exact congrArg (fun z => Φ 1 (ψ (toSphereThree z))) e
  · rw [← mfderiv_eq_fderiv]
    have hm := (hball (hA x hx)).2
    have hχ' := (isLocalDiffeomorphAt_gluing g' hm)
    have hG : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => ξ (A x)) x := by
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ξ (A x) := (hloc.localInverse_contMDiffOn.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds (hball (hA x hx)).1)).comp _ (hEs _)
      exact (h1.comp x (contDiffAt_const.add
        ((contDiffAt_id.sub contDiffAt_const).const_smul r)).contMDiffAt).mdifferentiableAt
          (by simp)
    have hev : ((⇑(Φ 1) ∘ ψ) ∘ toSphereThree) ∘ (fun x => ξ (A x)) =ᶠ[𝓝 x] E :=
      eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz => hread' z hz
    have hc := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_comp x (hχ'.mdifferentiableAt (by simp)) hG] at hc
    refine (Bijective.of_comp_iff'
      (Canon.bijective_differential (I := 𝓡 3) (J := 𝓡 3) hχ' (by simp)) _).1 ?_
    have := hEd x
    rw [← hc] at this
    exact this
  · rw [image_toFramedLink F]
    exact (hball (hA x hx)).2
  · intro hm
    rw [image_toFramedLink K] at hm
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    refine hT i t ⟨x, ?_⟩
    change K.curve i t = ξ (A x) at ht
    rw [← hread' x hx, ← ht, ← hKband i t]
    rfl

end HandleCalculus

end
