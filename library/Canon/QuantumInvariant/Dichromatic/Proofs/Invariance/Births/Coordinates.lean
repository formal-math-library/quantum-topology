/-
Coordinates of space on a small part of a domain in the level.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.SmallUnknot
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level

/-!
# Space coordinates in the level

An embedded domain in the level of a node contains a scaled copy of itself that lies off the cores
of a surgery onto the level and off the point at infinity, so it is read in space off the surgery
link.

## Main results

* `HandleCalculus.exists_space_coordinates`
* `HandleCalculus.tangentMap_space_coordinates`
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} {Φ : ℂ × ℝ → M}

/-- The domain in the level is an embedded part of every copy of the level. -/
theorem IsLevelCopy.exists_domain_lift (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain) (hΦi : InjOn Φ unknotDomain)
    (hΦd : ∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hΦl : MapsTo Φ unknotDomain N.level) :
    ∃ Ψ : ℂ × ℝ → Y.carrier,
      (∀ p ∈ unknotDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ p) ∧
      InjOn Ψ unknotDomain ∧ ∀ p ∈ unknotDomain, j (Ψ p) = Φ p := by
  let U : TopologicalSpace.Opens (ℂ × ℝ) := ⟨unknotDomain, isOpen_unknotDomain⟩
  obtain ⟨g, hg, hjg⟩ := hj.exists_lift hN
    (hΦ.comp_contMDiff contMDiff_subtype_val fun x : U => x.2)
    (fun x : U => hΦl x.2)
  set Ψ : ℂ × ℝ → Y.carrier :=
    Function.extend Subtype.val g fun _ => g ⟨0, by simp [U, unknotDomain]⟩
  have hΨ : ∀ x : U, Ψ x = g x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hjΨ : ∀ p ∈ unknotDomain, j (Ψ p) = Φ p := fun p hp => by
    rw [show Ψ p = g ⟨p, hp⟩ from hΨ ⟨p, hp⟩]
    exact hjg _
  have hs : ∀ p ∈ unknotDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ p := fun p hp =>
    (contMDiffAt_subtype_iff (U := U) (x := ⟨p, hp⟩)).1
      ((hg _).congr_of_eventuallyEq (Eventually.of_forall hΨ))
  refine ⟨Ψ, fun p hp => ?_, fun a ha b hb e => hΦi ha hb (by rw [← hjΨ a ha, e, hjΨ b hb]), hjΨ⟩
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Ψ p) := fun a b e => by
    have hc := mfderiv_comp p (hj.1.mdifferentiableAt (by simp) (x := Ψ p))
      ((hs p hp).mdifferentiableAt (by simp))
    have he : (j ∘ Ψ) =ᶠ[𝓝 p] Φ :=
      eventually_of_mem (isOpen_unknotDomain.mem_nhds hp) hjΨ
    refine hΦd p hp ?_
    rw [← he.mfderiv_eq, hc]
    exact congrArg (mfderiv (𝓡 3) (𝓡 4) j (Ψ p)) e
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Ψ p
  have hrk : finrank ℝ (ℂ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_unknotDomain.mem_nhds hp) hs)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk
      (f := D.toLinearMap)).1 hinj⟩

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Off the surgery link space maps into the manifold by local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_gluing (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ F.toLink.image) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
  (Canon.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := Y.carrier)
    (g.exterior_localDiffeomorph _ fun h =>
      hx (Canon.toSphereThree_injective.mem_set_image.1 h))

/-- **Space coordinates in the level.** A scaled copy of an embedded domain in the level is read
in space off a surgery link glued onto the level. -/
theorem exists_space_coordinates (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain) (hΦi : InjOn Φ unknotDomain)
    (hΦd : ∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hΦl : MapsTo Φ unknotDomain N.level) :
    ∃ (q : ℂ × ℝ) (ε : ℝ) (G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)), 0 < ε ∧
      ContDiffOn ℝ ∞ G unknotDomain ∧ InjOn G unknotDomain ∧
      ∀ p ∈ unknotDomain, q + ε • p ∈ unknotDomain ∧ G p ∉ F.toLink.image ∧
        j (ψ (toSphereThree (G p))) = Φ (q + ε • p) := by
  obtain ⟨Ψ, hΨ, hΨi, hjΨ⟩ := hj.exists_domain_lift hN hΦ hΦi hΦd hΦl
  have h0 : (0 : ℂ × ℝ) ∈ unknotDomain := by simp [unknotDomain]
  -- a point off the cores and off the point at infinity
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
  have hnhds : Ψ '' unknotDomain ∈ 𝓝 (Ψ 0) := by
    have h := hΨ 0 h0
    have hinv : h.localInverse (Ψ 0) = 0 := h.localInverse_left_inv h.localInverse_mem_target
    filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source,
      h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        (hinv.symm ▸ isOpen_unknotDomain.mem_nhds h0)] with y hy hyd
    exact ⟨_, hyd, h.localInverse_right_inv hy⟩
  obtain ⟨y, hy, hyB⟩ := not_subset.1 fun hsub : Ψ '' unknotDomain ⊆ B =>
    (hB ▸ interior_mono hsub (mem_interior_iff_mem_nhds.2 hnhds) : Ψ 0 ∈ (∅ : Set Y.carrier))
  obtain ⟨q, hq, rfl⟩ := hy
  -- its coordinates in space
  obtain ⟨x, hx, hxq⟩ : ∃ x, x ∉ F.toLink.image ∧ ψ (toSphereThree x) = Ψ q := by
    rcases g.cover (Ψ q) with ⟨z, hz, hzq⟩ | ⟨i, t, ht⟩
    · have hz' : z ≠ SphereThree.northPole := fun h => hyB (.inr (by rw [← hzq, h]; rfl))
      obtain ⟨x, rfl⟩ : z ∈ range toSphereThree := by
        rw [Canon.range_toSphereThree]
        exact hz'
      exact ⟨x, fun hx => hz (mem_image_of_mem _ hx), hzq⟩
    · exact absurd (.inl (mem_iUnion.2 ⟨i, t, ht⟩)) hyB
  have hloc := isLocalDiffeomorphAt_gluing g hx
  set ξ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := hloc.localInverse ∘ Ψ
  have hξq : ξ q = x := by
    show hloc.localInverse (Ψ q) = x
    rw [← hxq]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hΨq : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Ψ q := (hΨ q hq).contMDiffAt
  have hsrc : Ψ q ∈ hloc.localInverse.source := hxq ▸ hloc.localInverse_mem_source
  have hξc : ContinuousAt ξ q :=
    ((hloc.localInverse_contMDiffOn.continuousOn.continuousAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp hΨq.continuousAt)
  have hW : unknotDomain ∩ Ψ ⁻¹' hloc.localInverse.source ∩ ξ ⁻¹' F.toLink.imageᶜ ∈ 𝓝 q :=
    inter_mem (inter_mem (isOpen_unknotDomain.mem_nhds hq)
      (hΨq.continuousAt.preimage_mem_nhds (hloc.localInverse_open_source.mem_nhds hsrc)))
      (hξc.preimage_mem_nhds
        (F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds (by rw [hξq]; exact hx)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hA : ∀ p ∈ unknotDomain, q + (r / 5) • p ∈ ball q r := fun p hp => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖p‖ < 5 := by
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      exact ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
    calc r / 5 * ‖p‖ < r / 5 * 5 := mul_lt_mul_of_pos_left this (by positivity)
      _ = r := by ring
  have hread : ∀ p ∈ unknotDomain, ψ (toSphereThree (ξ (q + (r / 5) • p))) =
      Ψ (q + (r / 5) • p) := fun p hp => hloc.localInverse_right_inv (hball (hA p hp)).1.2
  refine ⟨q, r / 5, fun p => ξ (q + (r / 5) • p), by positivity, fun p hp => ?_,
    fun a ha b hb e => ?_,
    fun p hp => ⟨(hball (hA p hp)).1.1, (hball (hA p hp)).2, ?_⟩⟩
  · have hm := hball (hA p hp)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ξ (q + (r / 5) • p) :=
      (hloc.localInverse_contMDiffOn.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds hm.1.2)).comp _ (hΨ _ hm.1.1).contMDiffAt
    exact ((contMDiffAt_iff_contDiffAt.1 h1).comp p
      (contDiffAt_const.add (contDiffAt_id.const_smul (r / 5)))).contDiffWithinAt
  · have h := congrArg (fun z => ψ (toSphereThree z)) e
    simp only [hread a ha, hread b hb] at h
    exact smul_right_injective (ℂ × ℝ) (by positivity : r / 5 ≠ 0)
      (add_left_cancel (hΨi (hball (hA a ha)).1.1 (hball (hA b hb)).1.1 h))
  · rw [hread p hp]
    exact hjΨ _ (hball (hA p hp)).1.1

/-- The differential of space coordinates is that of the scaled domain. -/
theorem tangentMap_space_coordinates (hj : IsLevelCopy N o Y j)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain) {q : ℂ × ℝ} {ε : ℝ}
    {G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hG : ContDiffOn ℝ ∞ G unknotDomain)
    (hread : ∀ p ∈ unknotDomain, q + ε • p ∈ unknotDomain ∧ G p ∉ F.toLink.image ∧
      j (ψ (toSphereThree (G p))) = Φ (q + ε • p))
    {p : ℂ × ℝ} (hp : p ∈ unknotDomain) (v : ℂ × ℝ) :
    tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨G p, fderiv ℝ G p v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) =
      (⟨Φ (q + ε • p), mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ (q + ε • p) (ε • v)⟩ :
        TangentBundle (𝓡 4) M) := by
  obtain ⟨hqp, hGp, hjp⟩ := hread p hp
  have hA : HasFDerivAt (fun x : ℂ × ℝ => q + ε • x) (ε • ContinuousLinearMap.id ℝ (ℂ × ℝ)) p := by
    have h : HasFDerivAt (fun x : ℂ × ℝ => ε • x) (ε • ContinuousLinearMap.id ℝ (ℂ × ℝ)) p :=
      (hasFDerivAt_id p).const_smul ε
    exact h.const_add q
  have hGd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G p :=
    (((hG.contDiffAt (isOpen_unknotDomain.mem_nhds hp))).differentiableAt
      (by simp)).mdifferentiableAt
  have hχ := (isLocalDiffeomorphAt_gluing g hGp).mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt (𝓡 3) (𝓡 4) j ((ψ ∘ toSphereThree) (G p)) :=
    hj.1.mdifferentiableAt (by simp)
  have he : (j ∘ (ψ ∘ toSphereThree)) ∘ G =ᶠ[𝓝 p] Φ ∘ fun x => q + ε • x :=
    eventually_of_mem (isOpen_unknotDomain.mem_nhds hp) fun x hx => (hread x hx).2.2
  have key := DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 4)) v
  rw [mfderiv_comp p (hjd.comp _ hχ) hGd, mfderiv_comp (G p) hjd hχ,
    mfderiv_comp p (((hΦ _ hqp).contMDiffAt
      (isOpen_unknotDomain.mem_nhds hqp)).mdifferentiableAt (by simp))
      hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hA.fderiv]
    at key
  exact Bundle.TotalSpace.ext hjp (heq_of_eq key)

end HandleCalculus

end
