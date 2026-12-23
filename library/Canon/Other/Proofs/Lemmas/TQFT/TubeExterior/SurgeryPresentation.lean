import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes

/-!
# Presentations of a manifold and of a surgery on it

A presented manifold and surgery along tubes in it: after a move of the presentation the tubes and
a given banded link come from space, and the presenting link with positive tubes, joined by the
cores, presents the surgered manifold by the composite map.

## Main results

* `Canon.SpatialFramedLink.exists_surgeryPresentation`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

/-- Squeezing the disc factor keeps the orientation of the cover at the core. -/
theorem preservesOrientationAt_squeeze_zero {δ : ℝ} (hδ : 0 < δ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation SolidTorus.coverManifoldOrientation
      (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) 0 := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hs : HasFDerivAt (squeeze δ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => δ * (√(1 + ‖z‖ ^ 2))⁻¹) 0 := by
      have h : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) 0 := differentiableAt_id.norm_sq ℝ
      exact ((h.const_add 1).sqrt (by simp)).inv (by simp) |>.const_mul δ
    refine ((hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => squeeze_eq hδ z)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have hA : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) A 0 :=
    (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := squeeze δ) (f := Prod.snd) (0 : ℝ × ℂ) hs
      hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [A])
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
    (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) 0).toLinearMap
    SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) 0 = A from
    mfderiv_eq_fderiv.trans hA.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis, A]
  positivity

namespace SpatialFramedLink

variable {M N : ClosedOrientedManifold 3} {n : ℕ} {θ : Fin n → ℝ × ℂ → M.carrier}
  {ρ : Fin n → ℝ × ℂ → N.carrier} {φ : M.carrier → N.carrier}

/-- A presentation of a manifold can be chosen so that, with the cores of positive tubes in the
manifold, it presents the surgery along them, a given banded link off the cores coming from space
off both. -/
theorem exists_surgeryPresentation (H : IsSurgeryExchange M.orientation N.orientation θ ρ φ)
    (hθ : ∀ j p, PreservesOrientationAt SolidTorus.coverManifoldOrientation M.orientation (θ j) p)
    {F₀ : Link} {τ₀ : Fin F₀.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ₀ : SphereThree → M.carrier} {σ₀ : Fin F₀.numComponents → ℝ × ℂ → M.carrier}
    (g₀ : F₀.IsSurgeryGluing M.orientation τ₀ ψ₀ σ₀) (K : FramedLink (𝓡 3) M.carrier)
    (hK : ∀ i t, (K.band i t).proj ∉ tubeCores θ) :
    ∃ (F T : SpatialFramedLink) (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents)
      (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → M.carrier) (σ : Fin F.numComponents → ℝ × ℂ → M.carrier)
      (σT : Fin T.numComponents → ℝ × ℂ → N.carrier) (δ δ₂ : ℝ),
      0 < δ ∧ 0 < δ₂ ∧
      F.toLink.HasTubeFramings τ F.framingNumber ∧
      (∀ i t, F.framing i t = Link.tubeVector τ i t) ∧
      F.toLink.IsSurgeryGluing M.orientation τ ψ σ ∧
      T.toLink.HasTubeFramings τT T.framingNumber ∧
      (∀ a t, T.framing a t = Link.tubeVector τT a t) ∧
      (∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation (standardOrientation 3)
        (τT a) 0) ∧
      T.toLink.IsSurgeryGluing N.orientation τT (φ ∘ ψ) σT ∧
      (∀ i p, τT (e (.inl i)) p = τ i (p.1, squeeze δ₂ p.2)) ∧
      (∀ j p, ψ (toSphereThree (τT (e (.inr j)) p)) = θ j (p.1, squeeze δ p.2)) ∧
      (∀ i (p : ℝ × ℂ), σ i (p.1, squeeze δ₂ p.2) ∉ tubeCores θ) ∧
      (∀ q ∉ T.toLink.sphereImage, q ∉ F.toLink.sphereImage ∧ ψ q ∉ tubeCores θ) ∧
      (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = F.linkingMatrix i i') ∧
      ∀ i t, ∃ x ∉ T.toLink.image, ψ (toSphereThree x) = (K.band i t).proj := by
  obtain ⟨τ₁, σ₁, G₁, hpos₁, -, hsub, -⟩ := g₀.isSurgeryExchange.exists_positive
  have hav : ∀ i p, τ₁ i p ≠ northPole := fun i p => by
    obtain ⟨q, hq⟩ := hsub i p
    exact hq ▸ toSphereThree_ne_northPole _
  have hT₁ := G₁.source_tubes.ofSphereThree hav
  have G₁' : IsSurgeryExchange (ManifoldOrientation.sphere 3) M.orientation
      (fun i p => toSphereThree (ofSphereThree (τ₁ i p))) σ₁ ψ₀ := by
    simpa only [toSphereThree_ofSphereThree (hav _ _)] using G₁
  let F : SpatialFramedLink :=
    ⟨hT₁.coreLink, Link.tubeVector fun i p => ofSphereThree (τ₁ i p),
      hT₁.isOpenTubeFamily.isFraming_tubeVector⟩
  have hτ : F.toLink.HasTubeFramings (fun i p => ofSphereThree (τ₁ i p)) F.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hT₁.isOpenTubeFamily
      fun i => F.hasPushOffLinking_framingNumber i
  have hposF : ∀ i, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (fun p => ofSphereThree (τ₁ i p)) 0 := fun i =>
    PreservesOrientationAt.of_comp_left (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _)
      ((hpos₁ i 0).congr (Filter.Eventually.of_forall
        fun p => toSphereThree_ofSphereThree (hav i p)))
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((hT₁.contDiff i).differentiable (by simp) _).mdifferentiableAt
  have gF₀ : F.toLink.IsSurgeryGluing M.orientation (fun i p => ofSphereThree (τ₁ i p)) ψ₀ σ₁ :=
    hT₁.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange G₁'
  obtain ⟨D, -, gF, hdθ, hdK⟩ := gF₀.exists_general_position H.source_tubes K
  obtain ⟨δ, δ₂, τT, σT, hδ, hδ₂, hT, G, hl, hr, hout, -, hq⟩ :=
    gF.exists_combinedGluing H hdθ
  let T : SpatialFramedLink :=
    ⟨hT.coreLink, Link.tubeVector τT, hT.isOpenTubeFamily.isFraming_tubeVector⟩
  have hτT : T.toLink.HasTubeFramings τT T.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hT.isOpenTubeFamily
      fun i => T.hasPushOffLinking_framingNumber i
  have gT := hT.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange G
  have hc : T.toLink.sphereImage = tubeCores fun a p => toSphereThree (τT a p) :=
    hT.isOpenTubeFamily.tubeCores_toSphereThree.symm
  let e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents := finSumFinEquiv
  have hq' : ∀ q ∉ T.toLink.sphereImage,
      q ∉ F.toLink.sphereImage ∧ (D ∘ ψ₀) q ∉ tubeCores θ := fun q hm => hq q (hc ▸ hm)
  refine ⟨F, T, e, _, τT, _, _, σT, δ, δ₂, hδ, hδ₂, hτ, fun _ _ => rfl, gF, hτT, fun _ _ => rfl,
    fun a => ?_, gT, hl, hr, fun i p => (hout i p).1, hq', fun i i' => ?_, fun i t => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · rw [show τT (Fin.castAdd n i) = fun p => ofSphereThree (τ₁ i (p.1, squeeze δ₂ p.2)) from
        funext (hl i)]
      have h0 : ((0 : ℝ × ℂ).1, squeeze δ₂ (0 : ℝ × ℂ).2) = 0 := by simp [squeeze_zero]
      exact PreservesOrientationAt.comp (g := fun p => ofSphereThree (τ₁ i p))
        (h0.symm ▸ hposF i) (preservesOrientationAt_squeeze_zero hδ₂)
        ((hT₁.contDiff i).differentiable (by simp) _).mdifferentiableAt
        ((isLocalDiffeomorphAt_squeeze hδ₂ 0).mdifferentiableAt (by simp))
    have hm : toSphereThree (τT (Fin.natAdd F.numComponents j) 0) ∉ F.toLink.sphereImage := by
      rw [← hτ.1.tubeCores_toSphereThree]
      intro hm
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      have h2 := (hT.eq_imp (Fin.castAdd n i) (Fin.natAdd F.numComponents j) (t, 0) 0 (by
        rw [hl]
        simpa [squeeze_zero] using toSphereThree_injective ht)).1
      have hv := congrArg Fin.val h2
      simp at hv
      omega
    have hloc := gF.exterior_localDiffeomorph _ hm
    have hsm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        (fun p => toSphereThree (τT (Fin.natAdd F.numComponents j) p)) 0 :=
      ((hT.isOpenTubeFamily.isTubeSystem_toSphereThree).isLocalDiffeomorph _ 0).mdifferentiableAt
        (by simp)
    refine PreservesOrientationAt.of_comp_left (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _) ?_
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((hT.contDiff _).differentiable (by simp) _).mdifferentiableAt
    refine PreservesOrientationAt.of_comp_left (g := D ∘ ψ₀)
      (f := fun p => toSphereThree (τT (Fin.natAdd F.numComponents j) p))
      (gF.isSurgeryExchange.preservesOrientationAt (hτ.1.tubeCores_toSphereThree ▸ hm)) ?_
      (hloc.mdifferentiableAt (by simp)) hsm
    rw [show (D ∘ ψ₀) ∘ (fun p => toSphereThree (τT (Fin.natAdd F.numComponents j) p)) =
      θ j ∘ fun p : ℝ × ℂ => (p.1, squeeze δ p.2) from funext (hr j)]
    exact (hθ j _).comp (preservesOrientationAt_squeeze_zero hδ)
      ((H.source_tubes.isLocalDiffeomorph j _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_squeeze hδ 0).mdifferentiableAt (by simp))
  · have hcurve : ∀ k, T.curve (e (.inl k)) = F.curve k := fun k => funext fun t => by
      show τT (Fin.castAdd n k) (t, 0) = ofSphereThree (τ₁ k (t, 0))
      rw [hl, squeeze_zero]
    by_cases hii : i = i'
    · subst hii
      rw [show T.linkingMatrix (e (.inl i)) (e (.inl i)) = T.framingNumber (e (.inl i)) from
        dif_pos rfl, show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
      refine T.framingNumber_eq_of_hasPushOffLinking (e (.inl i)) ?_
      have h := (hτ.shrink (δ := fun _ => δ₂) fun _ => hδ₂).hasPushOffLinking i
      rwa [hcurve, show T.framing (e (.inl i)) = Link.tubeVector (L := F.toLink)
        (fun k p => ofSphereThree (τ₁ k (p.1, squeeze δ₂ p.2))) i from funext fun t => by
          show fderiv ℝ (τT (Fin.castAdd n i)) (t, 0) (0, 1) = _
          rw [funext (hl i)]
          rfl]
    · have hne : e (.inl i) ≠ e (.inl i') := fun h => hii (Sum.inl_injective (e.injective h))
      rw [show T.linkingMatrix (e (.inl i)) (e (.inl i')) = T.toLink.linkingNumber hne from
        dif_neg hne, show F.linkingMatrix i i' = F.toLink.linkingNumber hii from dif_neg hii]
      simp only [Link.linkingNumber, hcurve]
  · obtain ⟨x, hx, hxK⟩ := hdK i t
    refine ⟨x, fun hm => ?_, hxK⟩
    obtain ⟨a, s, hs⟩ := mem_iUnion.1 hm
    revert hs
    refine Fin.addCases (fun k hs => ?_) (fun j hs => ?_) a
    · refine hx (mem_iUnion.2 ⟨k, s, ?_⟩)
      rw [← hs]
      show ofSphereThree (τ₁ k (s, 0)) = τT (Fin.castAdd n k) (s, 0)
      rw [hl, squeeze_zero]
    · refine hK i t (mem_iUnion.2 ⟨j, s, ?_⟩)
      rw [← hxK, ← hs]
      show θ j (s, 0) = (D ∘ ψ₀) (toSphereThree (τT (Fin.natAdd F.numComponents j) (s, 0)))
      rw [hr, squeeze_zero]

end SpatialFramedLink

end Canon

end
