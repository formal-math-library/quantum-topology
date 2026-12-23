import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PresentedTubes
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# Presentations with the cores of tubes appended

If the cores of tubes in a presented manifold come from space off the link of the presentation,
then the link, framed along its tubes, and these cores, framed so that the exterior map takes their
framings to the longitudes of the tubes, present the surgery along the tubes.

## Main results

* `Canon.Link.IsOpenTubeFamily.isOrientedTube_sphereTube`
* `Canon.SpatialFramedLink.exists_appendedCores`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree SolidTorus
open Link.IsOpenTubeFamily (sphereTube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A positive tube about a component, read in the sphere, is an oriented tube. -/
theorem Link.IsOpenTubeFamily.isOrientedTube_sphereTube {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (h : L.IsOpenTubeFamily τ) (hT : IsTubeSystem τ)
    {i : Fin L.numComponents}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p) :
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube τ i))
      (sphereTube τ i) := by
  refine .of_preservesOrientationAt (isOpenEmbedding_sphereTube h i)
    (h.isLocalDiffeomorph_sphereTube i) rfl fun v => ?_
  let A : E3 →L[ℝ] ℝ × ℂ := ↑(UnknotTube.splitEquiv : E3 ≃L[ℝ] ℝ × ℂ)
  have hA : PreservesOrientationAt (standardOrientation 3) coverManifoldOrientation A v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) A v = A from A.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact preservesOrientation_splitEquiv
  have hA' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) A v := A.differentiableAt.mdifferentiableAt
  have hS : ∀ x, MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Link.onSolidTorus (τ i)) x :=
    fun x => (hT.isLocalDiffeomorph_onSolidTorus i x).mdifferentiableAt (by simp)
  rw [show sphereTube τ i ∘ solidTorusCoord =
    toSphereThree ∘ (Link.onSolidTorus (τ i) ∘ (cover ∘ A)) from funext fun x =>
      congrArg (sphereTube τ i)
        (Prod.ext (by simp [solidTorusCoord, A, UnknotTube.splitEquiv, cover])
          (by simp [solidTorusCoord, A, UnknotTube.splitEquiv, cover]))]
  have hc : MDifferentiableAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ A) v :=
    (contMDiff_cover.mdifferentiableAt (by simp)).comp v hA'
  refine PreservesOrientationAt.comp (g := toSphereThree)
    (f := Link.onSolidTorus (τ i) ∘ (cover ∘ A)) (preservesOrientationAt_toSphereThree _) ?_
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)) ((hS _).comp v hc)
  refine PreservesOrientationAt.comp (g := Link.onSolidTorus (τ i)) (f := cover ∘ A)
    (hT.isOrientationPreserving_onSolidTorus hp _) ?_ (hS _) hc
  exact PreservesOrientationAt.comp (g := cover) (f := A)
    (show PreservesOrientationAt coverManifoldOrientation orientation cover (A v) from
      preserves_orientation_cover (A v)) hA
    (contMDiff_cover.mdifferentiableAt (by simp)) hA'

/-- The velocity of the squeezed cover across its core. -/
theorem differential_squeeze_cover {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0)
      ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (δ : ℂ)) := by
  rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) =
    fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) (t, 0) from mfderiv_eq_fderiv]
  exact (((contDiff_fst (E := ℝ) (F := ℂ)).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).differentiable (n := ∞)
        (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    |>.unique ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_squeeze_ofReal hδ))

namespace SpatialFramedLink

variable {M N : ClosedOrientedManifold 3} {n : ℕ} {θ : Fin n → Circle × ℂ → M.carrier}
  {ρ : Fin n → Circle × ℂ → N.carrier} {φ : M.carrier → N.carrier}

/-- The link of a presentation, framed along its positive tubes, and the cores of tubes that come
from space off it present the surgery along these tubes. The longitudes of the tubes are the
framings of their cores, circles of their discs are meridians of these in the complement of any
set that they miss, and the linking matrix allows the values on them. -/
theorem exists_appendedCores (hgl : IsFramedSurgeryGluing M.orientation N.orientation θ ρ φ)
    {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → M.carrier} {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hv : ∀ i t, F.framing i t = Link.tubeVector τ i t)
    (hpos : ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hd : ∀ j (t : ℝ), ∃ x ∉ F.toLink.image,
      ψ (toSphereThree x) = θ j (Link.tubeCover (t, 0))) :
    ∃ (T : SpatialFramedLink) (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents)
      (τT : Fin T.numComponents → ℝ × ℂ → E3) (σT : Fin T.numComponents → ℝ × ℂ → N.carrier)
      (δ : ℝ),
      0 < δ ∧ T.toLink.HasTubeFramings τT T.framingNumber ∧
      T.toLink.IsSurgeryGluing N.orientation τT (φ ∘ ψ) σT ∧
      (∀ q ∉ T.toLink.sphereImage,
        q ∉ F.toLink.sphereImage ∧ ψ q ∉ ⋃ j, coreCircle (θ j)) ∧
      (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = F.linkingMatrix i i') ∧
      (∀ i t, T.curve (e (.inl i)) t = F.curve i t ∧ T.framing (e (.inl i)) t = F.framing i t) ∧
      (∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        ⟨T.curve (e (.inr j)) t, T.framing (e (.inr j)) t⟩ =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) ∧
      (∀ j p, ψ (toSphereThree (τT (e (.inr j)) p)) =
        θ j (Link.tubeCover (p.1, squeeze δ p.2))) ∧
      (∀ j (C : Set E3), Disjoint (range (τT (e (.inr j)))) C →
        ∃ γ : C(Circle, ↥(T.toLink.image ∪ C)ᶜ),
          IsMeridianLoop (standardOrientation 3) (T.toLink.image ∪ C) (T.curve (e (.inr j))) univ
              γ ∧
            ∀ w : Circle, (γ w : E3) = τT (e (.inr j)) (0, (w : ℂ))) ∧
      ∀ u, hgl.link.isEmbeddedTubeFamily.values u ∈
        linkingRelation (T.linkingMatrix.submatrix e e) := by
  have H := hgl.isSurgeryExchange
  have hcores : tubeCores (fun j => θ j ∘ Link.tubeCover) = ⋃ j, coreCircle (θ j) :=
    tubeCores_comp_tubeCover θ
  obtain ⟨δ, δ₂, τT, σT, hδ, hδ₂, hT, G, hl, hr, hout, -, hq⟩ := g.exists_combinedGluing H hd
  let c : Fin (F.numComponents + n) → ℝ := Fin.append (fun _ => δ₂⁻¹) fun _ => δ⁻¹
  have hc0 : ∀ a, 0 < c a := Fin.addCases (fun i => by simp [c, hδ₂]) fun j => by simp [c, hδ]
  let T : SpatialFramedLink :=
    ⟨hT.coreLink, fun a t => c a • Link.tubeVector (L := hT.coreLink) τT a t,
      fun a => (hT.isOpenTubeFamily.isFraming_tubeVector a).smul_pos contDiff_const
        (fun _ => rfl) fun _ => hc0 a⟩
  have hτT : T.toLink.HasTubeFramings τT T.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hT.isOpenTubeFamily fun a => by
      simpa [T, smul_smul, (hc0 a).ne'] using
        (T.hasPushOffLinking_framingNumber a).smul_pos (inv_pos.2 (hc0 a))
  have gT := hT.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange G
  have hcT : T.toLink.sphereImage = tubeCores fun a p => toSphereThree (τT a p) :=
    hT.isOpenTubeFamily.tubeCores_toSphereThree.symm
  have hoff : ∀ q ∉ T.toLink.sphereImage,
      q ∉ F.toLink.sphereImage ∧ ψ q ∉ ⋃ j, coreCircle (θ j) := fun q hm =>
    ⟨(hq q (hcT ▸ hm)).1, hcores ▸ (hq q (hcT ▸ hm)).2⟩
  let e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents := finSumFinEquiv
  have hcurve : ∀ i t, T.curve (e (.inl i)) t = F.curve i t := fun i t => by
    show τT (Fin.castAdd n i) (t, 0) = _
    rw [hl, squeeze_zero, hτ.1.core]
  have hfr : ∀ i t, T.framing (e (.inl i)) t = F.framing i t := fun i t => by
    show c (Fin.castAdd n i) • fderiv ℝ (τT (Fin.castAdd n i)) (t, 0) (0, 1) = _
    rw [funext (hl i), hv]
    show c (Fin.castAdd n i) •
      Link.tubeVector (L := F.toLink) (fun k p => τ k (p.1, squeeze δ₂ p.2)) i t = _
    rw [hτ.1.tubeVector_shrink (δ := fun _ => δ₂) (fun _ => hδ₂), smul_smul]
    simp [c, hδ₂.ne']
  -- the tubes about the cores, seen in the manifold
  have hnot : ∀ j (t : ℝ), τT (Fin.natAdd F.numComponents j) (t, 0) ∉ F.toLink.image :=
    fun j t hm => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
      have h2 := (hT.eq_imp (Fin.castAdd n i) (Fin.natAdd F.numComponents j) (s, 0) (t, 0) (by
        rw [hl, squeeze_zero]
        exact (hτ.1.core i s).trans hs)).1
      have hv := congrArg Fin.val h2
      simp at hv
      omega
  have hloc : ∀ j (t : ℝ), MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (τT (Fin.natAdd F.numComponents j) (t, 0)) := fun j t =>
    (g.isLocalDiffeomorphAt_comp_toSphereThree (hnot j t)).mdifferentiableAt (by simp)
  have hsq : ∀ p : ℝ × ℂ, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p := fun p =>
    (isLocalDiffeomorphAt_squeeze hδ p).mdifferentiableAt (by simp)
  have hθd : ∀ j p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover) p := fun j p =>
    (H.source_tubes.isLocalDiffeomorph j p).mdifferentiableAt (by simp)
  have hτd : ∀ a p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τT a) p := fun a p =>
    ((hT.isOpenTubeFamily.smooth a).differentiable (by simp) p).mdifferentiableAt
  have hrf : ∀ j, (ψ ∘ toSphereThree) ∘ τT (Fin.natAdd F.numComponents j) =
      (θ j ∘ Link.tubeCover) ∘ fun q : ℝ × ℂ => (q.1, squeeze δ q.2) := fun j => funext (hr j)
  have hposT : ∀ a p,
      PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τT a) p := by
    intro a
    suffices h0 : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
        (τT a) 0 from
      (hT.positive_or_negative (standardOrientation 3) a).resolve_right fun hn => h0.not_neg (hn 0)
    have hz : ((0 : ℝ × ℂ).1, squeeze δ₂ (0 : ℝ × ℂ).2) = 0 := by simp [squeeze_zero]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · rw [funext (hl i)]
      exact (hz.symm ▸ hpos i 0 : PreservesOrientationAt coverManifoldOrientation
        (standardOrientation 3) (τ i) _).comp (preservesOrientationAt_squeeze_zero hδ₂)
        ((hτ.1.smooth i).differentiable (by simp) _).mdifferentiableAt
        ((isLocalDiffeomorphAt_squeeze hδ₂ 0).mdifferentiableAt (by simp))
    · refine PreservesOrientationAt.of_comp_left (g := ψ ∘ toSphereThree)
        (g.preservesOrientationAt (hnot j 0)) ?_ (hloc j 0) (hτd _ _)
      rw [hrf]
      exact (hgl.link.preservesOrientationAt_tubeCover j _).comp
        (preservesOrientationAt_squeeze_zero hδ) (hθd j _) (hsq 0)
  refine ⟨T, e, τT, σT, δ, hδ, hτT, gT, hoff, fun i i' => ?_, fun i t => ⟨hcurve i t, hfr i t⟩,
    fun j t => ?_, hr,
    fun j C hC => hT.isOpenTubeFamily.exists_isMeridianLoop_union_of_isOrientedTube _
      (hT.isOpenTubeFamily.isOrientedTube_sphereTube hT (hposT _)) hC,
    fun u => hgl.link.isEmbeddedTubeFamily.values_mem_linkingRelation e hδ hδ₂ g hτT
      (fun a => hposT a 0) hl hr (fun i p => hcores ▸ (hout i p).1) hoff u⟩
  · by_cases hii : i = i'
    · subst hii
      rw [show T.linkingMatrix (e (.inl i)) (e (.inl i)) = T.framingNumber (e (.inl i)) from
        dif_pos rfl, show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
      refine T.framingNumber_eq_of_hasPushOffLinking (e (.inl i)) ?_
      rw [funext (hcurve i), funext (hfr i)]
      exact F.hasPushOffLinking_framingNumber i
    · have hne : e (.inl i) ≠ e (.inl i') := fun h => hii (Sum.inl_injective (e.injective h))
      rw [show T.linkingMatrix (e (.inl i)) (e (.inl i')) = T.toLink.linkingNumber hne from
        dif_neg hne, show F.linkingMatrix i i' = F.toLink.linkingNumber hii from dif_neg hii]
      simp only [Link.linkingNumber, funext (hcurve _)]
  · set D := differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (τT (Fin.natAdd F.numComponents j) (t, 0))
    have hp : ψ (toSphereThree (τT (Fin.natAdd F.numComponents j) (t, 0))) =
        θ j (Link.tubeCover (t, 0)) := by
      rw [hr, squeeze_zero]
      rfl
    have h1 := (differential_comp (hloc j t) (hτd _ (t, 0))).symm.trans
      (congrArg (fun f => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (t, 0)) (hrf j))
    refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
    show D (c (Fin.natAdd F.numComponents j) •
        fderiv ℝ (τT (Fin.natAdd F.numComponents j)) (t, 0) ((0 : ℝ), (1 : ℂ))) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover) (t, 0) ((0 : ℝ), (1 : ℂ))
    have h2 := (differential_comp (hθd j _) (hsq (t, 0)))
    have h3 : D (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τT (Fin.natAdd F.numComponents j)) (t, 0)
        ((0 : ℝ), (1 : ℂ))) = δ • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover) (t, 0)
          ((0 : ℝ), (1 : ℂ)) := by
      refine (DFunLike.congr_fun (h1.trans h2) _).trans ?_
      rw [ContinuousLinearMap.comp_apply, differential_squeeze_cover hδ t]
      dsimp only
      rw [squeeze_zero]
      refine (congrArg _ (show ((0 : ℝ), (δ : ℂ)) = δ • ((0 : ℝ), (1 : ℂ)) by
        simp [Complex.real_smul])).trans ?_
      exact map_smul _ δ _
    rw [differential, mfderiv_eq_fderiv] at h3
    rw [map_smul, h3, smul_smul]
    simp [c, hδ.ne']

end SpatialFramedLink

end Canon

end
