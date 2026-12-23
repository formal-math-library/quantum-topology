import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralSupport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming
import Canon.Other.Proofs.Lemmas.Skein.Slide.ProjectionBridge

/-!
# The functional of a surgery presentation

A surgery gluing of a three-manifold on a framed link in space gives a linear functional on the
skein module of the manifold. On a skein carried by the gluing from the complement of the link it
is the normalised bracket of that skein beside the link coloured by the Kirby colour of level `p`.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_presentationFunctional`
* `Canon.SpatialFramedLink.IsPresentationFunctional.apply_threadEach_of_band_eq`
* `Canon.SpatialFramedLink.IsPresentationFunctional.apply_threadEach_eq_threadValue`
* `Canon.SpatialFramedLink.IsPresentationFunctional.apply_eq_pairValue`: its value on a link is
  the pair value of a diagram that presents the link through the gluing.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

/-- A functional on the skeins of a manifold takes on a skein carried by `ψ` from the complement
of a framed link in space the normalised bracket of that skein beside the link coloured by the
Kirby colour of level `p`. -/
def IsPresentationFunctional {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {a : ℂˣ} (G : SpatialFramedLink) (ψ : SphereThree → M)
    (p : ℕ) (Φ : SkeinModule o ℂ a →ₗ[ℂ] ℂ) : Prop :=
  ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (hU : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) G.toFramedLink.image) (e : U → M)
    (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving ((standardOrientation 3).restrict U) o e),
    (∀ x, e x = ψ (toSphereThree x)) → ∀ x, Φ (SkeinModule.map ℂ a he hei heo x) =
      (LinkDiagram.so3Eta p a ^ (1 + G.numComponents) *
        LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature G.linkingMatrix))) *
      Skein.SpaceBracket.spaceBracket a (Skein.spectatorMap (standardOrientation 3) a hU
        (fun _ => Skein.levelKirbyColour a p) x)

end SpatialFramedLink

namespace Link.IsSurgeryGluing

open Skein Skein.SpaceBracket Skein.WritheForm
open SkeinModule (map map_map_apply bijective_map_of_surjective)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

section

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Run backwards where the tubes were reflected, the framed cores of a gluing are the link with
the first fields of the tubes. -/
lemma exists_coresFrame_band_eq [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ r : Fin L.numComponents → Bool, ∀ (i : Fin L.numComponents) (t : ℝ),
      g.cores.coresFrame.band i (if r i then -t else t) =
        (⟨L.curve i t, normalField τ 1 i t⟩ :
          TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  classical
  refine ⟨fun i => decide (positiveReflection (τ i) = coreReflection), fun i t => ?_⟩
  set u := if decide (positiveReflection (τ i) = coreReflection) then -t else t with hu
  let f : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := ((positiveReflection (τ i) : ℝ × ℂ →L[ℝ] ℝ × ℂ)).comp
    (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hf : ∀ w, g.cores.T i (SolidTorus.cover w) = τ i (f w) := fun w => by
    rw [show SolidTorus.cover w = tubeCover (w.1 / (2 * Real.pi), w.2) from
      Prod.ext (congrArg Circle.exp (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm) rfl]
    refine (onSolidTorus_tubeCover
      (fun s z => (isTubeSystem_positive g.tubes).periodic i s z) _).trans ?_
    simp [f, div_eq_inv_mul]
  have h1 : f (SolidTorus.windingCurve 1 0 0 u) = (t, 0) ∧
      f (SolidTorus.windingFraming 0 0 1 u) = (0, 1) := by
    have hne : ContinuousLinearEquiv.refl ℝ (ℝ × ℂ) ≠ coreReflection := fun h => by
      have := congrArg Prod.fst (DFunLike.congr_fun h ((1 : ℝ), (0 : ℂ)))
      norm_num at this
    rcases positiveReflection_eq (τ i) with e | e <;>
      simp [f, hu, e, hne, SolidTorus.windingCurve, SolidTorus.windingFraming,
        SolidTorus.turn] <;> field_simp
  show tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g.cores.T i)
    (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
      ⟨SolidTorus.windingCurve 1 0 0 u, SolidTorus.windingFraming 0 0 1 u⟩) = _
  rw [← tangentMap_comp_at _ ((g.cores.isLocalDiffeomorph_T i).contMDiff.mdifferentiableAt
      (by simp)) (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)),
    show g.cores.T i ∘ SolidTorus.cover = τ i ∘ f from funext hf]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show τ i (f (SolidTorus.windingCurve 1 0 0 u)) = _
    rw [h1.1, g.tubes.core]
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i ∘ f) _ _ = _
    rw [mfderiv_eq_fderiv, fderiv_comp _ ((g.tubes.smooth i).differentiable (by simp) _)
      f.differentiableAt, f.fderiv]
    show fderiv ℝ (τ i) (f _) (f _) = _
    rw [h1.1, h1.2]
    rfl

end

variable {G : SpatialFramedLink} {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin G.numComponents → ℝ × ℂ → M} {p : ℕ} {a : ℂˣ}

/-- A surgery gluing on a framed link gives a functional on the skeins of the manifold whose
values on skeins of the complement are their normalised brackets beside the link with the Kirby
colour of level `p`. -/
theorem exists_presentationFunctional [T2Space M] (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing o τ ψ σ) :
    ∃ Φ : SkeinModule o ℂ a →ₗ[ℂ] ℂ, G.IsPresentationFunctional ψ p Φ := by
  classical
  let S := g.cores
  let Ω := levelKirbyColour a p
  let G₀ := spaceBracket a ∘ₗ spectatorMap (standardOrientation 3) a
    S.disjoint_spaceOpens_coresFrame fun _ => Ω
  let ι := LinearEquiv.ofBijective _ (bijective_map_of_surjective (R := ℂ) (A := a)
    S.contMDiff_spaceDiffeo S.injective_spaceDiffeo S.isOrientationPreserving_spaceDiffeo
    S.surjective_spaceDiffeo)
  let φ := G₀ ∘ₗ ι.symm.toLinearMap
  have hφ : ∀ v, φ (map ℂ a S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
      S.isOrientationPreserving_spaceDiffeo v) = G₀ v := fun v =>
    congrArg G₀ (ι.symm_apply_apply v)
  obtain ⟨Φ, hΦ⟩ := exists_filledFunctional finrank_euclideanSpace_fin
    (sub_ne_zero.2 (ha.pow_ne_one_of_pos_of_lt (by norm_num) (by omega))).isUnit
    (fun i => (S.isLocalDiffeomorph_τ i).contMDiff) S.injective_τ S.isOrientationPreserving_τ
    S.disjoint_τ S.notMem_P (W := S.manifoldOpens) rfl (φ := φ) (V := S.manifoldTubeOpens)
    (fun i => rfl) S.contMDiff_manifoldTube S.injective_manifoldTube
    S.isOrientationPreserving_manifoldTube (fun _ _ => rfl) (j := S.manifoldIncl)
    (fun _ _ => rfl) S.contMDiff_manifoldIncl S.injective_manifoldIncl
    S.isOrientationPreserving_manifoldIncl fun i x => S.relations_transfer i G₀ φ hφ
      (fun x => spaceBracket_spectatorMap_levelKirbyColour_relations
        (S.contMDiff_spaceTube i) (S.injective_spaceTube i) (S.isOrientationPreserving_spaceTube i)
        (S.coresFrame_band i) (fun c => S.coresFrame_curve_notMem i c) _ (S.spaceIncl i)
        (fun _ => rfl) (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
        (S.isOrientationPreserving_spaceIncl i) hp ha (fun _ => Ω) rfl x) x
  refine ⟨(LinkDiagram.so3Eta p a ^ (1 + G.numComponents) *
    LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature G.linkingMatrix))) • Φ,
    fun U hU e he hei heo hev x => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  congr 1
  have hUS : U ≤ S.spaceOpens := fun y hy => by
    rw [← SetLike.mem_coe, S.coe_spaceOpens]
    rintro (h | h)
    · rw [show (⋃ i, range fun z : Circle => S.T i (z, 0)) = G.toLink.image from
        cores_image g.tubes] at h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hU hy (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
    · exact Finset.notMem_empty _ h
  let k : U → S.spaceOpens := fun y => ⟨y, hUS y.2⟩
  have hks : ContMDiff (𝓡 3) (𝓡 3) ∞ k :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
  have hki : Injective k := fun y z h => Subtype.ext (congrArg Subtype.val h :)
  have hko : IsOrientationPreserving ((standardOrientation 3).restrict U)
      ((standardOrientation 3).restrict S.spaceOpens) k :=
    IsOrientationPreserving.codRestrict contMDiff_subtype_val
      ((standardOrientation 3).isOrientationPreserving_restrict U) _ _
  have hd := S.contMDiff_spaceDiffeo.comp hks
  have hdo : IsOrientationPreserving _ _ (S.spaceDiffeo ∘ k) := fun y =>
    PreservesOrientationAt.comp (S.isOrientationPreserving_spaceDiffeo (k y)) (hko y)
      (S.contMDiff_spaceDiffeo.mdifferentiableAt (by simp)) (hks.mdifferentiableAt (by simp))
  have h1 : Φ (map ℂ a he hei heo x) = G₀ (map ℂ a hks hki hko x) := by
    rw [← hφ, ← LinearMap.congr_fun hΦ, LinearMap.comp_apply,
      map_map_apply rfl hks hki hko S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
        S.isOrientationPreserving_spaceDiffeo hd (S.injective_spaceDiffeo.comp hki) hdo,
      map_map_apply (show e = Subtype.val ∘ S.spaceDiffeo ∘ k from funext hev) hd
        (S.injective_spaceDiffeo.comp hki) hdo
        contMDiff_subtype_val Subtype.val_injective _ he hei heo]
  have hUC : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) S.coresFrame.image :=
    S.disjoint_spaceOpens_coresFrame.mono_left hUS
  refine h1.trans ((congrArg (spaceBracket a) (spectatorMap_map (k := k) (fun _ => rfl) hks hki hko
    hUC S.disjoint_spaceOpens_coresFrame (fun _ => Ω) x)).trans ?_)
  let H : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    (⟨G.toLink, normalField τ 1, g.tubes.isFraming_normalField⟩ : SpatialFramedLink).toFramedLink
  have hUH : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) H.image :=
    disjoint_right.2 fun y hy hyU => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
      exact disjoint_left.1 hU hyU (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
  obtain ⟨r, hr⟩ := g.exists_coresFrame_band_eq
  refine (congrArg (spaceBracket a) (LinearMap.congr_fun (spectatorMap_eq_of_band_eq
    (o := standardOrientation 3) (A := a) (K := H) (hb := S.coresFrame.isFramedLinkBand) r hr
    hUH hUC fun _ => Ω) x)).trans ?_
  have hΩ : (fun _ : Fin G.numComponents => Ω) = fun _ => ∑ i : Fin ((p - 1) / 2),
      bracketEval a (unknotColourValue (bhmvColour p i)) •
        Chebyshev.S ℂ (bhmvColour p i : ℤ) := funext fun _ =>
    (levelKirbyColour_eq_sum a p).trans (Finset.sum_range _)
  have h2 := LinearMap.congr_fun (spaceBracket_spectatorMap_eq_of_framingNumber (A := a)
    (K := G.toFramedLink) (b := H.band) (hb := H.isFramedLinkBand) (fun _ _ => rfl)
    (fun i => ht.framingNumber_eq i) hU hUH
    (fun (_ : Fin G.numComponents) (i : Fin ((p - 1) / 2)) =>
      bracketEval a (unknotColourValue (bhmvColour p i)))
    fun _ i => (bhmvColour p i : ℤ)) x
  exact (congrArg (fun Q => spaceBracket a (spectatorMap (standardOrientation 3) a hUH Q x))
    hΩ).trans (h2.trans
      (congrArg (fun Q => spaceBracket a (spectatorMap (standardOrientation 3) a hU Q x)) hΩ).symm)

end Link.IsSurgeryGluing

namespace SpatialFramedLink.IsPresentationFunctional

open Skein Skein.SpaceBracket Skein.WritheForm Link.IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : SpatialFramedLink}
  {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin G.numComponents → ℝ × ℂ → M} {p : ℕ} {a : ℂˣ}
  {Φ : SkeinModule o ℂ a →ₗ[ℂ] ℂ}

/-- A threaded link carried by the gluing from a link in space beside the surgery link has the
normalised bracket of the union threaded alike and with the Kirby colour. -/
theorem apply_threadEach_of_band_eq (hΦ : G.IsPresentationFunctional ψ p Φ)
    (g : G.toLink.IsSurgeryGluing o τ ψ σ) (R : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hd : Disjoint R.image G.toFramedLink.image) (L : FramedLink (𝓡 3) M)
    (ι : Fin L.numComponents ≃ Fin R.numComponents)
    (hL : ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.band (ι j) t))
    (P : Fin R.numComponents → ℂ[X]) :
    Φ (SkeinModule.threadEach o a L (P ∘ ι)) =
      (LinkDiagram.so3Eta p a ^ (1 + G.numComponents) *
        LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature G.linkingMatrix))) *
      spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a (R.union G.toFramedLink hd)
        (Fin.append P fun _ => levelKirbyColour a p)) := by
  let S := g.cores
  have hU : Disjoint (S.spaceOpens : Set (EuclideanSpace ℝ (Fin 3))) G.toFramedLink.image := by
    refine disjoint_right.2 fun y hy hyU => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
    rw [S.coe_spaceOpens] at hyU
    exact hyU (.inl ((cores_image g.tubes).symm ▸ mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨L₀, hL₀⟩ := R.exists_map_subtypeVal_eq S.spaceOpens fun y hy => by
    rw [S.coe_spaceOpens]
    rintro (h | h)
    · rw [show (⋃ i, range fun z : Circle => S.T i (z, 0)) = G.toLink.image from
        cores_image g.tubes] at h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hd hy (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
    · exact Finset.notMem_empty _ h
  let e : S.spaceOpens → M := Subtype.val ∘ S.spaceDiffeo
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ e := contMDiff_subtype_val.comp S.contMDiff_spaceDiffeo
  have hei : Injective e := Subtype.val_injective.comp S.injective_spaceDiffeo
  have heo : IsOrientationPreserving ((standardOrientation 3).restrict S.spaceOpens) o e :=
    fun y => PreservesOrientationAt.comp (o.isOrientationPreserving_restrict S.manifoldOpens _)
      (S.isOrientationPreserving_spaceDiffeo y)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (S.contMDiff_spaceDiffeo.mdifferentiableAt (by simp))
  obtain rfl := (hL₀ Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict S.spaceOpens).injective_mfderiv).symm
  have hb : ∀ (j : Fin L.numComponents) t,
      (L₀.map he hei heo.injective_mfderiv).band (ι j) t = L.band j t := fun j t => by
    rw [hL j t]
    have hy := (L₀.band (ι j) t).proj.2
    rw [← SetLike.mem_coe, S.coe_spaceOpens] at hy
    exact tangentMap_comp_at _ ((S.isLocalDiffeomorphAt_e _ hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have h1 : SkeinModule.threadEach o a (L₀.map he hei heo.injective_mfderiv) P =
      SkeinModule.threadEach o a L (P ∘ ι) :=
    (congrArg (SkeinModule.threadEach o a (L₀.map he hei heo.injective_mfderiv))
      (funext fun c => (congrArg P (ι.apply_symm_apply c)).symm)).trans
        (SkeinModule.threadEach_of_band_eq (o := o) (A := a) (K := L)
          (K' := L₀.map he hei heo.injective_mfderiv) ι (fun _ => false) hb (P ∘ ι))
  rw [← h1, SkeinModule.threadEach_map L₀ P he hei heo, hΦ _ hU e he hei heo (fun _ => rfl)]
  exact congrArg (_ * spaceBracket a ·) (spectatorMap_threadEach hU _ L₀ P)

/-- Through a gluing on the surgery components with their blackboard framings the functional
takes on the other components, threaded by one polynomial, the normalised bracket of the diagram
with that polynomial and the Kirby colour. -/
theorem apply_threadEach_eq_threadValue (hΦ : G.IsPresentationFunctional ψ p Φ)
    (g : G.toLink.IsSurgeryGluing o τ ψ σ) {D : LinkDiagram} {S : Finset D.Component} {F : Link}
    (hF : F.IsGeneric) {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (h : D.IsProjectionVia F strand) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1)
    (κ : Fin G.numComponents ≃ {x // x ∈ S})
    (hG : ∀ i, G.toFramedLink.band i =
      (F.blackboard hF.immersed).toFramedLink.band (e (κ i)))
    {L : FramedLink (𝓡 3) M} (ι : Fin L.numComponents ≃ {x : D.Component // x ∉ S})
    (hL : ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      ((F.blackboard hF.immersed).toFramedLink.band (e (ι j)) t))
    (Q : ℂ[X]) [DecidablePred (· ∈ S)] :
    Φ (SkeinModule.threadEach o a L fun _ => Q) =
      (LinkDiagram.so3Eta p a ^ (1 + S.card) * LinkDiagram.bhmvKappa p a ^ (-(D.subSignature S))) *
        threadValue a (F.blackboard hF.immersed).toFramedLink fun i : Fin F.numComponents =>
          if e.symm i ∈ S then levelKirbyColour a p else Q := by
  classical
  set K := (F.blackboard hF.immersed).toFramedLink
  have hsmooth := K.isFramedLinkBand
  let R : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    { numComponents := L.numComponents
      band := fun j => K.band (e (ι j))
      isFramedLinkBand := ⟨fun j => hsmooth.smooth _, fun j => hsmooth.periodic _,
        fun i j s t hst => ⟨ι.injective (Subtype.ext (e.injective
          (hsmooth.injective _ _ s t hst).1)), (hsmooth.injective _ _ s t hst).2⟩,
        fun j => hsmooth.independent _⟩ }
  have hd : Disjoint R.image G.toFramedLink.image := disjoint_left.2 fun y hy hy' => by
    obtain ⟨j, s, hs⟩ := FramedLink.mem_image.1 hy
    obtain ⟨i, t, ht⟩ := FramedLink.mem_image.1 hy'
    have heq : (K.band (e (ι j)) s).proj = (K.band (e (κ i)) t).proj :=
      hs.trans (ht.symm.trans (congrArg Bundle.TotalSpace.proj (congrFun (hG i) t)))
    exact (ι j).2 (e.injective (hsmooth.injective _ _ s t heq).1 ▸ (κ i).2)
  let π : Fin (L.numComponents + G.numComponents) ≃ Fin F.numComponents :=
    (finSumFinEquiv.symm.trans (((Equiv.sumComm _ _).trans (Equiv.sumCongr κ ι)).trans
      (Equiv.sumCompl (· ∈ S)))).trans e
  let P : Fin F.numComponents → ℂ[X] := fun i =>
    if e.symm i ∈ S then levelKirbyColour a p else Q
  have h1 : SkeinModule.threadEach (standardOrientation 3) a (R.union G.toFramedLink hd)
      (Fin.append (fun _ => Q) fun _ => levelKirbyColour a p) =
        SkeinModule.threadEach (standardOrientation 3) a K P := by
    have hP : (Fin.append (fun _ => Q) fun _ => levelKirbyColour a p :
        Fin (L.numComponents + G.numComponents) → ℂ[X]) = P ∘ π := funext fun c => by
      refine Fin.addCases (fun j => ?_) (fun i => ?_) c <;> simp [P, π, (ι _).2, (κ _).2]
    refine (congrArg (SkeinModule.threadEach (standardOrientation 3) a
      (R.union G.toFramedLink hd)) hP).trans ?_
    have key : ∀ c, K.band (π c) = Fin.append R.band G.toFramedLink.band c :=
      Fin.addCases
        (fun j => (congrArg K.band (show π (Fin.castAdd _ j) = e (ι j) by simp [π])).trans
          (Fin.append_left R.band G.toFramedLink.band j).symm)
        (fun i => (congrArg K.band (show π (Fin.natAdd _ i) = e (κ i) by simp [π])).trans
          ((hG i).symm.trans (Fin.append_right R.band G.toFramedLink.band i).symm))
    refine (SkeinModule.threadEach_of_band_eq (K := R.union G.toFramedLink hd) (K' := K) π
      (fun _ => false) (fun c t => ?_) (P ∘ π)).symm.trans ?_
    · exact congrFun (key c) t
    · exact congrArg (SkeinModule.threadEach (standardOrientation 3) a K)
        (funext fun c => congrArg P (π.apply_symm_apply c))
  have hσ : IntegralForm.signature G.linkingMatrix = D.subSignature S := by
    let Gb := F.blackboard hF.immersed
    have hm : ∀ i j, G.linkingMatrix i j = Gb.linkingMatrix (e (κ i)) (e (κ j)) := fun i j => by
      have hc : ∀ i, G.curve i = F.curve (e (κ i)) := fun i =>
        funext fun t => congrArg Bundle.TotalSpace.proj (congrFun (hG i) t)
      rcases eq_or_ne i j with rfl | hij
      · rw [show G.linkingMatrix i i = G.framingNumber i from dif_pos rfl,
          show Gb.linkingMatrix (e (κ i)) (e (κ i)) = Gb.framingNumber (e (κ i)) from dif_pos rfl]
        exact SpatialFramedLink.framingNumber_eq_of_curve_eq (congrFun (hc i)) fun t =>
          congrArg (fun z : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
            (z.2 : EuclideanSpace ℝ (Fin 3))) (congrFun (hG i) t)
      · have hij' : e (κ i) ≠ e (κ j) := fun h =>
          hij (κ.injective (Subtype.ext (e.injective h)))
        rw [show G.linkingMatrix i j = G.toLink.linkingNumber hij from dif_neg hij,
          show Gb.linkingMatrix (e (κ i)) (e (κ j)) = F.linkingNumber hij' from dif_neg hij']
        show round (gaussLinkingIntegral (G.curve i) (G.curve j)) = _
        rw [hc, hc]
        rfl
    obtain ⟨hpos, hneg⟩ := IntegralForm.indices_eq_of_apply_eq two_pos κ.symm 1
      (A := D.doubledLinkingMatrix.submatrix (fun x : S => x.1) fun x => x.1)
      (B := G.linkingMatrix) fun x y => by
        simp [hm, Gb, h.doubledLinkingMatrix_eq hF e he]
    rw [LinkDiagram.subSignature, IntegralForm.signature, IntegralForm.signature]
    simp [hpos, hneg]
  have hn : G.numComponents = S.card := by
    simpa using Fintype.card_congr κ
  refine (hΦ.apply_threadEach_of_band_eq g R hd L (Equiv.refl _) hL fun _ => Q).trans ?_
  rw [h1, hσ, hn]
  exact congrArg (_ * ·) (spaceBracket_threadEach a _ _)

/-- Through a gluing on the surgery components with their blackboard framings the functional
takes the value of the pair read from the diagram on the other components. -/
theorem apply_eq_pairValue (hp : 3 ≤ p) (hΦ : G.IsPresentationFunctional ψ p Φ)
    (g : G.toLink.IsSurgeryGluing o τ ψ σ) {D : LinkDiagram} {S : Finset D.Component} {F : Link}
    (hF : F.IsGeneric) {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (h : D.IsProjectionVia F strand) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1)
    (κ : Fin G.numComponents ≃ {x // x ∈ S})
    (hG : ∀ i, G.toFramedLink.band i =
      (F.blackboard hF.immersed).toFramedLink.band (e (κ i)))
    {L : FramedLink (𝓡 3) M} (ι : Fin L.numComponents ≃ {x : D.Component // x ∉ S})
    (hL : ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      ((F.blackboard hF.immersed).toFramedLink.band (e (ι j)) t)) :
    Φ (SkeinModule.mk o ℂ a L) = D.pairValue p a S := by
  classical
  rw [← SkeinModule.threadEach_X,
    hΦ.apply_threadEach_eq_threadValue g hF h e he κ hG ι hL, LinkDiagram.pairValue]
  congr 1
  set K := (F.blackboard hF.immersed).toFramedLink
  let P : Fin F.numComponents → ℂ[X] := fun i =>
    if e.symm i ∈ S then levelKirbyColour a p else X
  rw [LinkDiagram.pairBracket, map_sum]
  let N := (p - 1) / 2
  have : NeZero N := ⟨by simp only [N]; omega⟩
  let w : Fin F.numComponents → Fin N → ℂ := fun i b =>
    if e.symm i ∈ S then bracketEval a (unknotColourValue (bhmvColour p b))
    else if b = 0 then 1 else 0
  let m : Fin F.numComponents → Fin N → ℤ := fun i b =>
    if e.symm i ∈ S then (bhmvColour p b : ℤ) else 1
  have hP : P = fun i => ∑ b, w i b • Chebyshev.S ℂ (m i b) := funext fun i => by
    simp only [P, w, m]
    split_ifs
    · exact (levelKirbyColour_eq_sum a p).trans (Finset.sum_range _)
    · simp
  refine ((congrArg (threadValue a K) hP).trans
    (threadValue_sum a K w fun i b => Chebyshev.S ℂ (m i b))).trans ?_
  let ext : (S → Fin N) → Fin F.numComponents → Fin N := fun c i =>
    if hx : e.symm i ∈ S then c ⟨_, hx⟩ else 0
  refine (Fintype.sum_of_injective ext (fun c c' hc => funext fun x => ?_) _ _ (fun f hf => ?_)
    fun c => ?_).symm
  · simpa [ext] using congrFun hc (e x)
  · obtain ⟨i, hi, hf0⟩ : ∃ i, e.symm i ∉ S ∧ f i ≠ 0 := by
      by_contra! hcon
      exact hf ⟨fun x => f (e x), funext fun i => by
        by_cases hx : e.symm i ∈ S
        · exact (dif_pos hx).trans (congrArg f (e.apply_symm_apply i))
        · exact (dif_neg hx).trans (hcon i hx).symm⟩
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, hf0])) _
  · rw [map_mul, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Fintype.prod_of_injective (fun x : S => e x)
        (e.injective.comp Subtype.val_injective) _ _ (fun i hi => ?_) fun x => ?_
      · have hx : e.symm i ∉ S := fun hx => hi ⟨⟨_, hx⟩, e.apply_symm_apply i⟩
        simp [w, ext, hx]
      · simp [w, ext]
    · refine Eq.trans ?_ (h.evalAt_coloredBracket_eq a hF e he fun i => m i (ext c i))
      refine congrArg (fun c => bracketEval a (D.coloredBracket c)) (funext fun x => ?_)
      by_cases hx : x ∈ S <;> simp [m, ext, hx, N]

end SpatialFramedLink.IsPresentationFunctional

end Canon

end
