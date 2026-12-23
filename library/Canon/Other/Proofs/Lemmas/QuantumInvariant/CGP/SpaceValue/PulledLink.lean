import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# Framed links pulled back through a surgery of the sphere

A framed link in space that comes from the exterior of a surgery, and avoids what the point at
infinity becomes, is the image of a framed link beside the surgery link, framings included. So the
loops it gives are carried along with the graph.

## Main results

* `Canon.SpaceRibbonGraph.isCarriedBy_withLoops_inSphere`
* `Canon.SphereSurgery.exists_pullback_link`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map that carries a graph and a framed link into the sphere carries the graph with the loops
added, which then do not meet it. -/
theorem SpaceRibbonGraph.isCarriedBy_withLoops_inSphere {f : E3 → SphereThree}
    {G G' : SpaceRibbonGraph r} {L L' : FramedLink (𝓡 3) E3}
    {c : Fin L.numComponents → UnrolledWeightModule r}
    {c' : Fin L'.numComponents → UnrolledWeightModule r}
    (hG : EmbeddedRibbonGraph.IsCarriedBy f G.1 G'.inSphere)
    (hL : EmbeddedRibbonGraph.IsCarriedBy f (L.toRibbonGraph c).1
      (SpaceRibbonGraph.inSphere (L'.toRibbonGraph c')))
    (hd' : Disjoint L'.image G'.1.image) :
    ∃ hd : Disjoint L.image G.1.image,
      EmbeddedRibbonGraph.IsCarriedBy f (G.withLoops L c hd).1
        (G'.withLoops L' c' hd').inSphere := by
  have hS : Disjoint (SpaceRibbonGraph.inSphere (L'.toRibbonGraph c')).image G'.inSphere.image := by
    simp only [SpaceRibbonGraph.inSphere, EmbeddedRibbonGraph.image_map,
      FramedLink.image_toRibbonGraph]
    exact (disjoint_image_iff toSphereThree_injective).2 hd'
  have hd : Disjoint L.image G.1.image := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 hS
      (hL.image_eq ▸ mem_image_of_mem f ((FramedLink.image_toRibbonGraph L c).ge hx))
      (hG.image_eq ▸ mem_image_of_mem f hx')
  refine ⟨hd, cast (congrArg _ ?_) (hL.union hG
    (hd.mono_left (FramedLink.image_toRibbonGraph L c).le) hS)⟩
  exact (EmbeddedRibbonGraph.map_union (L'.toRibbonGraph c').1 G'.1
    (hd'.mono_left (FramedLink.image_toRibbonGraph L' c').le) contMDiff_toSphereThree
    toSphereThree_injective mfderiv_toSphereThree_injective hS).symm

/-- A framed link in space that comes from the exterior of a surgery, and avoids what the point at
infinity becomes, is pulled back, framings included, to a framed link beside the surgery link. -/
theorem SphereSurgery.exists_pullback_link (P : SphereSurgery) (F : SpatialFramedLink)
    (hF : toSphereThree '' F.toLink.image ⊆ P.glue '' P.link.toLink.sphereImageᶜ)
    (hpole : P.glue SphereThree.northPole ∉ toSphereThree '' F.toLink.image) :
    ∃ (F₂ : SpatialFramedLink) (e : Fin F₂.numComponents ≃ Fin F.numComponents),
      Disjoint P.link.toLink.image F₂.toLink.image ∧
      (∀ i t, P.glue (toSphereThree (F₂.curve i t)) = toSphereThree (F.curve (e i) t)) ∧
      ∀ c : Fin F.numComponents → UnrolledWeightModule r,
        EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree)
          (F₂.toFramedLink.toRibbonGraph (c ∘ e)).1
          (SpaceRibbonGraph.inSphere (F.toFramedLink.toRibbonGraph c)) := by
  set U := P.link.toLink.imageᶜ
  set f := P.glue ∘ toSphereThree
  have hU : IsOpen U := by
    refine (isCompact_iUnion fun i => ?_).isClosed.isOpen_compl
    rw [← (P.link.periodic i).image_Icc one_pos 0]
    exact isCompact_Icc.image (P.link.smooth i).continuous
  have hnm : ∀ {x}, x ∈ U → toSphereThree x ∉ P.link.toLink.sphereImage := fun {x} hx =>
    fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
  have hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := SphereThree)
      (P.gluing.exterior_localDiffeomorph _ (hnm hx))
  have hinj : InjOn f U := fun x hx y hy e =>
    toSphereThree_injective (P.gluing.exterior_injective (hnm hx) (hnm hy) e)
  obtain ⟨hVo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hf hinj
  set V := toSphereThree ⁻¹' (f '' U)
  set q := invFunOn f U ∘ toSphereThree
  have hV : IsOpen V := hVo.preimage continuous_toSphereThree
  have hq : ∀ x ∈ V, ContDiffAt ℝ ∞ q x := fun x hx => contMDiffAt_iff_contDiffAt.1
    ((hη _ hx).comp x contMDiff_toSphereThree.contMDiffAt)
  have hfq : ∀ x ∈ V, f (q x) = toSphereThree x ∧ q x ∈ U := fun x hx =>
    ⟨invFunOn_eq hx, invFunOn_mem hx⟩
  have hmem : ∀ i t, F.curve i t ∈ V := fun i t => by
    obtain ⟨z, hz, e⟩ := hF (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    have hzn : z ≠ SphereThree.northPole := fun h =>
      hpole ⟨F.curve i t, mem_iUnion.2 ⟨i, t, rfl⟩, by rw [← e, h]⟩
    refine ⟨ofSphereThree z, fun h => hz ⟨_, h, toSphereThree_ofSphereThree hzn⟩, ?_⟩
    show P.glue (toSphereThree (ofSphereThree z)) = _
    rw [toSphereThree_ofSphereThree hzn, e]
  have hchain : ∀ x ∈ V, ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) f (q x) (fderiv ℝ q x v) : E3) =
      mfderiv (𝓡 3) (𝓡 3) toSphereThree x v := fun x hx v => by
    have he := (show f ∘ q =ᶠ[𝓝 x] toSphereThree from
      eventually_of_mem (hV.mem_nhds hx) fun z hz => (hfq z hz).1).mfderiv_eq
        (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_comp x ((hf _ (hfq x hx).2).mdifferentiableAt (by simp))
      (((hq x hx).contMDiffAt).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at he
    exact DFunLike.congr_fun he v
  have hdinj : ∀ x ∈ V, Injective (fderiv ℝ q x) := fun x hx v w e =>
    mfderiv_toSphereThree_injective x
      ((hchain x hx v).symm.trans ((congrArg _ e).trans (hchain x hx w)))
  have hqc : ∀ i, ContDiff ℝ ∞ fun t => q (F.curve i t) := fun i =>
    contDiff_iff_contDiffAt.2 fun t => (hq _ (hmem i t)).comp t (F.smooth i).contDiffAt
  have hder : ∀ i t, deriv (fun t => q (F.curve i t)) t =
      fderiv ℝ q (F.curve i t) (deriv (F.curve i) t) := fun i t =>
    (((hq _ (hmem i t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((F.smooth i).differentiable (by simp) t).hasDerivAt).deriv
  have hne : ∀ i t, deriv (fun t => q (F.curve i t)) t ≠ 0 := fun i t h => by
    rw [hder, ← map_zero (fderiv ℝ q (F.curve i t))] at h
    exact F.deriv_ne_zero i t (hdinj _ (hmem i t) h)
  let F₂ : SpatialFramedLink :=
    { numComponents := F.numComponents
      curve := fun i t => q (F.curve i t)
      smooth := hqc
      periodic := fun i t => congrArg q (F.periodic i t)
      deriv_ne_zero := hne
      eq_imp := fun i j s t e => F.eq_imp i j s t (toSphereThree_injective (by
        rw [← (hfq _ (hmem i s)).1, ← (hfq _ (hmem j t)).1]
        exact congrArg f e))
      framing := fun i t => fderiv ℝ q (F.curve i t) (F.framing i t)
      isFraming := fun i =>
        { smooth := contDiff_iff_contDiffAt.2 fun t =>
            (((hq _ (hmem i t)).fderiv_right (m := ∞) (by simp)).comp t
              (F.smooth i).contDiffAt).clm_apply (F.isFraming i).smooth.contDiffAt
          periodic := fun t => by
            show fderiv ℝ q (F.curve i (t + 1)) (F.framing i (t + 1)) = _
            rw [F.periodic i t, (F.isFraming i).periodic t]
          ne_smul_deriv := fun t a e => by
            rw [hder, ← map_smul] at e
            exact (F.isFraming i).ne_smul_deriv t a (hdinj _ (hmem i t) e) } }
  refine ⟨F₂, Equiv.refl _, disjoint_left.2 fun x hx hx' => ?_,
    fun i t => (hfq _ (hmem i t)).1, fun c => ?_⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
    exact (hfq _ (hmem i t)).2 hx
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun i => i.elim0,
    fun d => d.elim0, fun d => d.elim0, fun i => ?_, fun i => i.elim0⟩
  refine ⟨CircleReparam.id,
    fun p => tangentMap (𝓡 3) (𝓡 3) toSphereThree (F.toFramedLink.band i p.2),
    ⟨fun t _ => (hfq _ (hmem i t)).1, ?_, fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨?_, rfl⟩,
      fun u _ t ht => ht.elim⟩, fun u t => ?_⟩
  · exact (((contMDiff_toSphereThree.contMDiff_tangentMap (by simp)).comp
      (F.toFramedLink.isFramedLinkBand.smooth i)).comp
        (contMDiff_iff_contDiff.2 contDiff_snd)).contMDiffOn
  · have h := (SpaceRibbonGraph.inSphere
      (F.toFramedLink.toRibbonGraph c)).isFramedLinkBand.independent i t
    show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (𝓡 3) _ univ t (1 : ℝ) : E3), _]
    rw [mfderivWithin_univ]
    exact h
  · exact (hchain _ (hmem i t) (F.framing i t)).symm
  · exact congrArg _ (F.toFramedLink.isFramedLinkBand.periodic i t)

end Canon

end
