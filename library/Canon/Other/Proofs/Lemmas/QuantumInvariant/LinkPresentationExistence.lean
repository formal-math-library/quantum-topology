import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.IsotopicTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationTransport
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# Every banded link in a three-manifold has a diagram

A banded link in a connected closed oriented three-manifold comes from space off a surgery link
of the manifold. The framed link of both is isotopic to one with a diagram and the blackboard
framing, and the isotopy carries the surgery along.

## Main results

* `Canon.Link.IsSurgeryGluing.pulled`
* `Canon.SpatialFramedLink.exists_diagram_isotopy`
* `Canon.Link.IsSurgeryGluing.exists_isLinkPresentedBy`
* `Canon.ClosedOrientedManifold.exists_isLinkPresentedBy`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A surgery gluing is carried back along an isotopy of the links. -/
theorem Link.IsSurgeryGluing.pulled {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {L L' : Link}
    {τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L'.numComponents → ℝ × ℂ → M} (g : L'.IsSurgeryGluing o τ ψ σ)
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {φ : AmbientIsotopy}
    (H : ∀ i t, φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    {Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hΦ : ∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) :
    L.IsSurgeryGluing o (Link.pulledTube e φ (fun _ => CircleReparam.id) τ) (ψ ∘ Φ)
      fun i => σ (e i) := by
  have hpq : ∀ q, Φ q ∈ L'.sphereImage ↔ q ∈ L.sphereImage := by
    refine fun q => ⟨fun ⟨y, hy, hyq⟩ => ?_, fun ⟨x, hx, hxq⟩ => ?_⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [← H, ← hΦ] at hyq
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, Φ.injective hyq⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, mem_iUnion.2 ⟨e i, t, rfl⟩, by rw [← hxq, hΦ, H]⟩
  have hout : ∀ q ∉ L.sphereImage, Φ q ∉ L'.sphereImage := fun q => mt (hpq q).1
  have himg : (ψ ∘ Φ) '' L.sphereImageᶜ = ψ '' L'.sphereImageᶜ := by
    rw [image_comp]
    congr 1
    ext q
    refine ⟨?_, fun hq => ⟨Φ.symm q, fun hm => hq ?_, Φ.apply_symm_apply q⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact hout p hp
    · simpa using (hpq _).2 hm
  refine
    { tubes := g.tubes.pulledTube H
      exterior_localDiffeomorph := fun q hq =>
        (Φ.isLocalDiffeomorph q).comp _ _ (g.exterior_localDiffeomorph _ (hout q hq))
      exterior_injective := g.exterior_injective.comp Φ.injective.injOn fun q hq => hout q hq
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun i => g.solid_localDiffeomorph (e i)
      solid_periodic := fun i => g.solid_periodic (e i)
      gluing := fun i t u r hr => ?_
      core_eq_imp := fun i j s t h =>
        ⟨e.injective (g.core_eq_imp _ _ s t h).1, (g.core_eq_imp _ _ s t h).2⟩
      core_notMem := fun i t => himg ▸ g.core_notMem (e i) t
      cover := fun x => ?_ }
  · have hq : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, hyx⟩ =>
      hx (toSphereThree_injective hyx ▸ hy)
    have hx' : φ.toFun 1 x ∉ L'.image := fun hm => hout _ hq ⟨_, hm, (hΦ x).symm⟩
    have hq' : toSphereThree (φ.toFun 1 x) ∉ L'.sphereImage := fun ⟨y, hy, hyx⟩ =>
      hx' (toSphereThree_injective hyx ▸ hy)
    have he : (ψ ∘ Φ) ∘ toSphereThree = (ψ ∘ toSphereThree) ∘ φ.toFun 1 :=
      funext fun y => congrArg ψ (hΦ y)
    refine isPositiveFrame_differential_single (f := (ψ ∘ Φ) ∘ toSphereThree) ?_
    rw [he]
    exact PreservesOrientationAt.comp (g := ψ ∘ toSphereThree) (f := φ.toFun 1)
      (g.preservesOrientationAt hx') (φ.preservesOrientationAt_toFun 1 x)
      (((g.exterior_localDiffeomorph _ hq').mdifferentiableAt (by simp)).comp _
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)))
      (((φ.smooth_at 1).contMDiff x).mdifferentiableAt (by simp))
  · rw [g.gluing (e i) t u r hr]
    simp only [comp_apply, Link.pulledTube, hΦ, φ.right_inv]
    rfl
  · rw [himg]
    refine (g.cover x).imp_right fun ⟨j, t, ht⟩ => ⟨e.symm j, t, ?_⟩
    rw [e.apply_symm_apply, ht]

/-- Homotopic framings give isotopic images under a smooth injective immersion of an open set
containing the curves. -/
theorem FramedLink.exists_isIsotopic_of_framings {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {f : EuclideanSpace ℝ (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) (hinj : InjOn f U)
    (himm : ∀ x ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) {K : Link}
    (L : FramedLink (𝓡 3) M) {ι : Fin L.numComponents → Fin K.numComponents} (hι : Injective ι)
    (hKU : ∀ j t, K.curve (ι j) t ∈ U)
    {v w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hvw : ∀ j, AreFramingsHomotopic (K.curve (ι j)) (v j) (w j))
    (hL : ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι j) t, v j t⟩) :
    ∃ L' : FramedLink (𝓡 3) M, L.IsIsotopic L' ∧ ∃ u : Fin L'.numComponents ≃ Fin L.numComponents,
      ∀ j t, L'.band j t = tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι (u j)) t, w (u j) t⟩ := by
  choose F hFs hFf hF0 hF1 using hvw
  let G : ℝ → SpatialFramedLink := fun s =>
    { numComponents := L.numComponents
      curve := fun j => K.curve (ι j)
      smooth := fun j => K.smooth _
      periodic := fun j => K.periodic _
      deriv_ne_zero := fun j => K.deriv_ne_zero _
      eq_imp := fun i j a b hab =>
        ⟨hι (K.eq_imp _ _ a b hab).1, (K.eq_imp _ _ a b hab).2⟩
      framing := fun j => F j s
      isFraming := fun j => hFf j s }
  have hb : ∀ s, IsFramedLinkBand fun (j : Fin L.numComponents) t =>
      tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι j) t, F j s t⟩ := fun s =>
    (G s).isFramedLinkBand.mapOn hU hKU hf hinj himm
  refine ⟨⟨_, _, hb 1⟩, .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun j p => tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι j) p.2, F j p.1 p.2⟩, fun j => ?_, hb,
    fun j t => ?_, fun j t => rfl⟩, Equiv.refl _, fun j t => ?_⟩
  · have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
        fun p : ℝ × ℝ => (⟨K.curve (ι j) p.2, F j p.1 p.2⟩ : TangentBundle (𝓡 3) E3) :=
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
        (contMDiff_iff_contDiff.2 (((K.smooth (ι j)).comp contDiff_snd).prodMk (hFs j)) :
          ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3 × E3) ∞ fun p : ℝ × ℝ =>
            (K.curve (ι j) p.2, F j p.1 p.2))
    have hc := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      hU.uniqueMDiffOn).comp_contMDiff hγ fun p => hKU j p.2
    convert hc using 1
    exact funext fun p => (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ (hKU j p.2))
      ((hf.contMDiffAt (hU.mem_nhds (hKU j p.2))).mdifferentiableAt (by simp))).symm
  · show tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι j) t, F j 0 t⟩ = _
    rw [hF0, hL]
  · show tangentMap (𝓡 3) (𝓡 3) f ⟨K.curve (ι j) t, F j 1 t⟩ = _
    rw [hF1]
    rfl

/-- A framed link in space has a generic projection whose blackboard framings an isotopy carries
to framings homotopic to those of the link. -/
theorem SpatialFramedLink.exists_diagram_isotopy (F : SpatialFramedLink) :
    ∃ (D : LinkDiagram) (P : Link) (hP : P.IsGeneric)
      (strand : Fin D.numCrossings × Bool → Fin P.numComponents × ℝ)
      (eD : D.Component ≃ Fin P.numComponents) (e : Fin P.numComponents ≃ Fin F.numComponents)
      (φ : AmbientIsotopy) (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree),
      D.IsProjectionVia P strand ∧ (∀ v, eD (D.componentAt v) = (strand v).1) ∧
      (∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) ∧
      (∀ i t, φ.toFun 1 (P.curve i t) = F.curve (e i) t) ∧
      (∀ i, F.framingNumber (e i) = (P.blackboard hP.immersed).framingNumber i) ∧
      ∀ i, AreFramingsHomotopic (F.curve (e i)) (F.framing (e i)) fun t =>
        fderiv ℝ (φ.toFun 1) (P.curve i t) ((P.blackboard hP.immersed).framing i t) := by
  obtain ⟨D, P, hP, e₀, ψ₀, h, H, hF⟩ := F.exists_representsFramed
  obtain ⟨hPg, strand, hv⟩ := hP
  obtain ⟨eD, heD⟩ := (hv.visits hPg).exists_componentEquiv
  obtain ⟨θ, hθ⟩ := Link.exists_ambientIsotopy_curve_eq e₀ ψ₀ h H
  obtain ⟨φ, hφc, hφ⟩ := θ.exists_compactEnd_eqOn P.isCompact_image
  let e : Fin P.numComponents ≃ Fin F.numComponents := e₀
  have H₀ : ∀ i t, φ.toFun 1 (P.curve i t) = F.curve (e i) t := fun i t =>
    (hφ.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hθ i t)
  obtain ⟨Φ, hΦ, -⟩ := AmbientIsotopy.exists_sphereDiffeomorph hφc
  have hnum : ∀ i, F.framingNumber (e i) = (P.blackboard hPg.immersed).framingNumber i :=
    fun i => SpatialFramedLink.framingNumber_eq_of_isotopy (F := P.blackboard hPg.immersed)
      (G := F) e₀ ψ₀ h H hF i
  let v : Fin F.numComponents → ℝ → E3 := fun j t =>
    fderiv ℝ (φ.toFun 1) (P.curve (e.symm j) t)
      ((P.blackboard hPg.immersed).framing (e.symm j) t)
  have hv' : ∀ j, IsFraming (F.curve j) (v j) := fun j => by
    have hc : (fun t => φ.toFun 1 (P.curve (e.symm j) t)) = F.curve j :=
      funext fun t => (H₀ (e.symm j) t).trans (by rw [e.apply_symm_apply])
    exact hc ▸ ((P.blackboard hPg.immersed).isFraming (e.symm j)).map (φ.smooth_at 1)
      (φ.symm.smooth_at 1) (φ.left_inv 1) (P.smooth _) (P.periodic _)
  have hk : ∀ i, (fun t => fderiv ℝ (φ.toFun 1) (P.curve i t)
      ((P.blackboard hPg.immersed).framing i t)) = v (e i) := fun i => by
    show _ = fun t => _
    rw [e.symm_apply_apply]
  have hG : ∀ i, SpatialFramedLink.framingNumber ⟨F.toLink, v, hv'⟩ (e i) =
      (P.blackboard hPg.immersed).framingNumber i :=
    SpatialFramedLink.framingNumber_eq_of_isotopy (F := P.blackboard hPg.immersed)
      (G := ⟨F.toLink, v, hv'⟩) e φ (fun _ => CircleReparam.id) H₀ fun i => by
        show AreFramingsHomotopic (F.curve (e i)) _ (v (e i))
        exact (hk i).symm ▸ (hv' (e i)).homotopic_refl
  refine ⟨D, P, hPg, strand, eD, e, φ, Φ, hv, heD, hΦ, H₀, hnum, fun i => ?_⟩
  rw [hk i]
  exact SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq F.isFraming hv' (e i)
    ((hnum i).trans (hG i).symm)

/-- A banded link which a surgery gluing brings from some components of a framed link in space,
the others being the surgery link with their framing numbers, has a diagram. -/
theorem Link.IsSurgeryGluing.exists_isLinkPresentedBy {M : ClosedOrientedManifold 3}
    {F : SpatialFramedLink} {C : Finset (Fin F.numComponents)}
    {τ : Fin (F.toLink.sublink C).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → M.carrier}
    {σ : Fin (F.toLink.sublink C).numComponents → ℝ × ℂ → M.carrier}
    (g : (F.toLink.sublink C).IsSurgeryGluing M.orientation τ ψ σ)
    (hτ : (F.toLink.sublink C).HasTubeFramings τ
      fun j => F.framingNumber (C.orderEmbOfFin rfl j))
    (L : FramedLink (𝓡 3) M.carrier)
    (ι : Fin L.numComponents ≃ {i : Fin F.numComponents // i ∉ C})
    (hL : ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      ⟨F.curve (ι j) t, F.framing (ι j) t⟩) :
    ∃ (D : LinkDiagram) (S : Finset D.Component), M.IsLinkPresentedBy L D S := by
  classical
  obtain ⟨D, P, hPg, strand, eD, e, φ, Φ, hv, heD, hΦ, H₀, hnum, hhom⟩ :=
    F.exists_diagram_isotopy
  -- the marked components
  set S : Finset D.Component := Finset.univ.filter fun d => e (eD d) ∈ C
  set C' := S.map eD.toEmbedding
  have hC' : ∀ i, i ∈ C' ↔ e i ∈ C := fun i => by
    simp only [C', S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨d, hd, hdi⟩ => hdi ▸ hd, fun hi => ⟨eD.symm i,
      (show e (eD (eD.symm i)) ∈ C by rwa [eD.apply_symm_apply]), eD.apply_symm_apply i⟩⟩
  let e' : Fin (P.sublink C').numComponents ≃ Fin (F.toLink.sublink C).numComponents :=
    (C'.orderIsoOfFin rfl).toEquiv.trans
      ((e.subtypeEquiv hC').trans (C.orderIsoOfFin rfl).symm.toEquiv)
  have he' : ∀ i, C.orderEmbOfFin rfl (e' i) = e (C'.orderEmbOfFin rfl i) := fun i => by
    show ((C.orderIsoOfFin rfl) ((C.orderIsoOfFin rfl).symm _) : Fin F.numComponents) = _
    rw [OrderIso.apply_symm_apply]
    rfl
  have H' : ∀ i t, φ.toFun 1 ((P.sublink C').curve i t) =
      (F.toLink.sublink C).curve (e' i) t := fun i t =>
    (H₀ _ t).trans (congrArg (fun k => F.curve k t) (he' i).symm)
  have hn : (fun j => F.framingNumber (C.orderEmbOfFin rfl j)) ∘ e' =
      fun j => (P.blackboard hPg.immersed).framingNumber (C'.orderEmbOfFin rfl j) :=
    funext fun j => (congrArg F.framingNumber (he' j)).trans (hnum _)
  have hτ' : (P.sublink C').HasTubeFramings
      (Link.pulledTube e' φ (fun _ => CircleReparam.id) τ)
      fun j => (P.blackboard hPg.immersed).framingNumber (C'.orderEmbOfFin rfl j) :=
    hn ▸ hτ.pulledTube (e := e') (ψ := φ) (g := fun _ => CircleReparam.id) H'
  -- the banded link after the isotopy
  have hφs : ContDiff ℝ ∞ (φ.toFun 1) := φ.smooth_at 1
  have hU : IsOpen (F.toLink.sublink C).imageᶜ :=
    (F.toLink.sublink C).isCompact_image.isClosed.isOpen_compl
  have hq : ∀ x ∈ (F.toLink.sublink C).imageᶜ, toSphereThree x ∉ (F.toLink.sublink C).sphereImage :=
    fun x hx ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
  have hl : ∀ x ∈ (F.toLink.sublink C).imageᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
    fun x hx => g.isLocalDiffeomorphAt_exterior hx
  obtain ⟨L', hLL', u, hL'⟩ := L.exists_isIsotopic_of_framings hU
    (fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx y hy hxy => toSphereThree_injective (g.exterior_injective (hq x hx) (hq y hy) hxy))
    (fun x hx => ((hl x hx).mfderivToContinuousLinearEquiv (by simp)).injective)
    (K := F.toLink) (ι := fun j => ι j) (Subtype.val_injective.comp ι.injective)
    (fun j t => Link.notMem_sublink_image (ι j).2 t)
    (w := fun j t => fderiv ℝ (φ.toFun 1) (P.curve (e.symm (ι j)) t)
      ((P.blackboard hPg.immersed).framing (e.symm (ι j)) t))
    (fun j => by simpa only [e.apply_symm_apply] using hhom (e.symm (ι j))) hL
  let ι' : Fin L'.numComponents ≃ {i : D.Component // i ∉ S} :=
    u.trans (ι.trans ((eD.trans e).subtypeEquiv fun d => by simp [S]).symm)
  refine ⟨D, S, P, hPg, strand, eD, hv, heD, _, ψ ∘ Φ, fun i => σ (e' i), hτ',
    g.pulled H' hΦ, L', hLL', ι', fun j t => ?_⟩
  have hι' : eD (ι' j) = e.symm (ι (u j)) := eD.apply_symm_apply _
  have hc : F.curve (ι (u j)) t = φ.toFun 1 (P.curve (eD (ι' j)) t) := by
    rw [hι', H₀, e.apply_symm_apply]
  have hx : φ.toFun 1 (P.curve (eD (ι' j)) t) ∈ (F.toLink.sublink C).imageᶜ := by
    rw [← hc]; exact Link.notMem_sublink_image (ι (u j)).2 t
  have hcomp : (ψ ∘ Φ) ∘ toSphereThree = (ψ ∘ toSphereThree) ∘ φ.toFun 1 :=
    funext fun y => congrArg ψ (hΦ y)
  rw [hL' j t, hcomp, tangentMap_comp_at _
    ((hl _ hx).mdifferentiableAt (by simp)) ((hφs.contMDiff _).mdifferentiableAt (by simp))]
  refine congrArg _ ?_
  simp only [tangentMap, mfderiv_eq_fderiv, hι']
  refine Bundle.TotalSpace.ext ?_ ?_
  · exact (hc.trans (by rw [hι']))
  · rfl

namespace ClosedOrientedManifold

open Skein.WritheForm in
/-- Every banded link in a connected closed oriented three-manifold has a diagram. -/
theorem exists_isLinkPresentedBy (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (L : FramedLink (𝓡 3) M.carrier) :
    ∃ (D : LinkDiagram) (S : Finset D.Component), M.IsLinkPresentedBy L D S := by
  classical
  obtain ⟨N, hN, hMN⟩ := exists_isSurgeryEquivalent_orientedSphereThree M
  obtain ⟨φ, hφ⟩ := hMN.exists_diffeomorph
  have hφi : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
    (bijective_differential (φ.isLocalDiffeomorph x) (by simp)).injective
  set L₁ := L.map φ.contMDiff φ.injective hφi with hL₁
  obtain ⟨K, T, ψ, σ, g, hcov⟩ := hN.exists_isSurgeryGluing_avoiding
    (c := fun j t => (L₁.band j t).proj) L₁.isFramedLinkBand.contMDiff_proj
  set f := ψ ∘ toSphereThree with hfdef
  have hU : IsOpen K.imageᶜ := K.isCompact_image.isClosed.isOpen_compl
  have hq : ∀ x ∈ K.imageᶜ, toSphereThree x ∉ K.sphereImage :=
    fun x hx ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
  have hl : ∀ x ∈ K.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x :=
    fun x hx => g.isLocalDiffeomorphAt_exterior hx
  have hinj : InjOn f K.imageᶜ := fun x hx y hy hxy =>
    toSphereThree_injective (g.exterior_injective (hq x hx) (hq y hy) hxy)
  have hinv : ∀ x ∈ K.imageᶜ, map f (𝓝 x) = 𝓝 (f x) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn f K.imageᶜ) (f x) := fun x hx =>
    map_nhds_and_contMDiffAt_invFunOn hU
      (fun y hy => (hl y hy).contMDiffAt.contMDiffWithinAt) hinj hx
      ((hl x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hV : IsOpen (f '' K.imageᶜ) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hxy⟩ =>
    hxy ▸ (hinv x hx).1 ▸ image_mem_map (hU.mem_nhds hx)
  have hid : ∀ y ∈ f '' K.imageᶜ, invFunOn f K.imageᶜ y ∈ K.imageᶜ ∧
      f (invFunOn f K.imageᶜ y) = y := fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hinvs : ∀ y ∈ f '' K.imageᶜ,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn f K.imageᶜ) y := fun y hy =>
    (hid y hy).2 ▸ (hinv _ (hid y hy).1).2
  have hcomp : ∀ v : TangentBundle (𝓡 3) N.carrier, v.proj ∈ f '' K.imageᶜ →
      tangentMap (𝓡 3) (𝓡 3) f (tangentMap (𝓡 3) (𝓡 3) (invFunOn f K.imageᶜ) v) = v := by
    intro v hv
    rw [← tangentMap_comp_at v ((hl _ (hid _ hv).1).mdifferentiableAt (by simp))
      ((hinvs _ hv).mdifferentiableAt (by simp))]
    have he : f ∘ invFunOn f K.imageᶜ =ᶠ[𝓝 v.proj] id :=
      eventually_of_mem (hV.mem_nhds hv) fun y hy => (hid y hy).2
    simp only [tangentMap, he.mfderiv_eq, mfderiv_id]
    exact Bundle.TotalSpace.ext (hid _ hv).2 HEq.rfl
  have himm : ∀ y ∈ f '' K.imageᶜ,
      Injective (mfderiv (𝓡 3) (𝓡 3) (invFunOn f K.imageᶜ) y) := fun y hy a b hab => by
    have ha := hcomp ⟨y, a⟩ hy
    have hb := hcomp ⟨y, b⟩ hy
    simp only [tangentMap, hab] at ha hb
    exact Bundle.TotalSpace.mk_injective y (ha.symm.trans hb)
  have hproj : ∀ j t, (L₁.band j t).proj ∈ f '' K.imageᶜ := hcov
  have hb := L₁.isFramedLinkBand.mapOn hV hproj
    (fun y hy => (hinvs y hy).contMDiffWithinAt)
    (fun a ha b hb hab => by rw [← (hid a ha).2, hab, (hid b hb).2]) himm
  let G : SpatialFramedLink := ⟨K, Link.tubeVector T, g.tubes.isFraming_tubeVector⟩
  have hK := G.isFramedLinkBand
  have hKb : ∀ i j s t, K.curve i s ≠ invFunOn f K.imageᶜ (L₁.band j t).proj :=
    fun i j s t h => (hid _ (hproj j t)).1 (mem_iUnion.2 ⟨i, s, h⟩)
  let b₁ : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) E3 := fun i t =>
    ⟨K.curve i t, Link.tubeVector T i t⟩
  let b₂ : Fin L₁.numComponents → ℝ → TangentBundle (𝓡 3) E3 := fun j t =>
    tangentMap (𝓡 3) (𝓡 3) (invFunOn f K.imageᶜ) (L₁.band j t)
  let B : FramedLink (𝓡 3) E3 :=
    ⟨K.numComponents + L₁.numComponents, Fin.append b₁ b₂, hK.append hb hKb⟩
  let F : SpatialFramedLink := toSpatial B
  let C : Finset (Fin F.numComponents) :=
    Finset.univ.map (Fin.castAddEmb L₁.numComponents)
  have hC : C.card = K.numComponents := (Finset.card_map _).trans (Finset.card_fin _)
  have horder : ∀ k, C.orderEmbOfFin rfl k =
      (finCongr hC k).castAdd L₁.numComponents := fun k =>
    (congrFun (Finset.orderEmbOfFin_unique rfl
      (f := fun k => (finCongr hC k).castAdd L₁.numComponents)
      (fun k => Finset.mem_map_of_mem _ (Finset.mem_univ _))
      fun a b hab => hab) k).symm
  have hBl : ∀ i : Fin K.numComponents, B.band (i.castAdd L₁.numComponents) = b₁ i :=
    fun i => Fin.append_left b₁ b₂ i
  have hcurve : ∀ k t, (F.toLink.sublink C).curve k t = K.curve (finCongr hC k) t := fun k t =>
    (congrArg (fun i => F.curve i t) (horder k)).trans
      (congrArg (fun b => (b t).proj) (hBl _))
  have g' : (F.toLink.sublink C).IsSurgeryGluing N.orientation
      (Link.pulledTube (finCongr hC) .refl (fun _ => CircleReparam.id) T)
      (ψ ∘ Diffeomorph.refl (𝓡 3) SphereThree ∞) fun k => σ (finCongr hC k) :=
    g.pulled hcurve fun _ => rfl
  have hτ : (F.toLink.sublink C).HasTubeFramings
      (Link.pulledTube (finCongr hC) .refl (fun _ => CircleReparam.id) T)
      fun k => F.framingNumber (C.orderEmbOfFin rfl k) := by
    refine Link.hasTubeFramings_of_hasPushOffLinking g'.tubes fun k => ?_
    have e : F.framing (C.orderEmbOfFin rfl k) =
        Link.tubeVector (Link.pulledTube (finCongr hC) .refl (fun _ => CircleReparam.id) T) k :=
      (congrArg F.framing (horder k)).trans
        (funext fun t => congrArg (fun b => (b t).2) (hBl _))
    exact e ▸ F.hasPushOffLinking_framingNumber (C.orderEmbOfFin rfl k)
  let ι : Fin L₁.numComponents ≃ {i : Fin F.numComponents // i ∉ C} := Equiv.ofBijective
    (fun j => ⟨j.natAdd K.numComponents, fun hm => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
      have h1 : (i : ℕ) = K.numComponents + j := congrArg Fin.val hi
      have h2 : (i : ℕ) < K.numComponents := i.isLt
      omega⟩)
    ⟨fun a b hab => Fin.natAdd_injective _ _ (congrArg Subtype.val hab), fun ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i => exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ i)) hi
      | right i => exact ⟨i, rfl⟩⟩
  obtain ⟨D, S, hD⟩ := g'.exists_isLinkPresentedBy hτ L₁ ι fun j t => by
    refine (hcomp _ (hproj j t)).symm.trans ?_
    show _ = tangentMap (𝓡 3) (𝓡 3) f (B.band (j.natAdd K.numComponents) t)
    rw [show B.band (j.natAdd K.numComponents) = b₂ j from Fin.append_right b₁ b₂ j]
  refine ⟨D, S, hD.of_diffeomorph hφ.symm_diffeomorph ?_⟩
  rw [hL₁, FramedLink.support_map, image_image]
  refine (image_congr fun v _ => ?_).trans (image_id _)
  rw [← tangentMap_comp_at v (φ.symm.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _), show φ.symm ∘ φ = id from funext φ.symm_apply_apply,
    tangentMap_id]

end ClosedOrientedManifold

end Canon

end
