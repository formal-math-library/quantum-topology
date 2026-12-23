import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Computable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DualSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.AppendedCores

/-!
# Triples related by surgery on a coloured core

A graph off a tube in a connected manifold, with the core of the tube framed by its longitude and
coloured by the modules of a Kirby colour, and the same graph in the surgery along the tube with a
class of that degree on the circle of the disc: a computable presentation of the former and the
core present the latter, so the values differ by the normalisations of the two links.

## Main results

* `Canon.UnrolledWeightModule.IsKirbyColour.exists_mem_support`
* `Canon.ColouredTriple.exists_values_of_surgeryTrade`
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A Kirby colour has a colour, as its modules differ and their modified dimensions do not
vanish. -/
theorem UnrolledWeightModule.IsKirbyColour.exists_mem_support
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : UnrolledWeightModule r →₀ ℂ}
    (h : IsKirbyColour r g Ω) : ∃ U, U ∈ Ω.support := by
  classical
  obtain ⟨α, hα, -, rfl⟩ := h
  refine ⟨highestWeightModule r (α + r - 1 - 2 * (0 : ℕ)), Finsupp.mem_support_iff.2 ?_⟩
  rw [kirbyColour, Finsupp.finsetSum_apply, Finset.sum_eq_single 0 (fun i _ hi => ?_)
    (fun h0 => absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne r))) h0),
    Finsupp.single_eq_same]
  · refine modifiedDim_ne_zero (.inl fun n hn => hα (n - r + 1) ?_)
    push_cast at hn ⊢
    linear_combination hn
  · refine Finsupp.single_eq_of_ne fun e => hi ?_
    have := eq_of_highestWeightModule_iso (eqToIso e)
    exact_mod_cast (by linear_combination (1 / 2 : ℂ) * this : (i : ℂ) = ((0 : ℕ) : ℂ))

namespace ColouredTriple

variable
  (hreading : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (hread : ∀ (X : ColouredTriple r) (L : SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → E3) (ψ : SphereThree → X.manifold.carrier)
    (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (T : SpaceRibbonGraph r)
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ),
    L.toLink.HasTubeFramings τ L.framingNumber →
    L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ → X.IsReadBy L ψ T g →
    X.IsCompatible → (L.numComponents ≠ 0 ∨ X.HasProjectiveEdge) →
    (∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) → (∀ i, IsKirbyColour r (g i) (Ω i)) →
    X.IsCGPInvariant (L.normalizedValue r (T.valueWithLoops L.toFramedLink Ω)))

include hreading hread in
/-- A connected manifold with a graph off a tube and the core of the tube coloured by the modules
of a Kirby colour, and the surgery along the tube with the graph carried there: the triples have
values from a link and that link joined by the core, which allows the values of classes on the
tube. -/
theorem exists_values_of_surgeryTrade (hr : ¬ 4 ∣ r) {M N : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {θ : Fin 1 → Circle × ℂ → M.carrier}
    {ρ : Fin 1 → Circle × ℂ → N.carrier} {φ : M.carrier → N.carrier}
    (hgl : IsFramedSurgeryGluing M.orientation N.orientation θ ρ φ)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) M.carrier} (hn : G.numEnds = 0) (hG : Disjoint G.image (range (θ 0)))
    {K : FramedLink (𝓡 3) M.carrier} (hK : K.numComponents = 1)
    (hKb : ∀ i t, K.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ 0 ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    {z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : UnrolledWeightModule r →₀ ℂ}
    (hΩ : IsKirbyColour r z Ω)
    {GU : UnrolledWeightModule r → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) M.carrier}
    (hU : ∀ U, (GU U).numEnds = 0)
    (om : ∀ U, singularHomology 1 ↥(GU U).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hGU : ∀ U ∈ Ω.support, ∃ h, EmbeddedRibbonGraph.IsCarriedBy id
      ((K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1.union G h)
      (GU U))
    (hX : ∀ U ∈ Ω.support, (⟨M, GU U, hU U, om U⟩ : ColouredTriple r).IsCompatible)
    {G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) N.carrier} (hn' : G'.numEnds = 0)
    (om' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hGG' : EmbeddedRibbonGraph.IsCarriedBy φ G G')
    (hY : (⟨N, G', hn', om'⟩ : ColouredTriple r).IsCompatible)
    (hom : ∀ U ∈ Ω.support, ∀ (a : C(Circle, ↥(GU U).imageᶜ)) (b : C(Circle, ↥G'.imageᶜ)),
      (∀ w, (b w : N.carrier) = φ (a w)) →
        om U (loopHomologyClass a) = om' (loopHomologyClass b))
    (hz : ∀ b : C(Circle, ↥G'.imageᶜ), (∀ w : Circle, (b w : N.carrier) = φ (θ 0 (1, (w : ℂ)))) →
      om' (loopHomologyClass b) = z) :
    ∃ (F T : SpatialFramedLink) (e : Fin F.numComponents ⊕ Fin 1 ≃ Fin T.numComponents)
      (x : UnrolledWeightModule r → ℂ) (y : ℂ),
      F.toLink.IsIntegralSurgery F.framingNumber M.orientation ∧
      T.toLink.IsIntegralSurgery T.framingNumber N.orientation ∧
      (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = F.linkingMatrix i i') ∧
      (∀ u, hgl.link.isEmbeddedTubeFamily.values u ∈
        linkingRelation (T.linkingMatrix.submatrix e e)) ∧
      (∀ U ∈ Ω.support, (⟨M, GU U, hU U, om U⟩ : ColouredTriple r).IsCGPInvariant (x U)) ∧
      (⟨N, G', hn', om'⟩ : ColouredTriple r).IsCGPInvariant y ∧
      y * (deltaPlus r ^ T.sigmaPos * deltaMinus r ^ T.sigmaNeg) =
        deltaPlus r ^ F.sigmaPos * deltaMinus r ^ F.sigmaNeg *
          ∑ U ∈ Ω.support, Ω U * x U := by
  classical
  obtain ⟨α, hα, hαz, hΩα⟩ := id hΩ
  have hzI : ∀ m : ℤ, z ≠ QuotientAddGroup.mk (m : ℂ) := fun m hm => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (hαz.trans hm))
    rw [zsmul_eq_mul] at hk
    exact hα (m - k * 2) (by push_cast; linear_combination hk)
  obtain ⟨U₀, hU₀⟩ := hΩ.exists_mem_support
  have H := hgl.isSurgeryExchange
  have hcores : tubeCores (fun j => θ j ∘ Link.tubeCover) = ⋃ j, coreCircle (θ j) :=
    tubeCores_comp_tubeCover θ
  have hinj : Injective (θ 0) := (hgl.link.tube 0).isOpenEmbedding.injective
  -- the core
  have hKp : ∀ i t, (K.band i t).proj = θ 0 (Link.tubeCover (t, 0)) := fun i t =>
    congrArg Bundle.TotalSpace.proj (hKb i t)
  have hKc : K.image = ⋃ j, coreCircle (θ j) := Set.ext fun p => by
    rw [FramedLink.mem_image, mem_iUnion]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨0, Circle.exp (2 * π * t), (hKp i t).symm⟩
    · rintro ⟨j, u, rfl⟩
      obtain ⟨⟨t, w⟩, htw⟩ := Link.surjective_tubeCover (u, (0 : ℂ))
      obtain rfl : w = 0 := congrArg Prod.snd htw
      refine ⟨⟨0, by omega⟩, t, ?_⟩
      rw [hKp, htw, Subsingleton.elim j 0]
  have hext : ∀ p ∉ K.image, p ∉ tubeCores fun j => θ j ∘ Link.tubeCover := fun p hp =>
    hcores ▸ hKc ▸ hp
  have hKG : Disjoint K.image G.image := disjoint_left.2 fun p hp hpG => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact disjoint_left.1 hG hpG (hKp i t ▸ mem_range_self _)
  have hGext : ∀ p ∈ G.image, p ∉ tubeCores fun j => θ j ∘ Link.tubeCover := fun p hp =>
    hext p fun hm => disjoint_left.1 hKG hm hp
  let X : UnrolledWeightModule r → ColouredTriple r := fun U => ⟨M, GU U, hU U, om U⟩
  let Y : ColouredTriple r := ⟨N, G', hn', om'⟩
  have himg : ∀ U ∈ Ω.support, (GU U).image = K.image ∪ G.image := fun U hUs => by
    obtain ⟨h, hc⟩ := hGU U hUs
    rw [← hc.image_eq, image_id, EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph]
  -- loops of the common exterior, seen after the surgery
  have hJ : ∀ p ∉ K.image ∪ G.image, φ p ∉ G'.image := fun p hp hm => by
    obtain ⟨q, hq, e⟩ := hGG'.image_eq.symm.subset hm
    exact hp (.inr (H.injOn (hGext q hq) (hext p fun h => hp (.inl h)) e ▸ hq))
  let J : C(↥(K.image ∪ G.image)ᶜ, ↥G'.imageᶜ) :=
    ⟨fun p => ⟨φ p, hJ p p.2⟩, ((continuous_iff_continuousAt
      (f := fun p : ↥(K.image ∪ G.image)ᶜ => φ p.1)).2 fun p =>
      (H.isLocalDiffeomorphAt _ (hext p fun h => p.2 (.inl h))).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt).subtype_mk _⟩
  have homloop : ∀ U ∈ Ω.support, ∀ (a : C(Circle, ↥(GU U).imageᶜ))
      (a' : C(Circle, ↥(K.image ∪ G.image)ᶜ)), (∀ w, (a' w : M.carrier) = a w) →
      om U (loopHomologyClass a) = om' (loopHomologyClass (J.comp a')) := fun U hUs a a' ha =>
    hom U hUs a (J.comp a') fun w => congrArg φ (ha w)
  -- a computable reading of one triple
  have hθw : ∀ (c : ℝ), 0 < c → ∀ w : Circle, θ 0 (1, (c : ℂ) * (w : ℂ)) ∉ K.image ∪ G.image :=
    fun c hc w hm => hm.elim (fun h => by
      obtain ⟨i, t, he⟩ := FramedLink.mem_image.1 h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero w)
        (congrArg Prod.snd (hinj (he.symm.trans (hKp i t)))))
      fun h => disjoint_left.1 hG h (mem_range_self _)
  have hθc : Continuous (θ 0) := (hgl.link.tube 0).isOpenEmbedding.continuous
  let μ : C(Circle, ↥(GU U₀).imageᶜ) :=
    ⟨fun w => ⟨θ 0 (1, ((1 : ℝ) : ℂ) * (w : ℂ)),
      fun hm => hθw 1 one_pos w (himg U₀ hU₀ ▸ hm)⟩, by fun_prop⟩
  have hμ : om U₀ (loopHomologyClass μ) = z := by
    rw [homloop U₀ hU₀ μ ⟨fun w => ⟨μ w, fun hm => (μ w).2 ((himg U₀ hU₀).symm.subset hm)⟩,
      by fun_prop⟩ fun w => rfl]
    exact hz _ fun w => by simp [J, μ]
  obtain ⟨L₀, τ₀, ψ, σ₀, G₀, g, hτ₀, hg₀, hR₀, hgI⟩ :
      ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
        (ψ : SphereThree → M.carrier) (σ : Fin L.numComponents → ℝ × ℂ → M.carrier)
        (G₀ : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.orientation τ ψ σ ∧ (X U₀).IsReadBy L ψ G₀ g ∧
        ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ) := by
    obtain ⟨L, τ, ψ, σ, G₁, g₁, hτ, hg, hR⟩ := hreading (X U₀) ‹_› (hX U₀ hU₀)
    rcases hR.exists_isReadBy_computable hg hτ (hX U₀ hU₀) ⟨μ, fun m => hμ.symm ▸ hzI m⟩ with
      ⟨-, h0⟩ | ⟨L', τ', ψ', σ', G₂, g₂, -, hτ', hg', hR', hI'⟩
    · exact ⟨L, τ, ψ, σ, G₁, g₁, hτ, hg, hR, fun i => (Fin.cast h0 i).elim0⟩
    · exact ⟨L', τ', ψ', σ', G₂, g₂, hτ', hg', hR', hI'⟩
  obtain ⟨τ, σ, hτ₁, hg, hl₁⟩ := hg₀.exists_oriented hτ₀
  let F : SpatialFramedLink :=
    ⟨L₀.toLink, Link.tubeVector τ, hτ₁.1.isFraming_tubeVector⟩
  have hτ : F.toLink.HasTubeFramings τ F.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hτ₁.1 fun i => F.hasPushOffLinking_framingNumber i
  have hpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τ i) p := fun i p =>
    PreservesOrientationAt.of_comp_left (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _)
      ((hl₁.preservesOrientationAt_tubeCover i p).congr (Filter.Eventually.of_forall fun q =>
        congrArg toSphereThree (Link.onSolidTorus_tubeCover (hτ₁.1.periodic i) q).symm))
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((hτ₁.1.smooth i).differentiable (by simp) _).mdifferentiableAt
  have hImg₀ : ψ ∘ toSphereThree '' G₀.1.image = K.image ∪ G.image :=
    hR₀.carried.image_eq.trans (himg U₀ hU₀)
  obtain ⟨T, e, τT, σT, δ, hδ, hτT, hgT, -, hblock, hTF, hTK, hTθ, hmer, hvals⟩ :=
    SpatialFramedLink.exists_appendedCores hgl (F := F) hτ (fun _ _ => rfl) hpos hg fun j t => by
      obtain ⟨p, hp, hpe⟩ := hImg₀.superset (Or.inl ((hKc.symm.subset
        (mem_iUnion.2 ⟨j, _, rfl⟩)) : θ j (Link.tubeCover (t, 0)) ∈ K.image))
      exact ⟨p, disjoint_right.1 hR₀.disjoint hp, hpe⟩
  -- the graph and the core in space
  obtain ⟨hpole, hcore⟩ := hR₀.notMem_graph hg
  obtain ⟨R, hdR, hcR⟩ : ∃ R : SpaceRibbonGraph r, Disjoint F.toLink.image R.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) R.1 G := hg.exists_isCarriedBy G hn
    (fun i t hm => hcore i t ((himg U₀ hU₀).superset (.inr hm)))
    (fun hm => hpole ((himg U₀ hU₀).superset (.inr hm)))
  let b := T.toFramedLink.band (e (.inr 0))
  have hb := T.toFramedLink.isFramedLinkBand
  let K₁ : FramedLink (𝓡 3) E3 :=
    ⟨1, fun _ => b, fun _ => hb.smooth _, fun _ => hb.periodic _,
      fun i j s t h => ⟨Subsingleton.elim i j, (hb.injective _ _ s t h).2⟩,
      fun _ => hb.independent _⟩
  have hK₁ : ∀ i t, ψ (toSphereThree (K₁.band i t).proj) ∈ K.image := fun i t => by
    have h := congrArg Bundle.TotalSpace.proj (hTK 0 t)
    rw [show ψ (toSphereThree (K₁.band i t).proj) = θ 0 (Link.tubeCover (t, 0)) from h]
    exact hKc.symm.subset (mem_iUnion.2 ⟨0, _, rfl⟩)
  have hdK₁ : Disjoint K₁.image R.1.image := disjoint_left.2 fun p hp hpR => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact disjoint_left.1 hKG (hK₁ i t) (hcR.image_eq.subset ⟨_, hpR, rfl⟩)
  have hK₁F : ∀ i t, (K₁.band i t).proj ∈ F.toLink.imageᶜ := fun i t hm => by
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
    exact absurd (e.injective (T.eq_imp _ _ s t ((hTF k s).1.trans hs)).1) Sum.inl_ne_inr
  let S : Set E3 := K₁.image ∪ R.1.image
  have hdS : Disjoint F.toLink.image S := disjoint_left.2 fun p hp hm => hm.elim (fun hm => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hm
    exact hK₁F i t hp) (disjoint_left.1 hdR hp)
  have hdiff : ∀ p ∈ S, MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) p := fun p hp =>
    (hg.isLocalDiffeomorphAt_comp_toSphereThree
      (disjoint_right.1 hdS hp)).mdifferentiableAt (by simp)
  let W : UnrolledWeightModule r → SpaceRibbonGraph r := fun U =>
    R.withLoops K₁ (fun _ => U) hdK₁
  have hW : ∀ U, (W U).1.image = S := fun U => SpaceRibbonGraph.image_withLoops _ _
  have hcW : ∀ U ∈ Ω.support,
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) (W U).1 (GU U) := fun U hUs => by
    obtain ⟨h, hc⟩ := hGU U hUs
    have hk : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree)
        (K₁.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1
        (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1 :=
      .of_tangentMap_eq (finCongr hK.symm) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun i t => (hTK 0 t).trans (hKb _ t).symm)
        (fun i => i.elim0) fun c => c.elim0
    refine EmbeddedRibbonGraph.IsCarriedBy.trans_of_contMDiffOn (g := id)
      (fun p hp => hdiff p (hW U ▸ hp)) isOpen_univ (subset_univ _) contMDiffOn_id
      (fun y _ => ?_) (hk.union hcR (by rwa [FramedLink.image_toRibbonGraph]) h) hc
    rw [show differential (𝓡 3) (𝓡 3) id y = _ from mfderiv_id]
    exact injective_id
  have hS : G₀.1.image = S := (hW U₀ ▸
    ((hg.isCarriedBy_id hR₀.disjoint (hW U₀ ▸ hdS) hR₀.carried (hcW U₀ hU₀)).image_eq.symm.trans
      (image_id _)).symm)
  -- the exterior of the link, the core and the graph
  have hE : ∀ p ∉ F.toLink.image ∪ S, ψ (toSphereThree p) ∉ K.image ∪ G.image := fun p hp hm => by
    obtain ⟨q, hq, e'⟩ :=
      (congrArg (ψ ∘ toSphereThree '' ·) hS).subset (hImg₀.superset hm)
    exact hp (.inr (hg.injOn_comp_toSphereThree (disjoint_right.1 hdS hq)
      (fun h => hp (.inl h)) e' ▸ hq))
  let j : C(↥(F.toLink.image ∪ S)ᶜ, ↥(K.image ∪ G.image)ᶜ) :=
    ⟨fun p => ⟨ψ (toSphereThree p), hE p p.2⟩, ((continuous_iff_continuousAt
      (f := fun p : ↥(F.toLink.image ∪ S)ᶜ => (ψ ∘ toSphereThree) p.1)).2 fun p =>
      (hg.isLocalDiffeomorphAt_comp_toSphereThree
        (fun h => p.2 (.inl h))).contMDiffAt.continuousAt.comp
          continuous_subtype_val.continuousAt).subtype_mk _⟩
  -- meridians
  have hmerF : ∀ {A : Set E3} (_ : A = F.toLink.image ∪ S) (i : Fin F.numComponents),
      ∃ (γ : C(Circle, ↥Aᶜ)) (γS : C(Circle, ↥(F.toLink.image ∪ S)ᶜ)),
        IsMeridianLoop (standardOrientation 3) A (F.curve i) univ γ ∧
        (∀ w, (γS w : E3) = γ w) ∧ g i = om' (loopHomologyClass (J.comp (j.comp γS))) := by
    intro A hA i
    subst hA
    obtain ⟨γ, hγ⟩ := hτ.1.exists_isMeridianLoop_union
      (hS ▸ G₀.1.isCompact_image.isClosed) hdS i
    have hγ' : ∃ γ₀ : C(Circle, ↥(L₀.toLink.image ∪ G₀.1.image)ᶜ),
        IsMeridianLoop (standardOrientation 3) (L₀.toLink.image ∪ G₀.1.image) (L₀.curve i) univ
          γ₀ ∧ ∀ w, (γ₀ w : E3) = γ w := by
      rw [hS]
      exact ⟨γ, hγ, fun _ => rfl⟩
    obtain ⟨γ₀, hγ₀, hγe⟩ := hγ'
    refine ⟨γ, γ, hγ, fun _ => rfl, ?_⟩
    obtain ⟨j₀, hj₀⟩ := exists_exteriorMap hg hR₀.disjoint hR₀.carried
    rw [hR₀.degree i γ₀ (j₀.comp γ₀) hγ₀ fun w => hj₀ _]
    exact homloop U₀ hU₀ _ (j.comp γ) fun w =>
      (congrArg (fun p => ψ (toSphereThree p)) (hγe w)).symm.trans (hj₀ (γ₀ w)).symm
  -- the readings before surgery
  have hreadX : ∀ U ∈ Ω.support, (X U).IsReadBy F ψ (W U) g := fun U hUs => by
    obtain ⟨gU, hgU⟩ := exists_isReadBy (X := X U) (G := W U) (L := F) hg (hW U ▸ hdS) (hcW U hUs)
    obtain rfl : gU = g := funext fun i => by
      obtain ⟨γ, γS, hγ, hγS, he⟩ := hmerF (congrArg (F.toLink.image ∪ ·) (hW U)) i
      obtain ⟨j₁, hj₁⟩ := exists_exteriorMap hg hgU.disjoint hgU.carried
      rw [he, hgU.degree i γ (j₁.comp γ) hγ fun w => hj₁ _]
      exact homloop U hUs _ (j.comp γS) fun w =>
        (congrArg (fun p => ψ (toSphereThree p)) (hγS w)).trans (hj₁ (γ w)).symm
    exact hgU
  -- the reading after surgery
  have hTimg : T.toLink.image = F.toLink.image ∪ K₁.image := Set.ext fun p => by
    constructor
    · intro hp
      obtain ⟨a, t, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨i | i, rfl⟩ := e.surjective a
      · exact .inl (mem_iUnion.2 ⟨i, t, (hTF i t).1.symm⟩)
      · exact .inr (FramedLink.mem_image.2 ⟨0, t, by rw [Subsingleton.elim i 0]; rfl⟩)
    · rintro (hp | hp)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨e (.inl i), t, (hTF i t).1⟩
      · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
        exact mem_iUnion.2 ⟨e (.inr 0), t, rfl⟩
  have hTR : T.toLink.image ∪ R.1.image = F.toLink.image ∪ S := by rw [hTimg, union_assoc]
  have hdT : Disjoint T.toLink.image R.1.image := by
    rw [hTimg]; exact hdR.union_left hdK₁
  have hcT : EmbeddedRibbonGraph.IsCarriedBy ((φ ∘ ψ) ∘ toSphereThree) R.1 G' :=
    EmbeddedRibbonGraph.IsCarriedBy.trans_of_contMDiffOn (f := ψ ∘ toSphereThree) (g := φ)
      (fun p hp => hdiff p (.inr hp))
      H.source_tubes.isCompact_tubeCores.isClosed.isOpen_compl hGext
      (fun p hp => (H.isLocalDiffeomorphAt p hp).contMDiffAt.contMDiffWithinAt)
      (fun p hp => (bijective_differential (H.isLocalDiffeomorphAt p (hGext p hp))
        (by simp)).injective) hcR hGG'
  obtain ⟨gT, hRY⟩ := exists_isReadBy (X := Y) hgT hdT hcT
  obtain ⟨jY, hjY⟩ := exists_exteriorMap hgT hRY.disjoint hRY.carried
  have hgl' : ∀ i, gT (e (.inl i)) = g i := fun i => by
    obtain ⟨γ, γS, hγ, hγS, he⟩ := hmerF hTR i
    rw [show F.curve i = T.curve (e (.inl i)) from funext fun t => ((hTF i t).1).symm] at hγ
    rw [hRY.degree _ γ (jY.comp γ) hγ fun w => hjY _, he]
    refine congrArg (fun c => om' (loopHomologyClass c)) (ContinuousMap.ext fun w => Subtype.ext ?_)
    exact (hjY (γ w)).trans (congrArg (fun p => φ (ψ (toSphereThree p))) (hγS w).symm)
  have hgr : gT (e (.inr 0)) = z := by
    obtain ⟨γ, hγ, hγw⟩ := hmer 0 R.1.image <| disjoint_left.2 fun p hp hpR => by
      obtain ⟨q, rfl⟩ := hp
      refine disjoint_left.1 hG (hcR.image_eq.subset ⟨_, hpR, rfl⟩) ?_
      rw [Function.comp_apply, hTθ]
      exact mem_range_self _
    rw [hRY.degree _ γ (jY.comp γ) hγ fun w => hjY _]
    have hc : 0 < δ * (√2)⁻¹ := mul_pos hδ (by positivity)
    let c : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * (δ * (√2)⁻¹) + (s : ℝ)
    have hc0 : ∀ s, 0 < c s := fun s => by
      rcases eq_or_lt_of_le s.2.2 with h | h
      · simp [c, h]
      · have := mul_pos (sub_pos.2 h) hc
        linarith [s.2.1]
    let Hc : C(unitInterval × Circle, ↥(K.image ∪ G.image)ᶜ) :=
      ⟨fun p => ⟨θ 0 (1, (c p.1 : ℂ) * (p.2 : ℂ)), hθw _ (hc0 p.1) p.2⟩, by fun_prop⟩
    let γ₁ : C(Circle, ↥G'.imageᶜ) := J.comp (Hc.comp ⟨fun w => (1, w), by fun_prop⟩)
    have hH : (jY.comp γ).Homotopic γ₁ := ⟨{
      toFun := fun p => J (Hc p)
      continuous_toFun := (J.comp Hc).continuous
      map_zero_left := fun w => Subtype.ext (by
        rw [ContinuousMap.comp_apply, hjY]
        show φ (θ 0 (1, (c 0 : ℂ) * (w : ℂ))) = φ (ψ (toSphereThree (γ w)))
        rw [hγw, hTθ, squeeze_eq hδ, Circle.norm_coe]
        simp [Link.tubeCover, c, one_add_one_eq_two, Complex.real_smul])
      map_one_left := fun w => rfl }⟩
    rw [loopHomologyClass_eq_map (jY.comp γ),
      Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hH, ← loopHomologyClass_eq_map]
    exact hz γ₁ fun w => by simp [γ₁, J, Hc, c]
  have hgTI : ∀ a (m : ℤ), gT a ≠ QuotientAddGroup.mk (m : ℂ) := fun a => by
    obtain ⟨i | i, rfl⟩ := e.surjective a
    · exact fun m => hgl' i ▸ hgI i m
    · exact fun m => (Subsingleton.elim i 0) ▸ hgr ▸ hzI m
  -- the values
  choose β hβ using fun i => QuotientAddGroup.mk_surjective (g i)
  let ΩF : Fin F.numComponents → UnrolledWeightModule r →₀ ℂ := fun i => kirbyColour r (β i)
  have hΩF : ∀ i, IsKirbyColour r (g i) (ΩF i) := fun i =>
    ⟨β i, fun n h => hgI i n (by rw [← hβ i, h]), hβ i, rfl⟩
  let ΩT : Fin T.numComponents → UnrolledWeightModule r →₀ ℂ := fun a =>
    Sum.elim ΩF (fun _ => Ω) (e.symm a)
  have hΩT : ∀ a, IsKirbyColour r (gT a) (ΩT a) := fun a => by
    obtain ⟨i | i, rfl⟩ := e.surjective a
    · simpa [ΩT, hgl' i] using hΩF i
    · obtain rfl := Subsingleton.elim i 0
      simpa [ΩT, hgr] using hΩ
  have hproj : ∀ U ∈ Ω.support, (X U).HasProjectiveEdge := fun U hUs => by
    obtain ⟨a, ha, rfl⟩ := exists_eq_highestWeightModule_of_mem_kirbyColour hα (hΩα ▸ hUs)
    obtain ⟨h, eL, -, -, hL, -⟩ := hGU _ hUs
    refine ⟨.inl (eL (Fin.castAdd _ ⟨0, by show 0 < K.numComponents; omega⟩)), ?_⟩
    show Projective ((GU _).loopColour _)
    refine (congrArg (fun V => Projective V) (hL _)).mpr ?_
    show Projective (Fin.append _ G.loopColour (Fin.castAdd _ _))
    refine (congrArg (fun V => Projective V) (Fin.append_left _ _ _)).mpr ?_
    exact projective_highestWeightModule ha
  let x : UnrolledWeightModule r → ℂ := fun U =>
    F.normalizedValue r ((W U).valueWithLoops F.toFramedLink ΩF)
  let e' : Fin T.toFramedLink.numComponents ≃
      Fin K₁.numComponents ⊕ Fin F.toFramedLink.numComponents :=
    e.symm.trans (Equiv.sumComm _ _)
  have hbands : ∀ a, T.toFramedLink.band a = Sum.elim K₁.band F.toFramedLink.band (e' a) :=
    fun a => by
      obtain ⟨i | i, rfl⟩ := e.surjective a
      · rw [show e' (e (.inl i)) = .inr i from congrArg Sum.swap (e.symm_apply_apply (.inl i))]
        funext t
        show (⟨T.curve _ t, T.framing _ t⟩ : TangentBundle (𝓡 3) E3) =
          ⟨F.curve i t, F.framing i t⟩
        rw [(hTF i t).2]
        exact congrArg (fun p : E3 => (⟨p, F.framing i t⟩ : TangentBundle (𝓡 3) E3)) (hTF i t).1
      · rw [show e' (e (.inr i)) = .inl i from congrArg Sum.swap (e.symm_apply_apply (.inr i)),
          Subsingleton.elim i 0]
        rfl
  have hsum : R.valueWithLoops T.toFramedLink ΩT =
      ∑ U ∈ Ω.support, Ω U * (W U).valueWithLoops F.toFramedLink ΩF := by
    rw [SpaceRibbonGraph.valueWithLoops_eq_sum_single e' hbands rfl (0 : Fin 1) hdK₁
      (F.toFramedLink_image_eq ▸ hdR) ΩT]
    rw [show ΩT (e'.symm (.inl (0 : Fin 1))) = Ω from
        congrArg (Sum.elim ΩF fun _ => Ω) (e.symm_apply_apply (.inr 0)),
      show (fun i => ΩT (e'.symm (.inr i))) = ΩF from funext fun i =>
        congrArg (Sum.elim ΩF fun _ => Ω) (e.symm_apply_apply (.inl i))]
  refine ⟨F, T, e, x, T.normalizedValue r (R.valueWithLoops T.toFramedLink ΩT),
    ⟨τ, ψ, σ, hτ, hg⟩, ⟨τT, φ ∘ ψ, σT, hτT, hgT⟩, hblock, hvals,
    fun U hUs => hread (X U) F τ ψ σ (W U) g ΩF hτ hg (hreadX U hUs) (hX U hUs)
      (.inr (hproj U hUs)) hgI hΩF,
    hread Y T τT (φ ∘ ψ) σT R gT ΩT hτT hgT hRY hY
      (.inl fun h => (Fin.cast h (e (.inr 0))).elim0) hgTI hΩT, ?_⟩
  have hp := deltaPlus_ne_zero (r := r) hr
  have hm := deltaMinus_ne_zero (r := r) hr
  rw [SpatialFramedLink.normalizedValue, div_mul_cancel₀ _
    (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hm)), hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [x, SpatialFramedLink.normalizedValue]
  field_simp

end ColouredTriple

end Canon

end
