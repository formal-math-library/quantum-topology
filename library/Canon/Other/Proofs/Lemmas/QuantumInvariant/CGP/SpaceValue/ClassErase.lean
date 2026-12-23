import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.LinkingClass
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Erasing a loop from a compatible class

A compatible class on the complement of a graph with a loop added is the sum of a compatible
class on the complement of the graph and the linking numbers with the loop times its value on
the meridian of the loop.

## Main results

* `Canon.SpaceRibbonGraph.exists_class_erase`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule Link.IsOpenTubeFamily

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace SpaceRibbonGraph

/-- Every strand of a graph is a strand of the graph with loops added. -/
lemma exists_strand_withLoops (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (e : G.inSphere.Strand) :
    ∃ e' : (G.withLoops L c hd).inSphere.Strand,
      (G.withLoops L c hd).inSphere.curve e' = G.inSphere.curve e ∧
      (G.withLoops L c hd).inSphere.domain e' = G.inSphere.domain e ∧
      (G.withLoops L c hd).inSphere.strandColour e' = G.inSphere.strandColour e := by
  rcases e with j | j
  · refine ⟨.inl (Fin.natAdd L.numComponents j), funext fun t => ?_, rfl, ?_⟩
    · show toSphereThree ((Fin.append L.band G.1.loop (Fin.natAdd L.numComponents j)) t).proj = _
      erw [Fin.append_right]
      rfl
    · show Fin.append _ _ (Fin.natAdd L.numComponents j) = _
      erw [Fin.append_right]
      rfl
  · refine ⟨.inr (finSumFinEquiv (Sum.inr j)), funext fun t => ?_, rfl, ?_⟩
    · show toSphereThree ((Sum.elim
        (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c).1.edge
        G.1.edge (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) t).proj = _
      erw [Equiv.symm_apply_apply]
      rfl
    · show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
      erw [Equiv.symm_apply_apply]
      rfl

/-- A compatible class on the graph with one loop, of value `v` on the meridians of the loop, is
a compatible class on the graph plus the linking numbers with the loop times `v`. -/
theorem exists_class_erase (R : SpaceRibbonGraph r) (U : SpatialFramedLink)
    (hU : U.numComponents = 1) (c : Fin U.numComponents → UnrolledWeightModule r)
    (hd : Disjoint U.toFramedLink.image R.1.image)
    (θ' : singularHomology 1 ↥(R.withLoops U.toFramedLink c hd).inSphere.imageᶜ →+
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ' : ((R.withLoops U.toFramedLink c hd).sphereTriple θ').IsCompatible)
    (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hv : ∀ (i : Fin U.numComponents)
      (γ : C(Circle, ↥(R.withLoops U.toFramedLink c hd).inSphere.imageᶜ)),
      IsMeridianLoop (ManifoldOrientation.sphere 3) (R.withLoops U.toFramedLink c hd).inSphere.image
        (fun t => toSphereThree (U.curve i t)) univ γ → θ' (loopHomologyClass γ) = v) :
    ∃ θ, (R.sphereTriple θ).IsCompatible ∧
      ∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥(R.withLoops U.toFramedLink c hd).inSphere.imageᶜ))
        (γ' : C(Circle, ↥R.inSphere.imageᶜ)) (i : Fin U.numComponents)
        (h : AreDisjointLoops γ₀ (U.curve i)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
        (∀ w, (γ' w : SphereThree) = γ w) →
        θ' (loopHomologyClass γ) = θ (loopHomologyClass γ') + Canon.linkingNumber h • v := by
  classical
  let A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
  let i₀ : Fin U.numComponents := ⟨0, by omega⟩
  have hi : ∀ i : Fin U.numComponents, i = i₀ := fun i => Fin.ext (by omega)
  let W := R.withLoops U.toFramedLink c hd
  have hUimg : U.toFramedLink.image = U.toLink.image := by
    simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, ← Set.range_comp]
    rfl
  have hRimg : R.inSphere.image = toSphereThree '' R.1.image := EmbeddedRibbonGraph.image_map ..
  have hWimg : W.inSphere.image = U.toLink.sphereImage ∪ R.inSphere.image := by
    rw [show W.inSphere.image = toSphereThree '' W.1.image from EmbeddedRibbonGraph.image_map ..,
      show W.1.image = _ from image_withLoops c hd, hUimg, image_union, hRimg]
    rfl
  have hRclosed : IsClosed R.inSphere.image := by
    rw [hRimg]
    exact (R.1.isCompact_image.image continuous_toSphereThree).isClosed
  have hdU : ∀ t, U.curve i₀ t ∉ R.1.image := fun t => Set.disjoint_left.1 hd (by
    rw [hUimg]; exact mem_iUnion.2 ⟨i₀, t, rfl⟩)
  -- a tube that misses the graph
  obtain ⟨τ₀, hτ₀⟩ := U.exists_hasTubeFramings
  obtain ⟨δ, hδ, hthin⟩ := hτ₀.1.exists_thin i₀ R.1.isCompact_image.isClosed hdU
  let τ : Fin U.numComponents → ℝ × ℂ → E3 := fun i p => τ₀ i (p.1, squeeze δ p.2)
  have hτ : U.toLink.IsOpenTubeFamily τ := hτ₀.1.shrink fun _ => hδ
  have hoff : ∀ p, τ i₀ p ∉ R.1.image := fun p => hthin _ _ (norm_squeeze_lt hδ _)
  have hoffS : ∀ p, sphereTube τ i₀ p ∈ R.inSphere.imageᶜ := fun p hm => by
    rw [hRimg] at hm
    exact hoff _ (toSphereThree_injective.mem_set_image.1 hm)
  let e : Circle × ℂ → ↥R.inSphere.imageᶜ := fun p => ⟨sphereTube τ i₀ p, hoffS p⟩
  have he : Topology.IsOpenEmbedding e :=
    Topology.IsOpenEmbedding.of_comp e hRclosed.isOpen_compl.isOpenEmbedding_subtypeVal
      (hτ.isOpenEmbedding_sphereTube i₀)
  let K : Set ↥R.inSphere.imageᶜ := Subtype.val ⁻¹' U.toLink.sphereImage
  have hmem : ∀ p, e p ∈ K ↔ p.2 = 0 := fun p => by
    refine ⟨fun h => by_contra fun hp => hτ.sphereTube_notMem (a := p.1) hp h, fun h => ?_⟩
    exact hτ.mem_sphereImage_iff.2 ⟨i₀, p.1, by show _ = sphereTube τ i₀ p; rw [← h]⟩
  have hsub : K ⊆ range e := fun x hx => by
    obtain ⟨i, a, ha⟩ := hτ.mem_sphereImage_iff.1 hx
    obtain rfl := hi i
    exact ⟨(a, 0), Subtype.ext ha⟩
  -- the class less the linking numbers
  let f : C(↥Kᶜ, ↥W.inSphere.imageᶜ) := ⟨fun x => ⟨x.1.1, fun h => by
      rw [hWimg] at h; exact h.elim x.2 x.1.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥Kᶜ, ↥(U.toLink.sphereImage)ᶜ) := ⟨fun x => ⟨x.1.1, x.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨χ, hχ⟩ := U.toLink.exists_hom_linkingNumber i₀
  let lkV : singularHomology 1 ↥(U.toLink.sphereImage)ᶜ →+ A := (zmultiplesHom A v).comp χ
  let u : singularHomology 1 ↥Kᶜ →+ A :=
    θ'.comp (singularHomologyMap 1 f) - lkV.comp (singularHomologyMap 1 g)
  -- it vanishes on the circle about the loop
  let m : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨e (1, w), fun h => Circle.coe_ne_zero w ((hmem _).1 h)⟩,
    (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hu : u (loopHomologyClass m) = 0 := by
    obtain ⟨ε, hε, hdet⟩ := hτ.exists_det_pos i₀
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨h1, h2, h3, h4', haxis⟩ := hτ.axisChart_tube i₀ hε0 hdet
    let φ := fun x : E3 => τ i₀ (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)
    have h4 : ∀ x, φ x ∈ U.toLink.image ∪ R.1.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
      rw [mem_union, or_iff_left (show φ x ∉ R.1.image from hoff _)]
      exact h4' x
    let s := fun z : ℝ => Real.arctan z / (2 * π)
    have hs : StrictMono s := Real.arctan_strictMono.div_const Real.two_pi_pos
    have hsc : Continuous s := by fun_prop
    have hsa : ∀ z, s z ∈ (univ : Set ℝ) ∧ φ !₂[0, 0, z] = U.curve i₀ (s z) := fun z =>
      ⟨mem_univ _, haxis z⟩
    have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x =>
      (h1 x).contMDiffAt.continuousAt
    let μ : C(Circle, ↥(U.toLink.image ∪ R.1.image)ᶜ) :=
      ⟨fun w => ⟨φ !₂[(w : ℂ).re, (w : ℂ).im, 0], fun h => by
        obtain ⟨h0, h0'⟩ := (h4 _).1 h
        simp at h0 h0'
        exact Circle.coe_ne_zero w (Complex.ext h0 h0')⟩,
      (hφc.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))).subtype_mk _⟩
    have hμ : ∀ w, (μ w : E3) = τ i₀ (0, ⟨(w : ℂ).re, ε * (w : ℂ).im⟩) := fun w => by
      simp [μ, φ]
    have h6 : ∀ w : Circle, (μ w : E3) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0] := fun w => rfl
    have hm1 : ∀ z : ℂ, sphereTube τ i₀ (1, z) = toSphereThree (τ i₀ (0, z)) := fun z => by
      simp [sphereTube, Link.onSolidTorus]
    let μS : C(Circle, ↥W.inSphere.imageᶜ) := ⟨fun w => ⟨toSphereThree (μ w).1, fun h => by
        refine (μ w).2 ?_
        rw [hWimg, hRimg] at h
        exact h.imp toSphereThree_injective.mem_set_image.1
          toSphereThree_injective.mem_set_image.1⟩,
      (continuous_toSphereThree.comp (continuous_subtype_val.comp μ.continuous)).subtype_mk _⟩
    have hμS : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
        (fun t => toSphereThree (U.curve i₀ t)) univ μS := by
      refine ⟨toSphereThree ∘ φ, fun x => ?_, toSphereThree_injective.comp h2, ?_, fun x => ?_,
        ⟨s, hs, hsc, fun z => ⟨mem_univ _, congrArg toSphereThree (hsa z).2⟩⟩,
        fun w => congrArg toSphereThree (h6 w)⟩
      · exact IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := SphereThree) (h1 x)
          (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
      · exact IsOrientationPreserving.comp preservesOrientationAt_toSphereThree h3
          (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt
            (by simp))
          fun y => (h1 y).mdifferentiableAt (by simp)
      · rw [hWimg, hRimg, ← h4 x]
        exact or_congr toSphereThree_injective.mem_set_image toSphereThree_injective.mem_set_image
    let μU : C(Circle, ↥U.toLink.complement) := ⟨fun w => ⟨(μ w).1, fun h => (μ w).2 (.inl h)⟩,
      (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
    have hμU : IsMeridianLoop (standardOrientation 3) U.toLink.image (U.curve i₀) univ μU := by
      refine ⟨φ, h1, h2, h3, fun x => ?_, ⟨s, hs, hsc, hsa⟩, h6⟩
      refine ⟨fun h => (h4 x).1 (.inl h), fun h => ((h4 x).2 h).resolve_right fun hR => ?_⟩
      have hx : φ x = φ !₂[0, 0, x 2] := by
        congr 1; ext k; fin_cases k <;> simp [h.1, h.2]
      rw [hx, (hsa (x 2)).2] at hR
      exact hdU _ hR
    let m' : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨e (1, ⟨(w : ℂ).re, ε * (w : ℂ).im⟩), fun h => by
        have h0 := (hmem _).1 h
        have hre : (w : ℂ).re = 0 := congrArg Complex.re h0
        have him : ε * (w : ℂ).im = 0 := congrArg Complex.im h0
        exact Circle.coe_ne_zero w (Complex.ext hre ((mul_eq_zero.1 him).resolve_left
          (by rcases hε with rfl | rfl <;> norm_num)))⟩,
      (he.continuous.comp (continuous_const.prodMk (by
        simp only [Complex.mk_eq_add_mul_I]; fun_prop))).subtype_mk _⟩
    have hm' : u (loopHomologyClass m') = 0 := by
      have e1 : f.comp m' = μS := ContinuousMap.ext fun w => Subtype.ext (by
        show sphereTube τ i₀ _ = toSphereThree (μ w).1
        rw [hm1, hμ])
      have e2 : g.comp m' = U.toLink.complementMap.comp μU := ContinuousMap.ext fun w =>
        Subtype.ext (by
          show sphereTube τ i₀ _ = toSphereThree (μ w).1
          rw [hm1, hμ])
      have hdl : AreDisjointLoops
          (fun t : ℝ => (μU (Circle.exp (2 * π * t)) : E3)) (U.curve i₀) := by
        refine ⟨?_, (U.smooth i₀).of_le (by simp), fun t => ?_, U.periodic i₀, fun a b e => ?_⟩
        · rw [show (fun t : ℝ => (μU (Circle.exp (2 * π * t)) : E3)) =
            fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] from funext fun t =>
              (h6 _).trans (by
                rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])]
          exact ((contMDiff_iff_contDiff.1 fun y => (h1 y).contMDiffAt).of_le (by simp)).comp
            (contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;> fun_prop)
        · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
        · exact (μU (Circle.exp (2 * π * a))).2 (mem_iUnion.2 ⟨i₀, b, e.symm⟩)
      show θ' _ - lkV _ = 0
      rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, e1, e2,
        hv i₀ μS hμS]
      show v - χ _ • v = 0
      rw [hχ μU _ hdl fun t => rfl, Link.linkingNumber_isMeridianLoop hμU i₀ hdl, if_pos rfl,
        one_smul, sub_self]
    rcases hε with rfl | rfl
    · rwa [show m' = m from ContinuousMap.ext fun w => Subtype.ext (congrArg e (Prod.ext rfl
        (Complex.ext rfl (one_mul _))))] at hm'
    · rw [show m = m'.comp ⟨fun w => w⁻¹, continuous_inv⟩ from ContinuousMap.ext fun w =>
        Subtype.ext (congrArg e (Prod.ext rfl (Complex.ext (by simp)
          (by simp)))), loopHomologyClass_inv, map_neg, hm', neg_zero]
  let : DivisibleBy A ℤ := Function.Surjective.divisibleBy
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 : ℂ))) (QuotientAddGroup.mk'_surjective _)
    fun a n => map_zsmul _ n a
  obtain ⟨θ, hθ⟩ := exists_hom_extend_of_tube he
    (U.toLink.isClosed_sphereImage.preimage continuous_subtype_val) hmem hsub u m (fun w => rfl) hu
  refine ⟨θ, fun e₀ (γ : C(Circle, ↥R.inSphere.imageᶜ)) hγ => ?_, fun γ₀ γ γ' i h hγ0 hγγ' => ?_⟩
  · -- shrink the meridian of the graph off the loop
    obtain ⟨e', hcur, hdom, hcol⟩ := exists_strand_withLoops R U.toFramedLink c hd e₀
    have haC : ∀ t ∈ R.inSphere.domain e₀, R.inSphere.curve e₀ t ∉ U.toLink.sphereImage := by
      intro t ht
      rintro ⟨y, hy, hye⟩
      have hm : toSphereThree y ∈ R.inSphere.image :=
        hye ▸ Or.inl (mem_iUnion.2 ⟨e₀, t, ht, rfl⟩)
      rw [hRimg, toSphereThree_injective.mem_set_image] at hm
      exact Set.disjoint_left.1 hd (hUimg.symm ▸ hy) hm
    obtain ⟨δ', hδ', hh, c₀, hnull⟩ :=
      (show IsMeridianLoop (ManifoldOrientation.sphere 3) R.inSphere.image
          (R.inSphere.curve e₀) (R.inSphere.domain e₀) γ from hγ).exists_avoiding
        U.toLink.isClosed_sphereImage haC
    let δW : C(Circle, ↥W.inSphere.imageᶜ) := ⟨fun w => ⟨(δ' w).1, fun hm => (δ' w).2 (by
        rw [hWimg, Set.union_comm] at hm; exact hm)⟩,
      (continuous_subtype_val.comp δ'.continuous).subtype_mk _⟩
    have hδW : IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image
        (W.inSphere.curve e') (W.inSphere.domain e') δW := by
      obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := hδ'
      refine ⟨φ, h1, h2, h3, fun x => ?_, ?_, h6⟩
      · rw [hWimg, Set.union_comm]; exact h4 x
      · rw [hcur, hdom]; exact h5
    have hdeg := hθ' e' δW hδW
    let δK : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨⟨(δ' w).1, fun hm => (δ' w).2 (.inl hm)⟩,
        fun hm => (δ' w).2 (.inr hm)⟩,
      ((continuous_subtype_val.comp δ'.continuous).subtype_mk _).subtype_mk _⟩
    have e1 : θ (loopHomologyClass γ) = u (loopHomologyClass δK) := by
      rw [← hθ, singularHomologyMap_loopHomologyClass]
      exact congrArg θ (loopHomologyClass_eq_of_homotopic hh.symm)
    have e2 : lkV (singularHomologyMap 1 g (loopHomologyClass δK)) = 0 := by
      rw [singularHomologyMap_loopHomologyClass,
        show g.comp δK = (ContinuousMap.inclusion
          (compl_subset_compl.2 subset_union_right)).comp δ' from
        ContinuousMap.ext fun w => Subtype.ext rfl,
        loopHomologyClass_eq_zero_of_homotopic_const hnull, map_zero]
    show weightDegree (θ (loopHomologyClass γ)) (R.inSphere.strandColour e₀)
    rw [e1, ← hcol]
    have e3 : u (loopHomologyClass δK) = θ' (loopHomologyClass δW) := by
      show θ' _ - lkV _ = _
      rw [e2, sub_zero, singularHomologyMap_loopHomologyClass]
      rfl
    rw [e3]
    exact hdeg
  · obtain rfl := hi i
    let γK : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨γ' w, fun hm => (γ w).2
        (hWimg.symm.subset (.inl (hγγ' w ▸ hm : (γ w : SphereThree) ∈ U.toLink.sphereImage)))⟩,
      γ'.continuous.subtype_mk _⟩
    have hU0 : ∀ t, γ₀ t ∈ U.toLink.complement := fun t hm => (γ (Circle.exp (2 * π * t))).2
      (hWimg.symm.subset (.inl ⟨_, hm, (hγ0 t).symm⟩))
    have hγ'pole : ∀ w, (γ' w : SphereThree) ≠ SphereThree.northPole := fun w => by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
        ⟨Complex.arg w / (2 * π), by
          rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
      rw [hγγ', hγ0]; exact toSphereThree_ne_northPole _
    have hofS : ∀ w, ofSphereThree (γ' w : SphereThree) ∈ U.toLink.complement := fun w => by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = w :=
        ⟨Complex.arg w / (2 * π), by
          rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
      rw [hγγ', hγ0, ofSphereThree_toSphereThree]; exact hU0 t
    let γU : C(Circle, ↥U.toLink.complement) := ⟨fun w => ⟨_, hofS w⟩,
      (continuousOn_ofSphereThree.comp_continuous (continuous_subtype_val.comp γ'.continuous)
        hγ'pole).subtype_mk hofS⟩
    have e1 : g.comp γK = U.toLink.complementMap.comp γU := ContinuousMap.ext fun w =>
      Subtype.ext (toSphereThree_ofSphereThree (hγ'pole w)).symm
    have hlk : χ (loopHomologyClass (U.toLink.complementMap.comp γU)) = Canon.linkingNumber h :=
      hχ γU γ₀ h fun t => by
        show ofSphereThree (γ' _ : SphereThree) = _
        rw [hγγ', hγ0, ofSphereThree_toSphereThree]
    have e2 : θ (loopHomologyClass γ') = u (loopHomologyClass γK) := by
      rw [← hθ, singularHomologyMap_loopHomologyClass]
      rfl
    rw [e2]
    show _ = θ' _ - lkV _ + _
    rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass, e1]
    show _ = _ - χ _ • v + _
    rw [hlk, show f.comp γK = γ from ContinuousMap.ext fun w => Subtype.ext (hγγ' w),
      sub_add_cancel]

end SpaceRibbonGraph

end Canon

end
