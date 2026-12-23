import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ClassErase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.SphereFormula
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# A presentation by the empty link

A surgery on the empty link is a diffeomorphism of the sphere. It turns every other presentation
of the triple into a surgery of the sphere, and the surgery formula gives that presentation the
value of the graph.

## Main results

* `Canon.ColouredTriple.normalizedValue_eq_value_of_empty`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A presentation by the empty link gives the value of any other computable presentation. -/
theorem ColouredTriple.normalizedValue_eq_value_of_empty
    (hformula : ∀ P : SphereSurgery, P.HasFormula r) (hr : ¬ 4 ∣ r) {X : ColouredTriple r}
    (hX : X.IsCompatible) {L L' : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hτ' : L'.toLink.HasTubeFramings τ' L'.framingNumber)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (hR' : X.IsReadBy L' ψ' G' g') (hne : L.numComponents = 0) (hP : G.HasProjectiveStrand)
    (hgen' : ∀ i (m : ℤ), g' i ≠ QuotientAddGroup.mk (m : ℂ))
    (Ω' : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ)
    (hΩ' : ∀ i, IsKirbyColour r (g' i) (Ω' i)) :
    L'.normalizedValue r (G'.valueWithLoops L'.toFramedLink Ω') = G.value := by
  have hgl : L.IsGluedBy X.manifold.orientation ψ := ⟨τ, σ, hτ, hg⟩
  obtain ⟨D, hD, hDe⟩ := hgl.exists_diffeomorph_of_numComponents_eq_zero hne
  have hcD : EmbeddedRibbonGraph.IsCarriedBy D G.inSphere X.graph :=
    (hDe ▸ hR.carried : EmbeddedRibbonGraph.IsCarriedBy (D ∘ toSphereThree) G.1 X.graph).map_source
      contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective
      fun x _ => D.mdifferentiable (by simp) _
  have hgP := hg'.comp_diffeomorph D.symm (IsOrientationPreserving.symm_diffeomorph hD)
  let P : SphereSurgery := ⟨L', τ', _, _, hτ', hgP⟩
  -- the class of the sphere
  have hE : IsEmpty (Fin L.numComponents) := by rw [hne]; infer_instance
  have hd₀ : Disjoint L.toFramedLink.image G.1.image := by
    rw [L.toFramedLink_image_eq]
    exact hR.disjoint
  obtain ⟨θ₀, hθ₀, hval⟩ := SpaceRibbonGraph.exists_class_withLoops hX hg hR
    (fun i => highestWeightModule r (0 : ℂ)) isEmptyElim hd₀
  have him : (G.withLoops L.toFramedLink (fun i => highestWeightModule r
    (0 : ℂ)) hd₀).inSphere.image
      = G.inSphere.image := by
    refine (G.image_inSphere_withLoops L _ hd₀).trans ?_
    rw [show L.toLink.image = ∅ by simp [Link.image], empty_union]
    exact (G.1.image_map _ _ _).symm
  let ι : C(↥G.inSphere.imageᶜ, ↥(G.withLoops L.toFramedLink
      (fun i => highestWeightModule r (0 : ℂ)) hd₀).inSphere.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (him.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
  let θ := θ₀.comp (singularHomologyMap 1 ι)
  have hθ : (G.sphereTriple θ).IsCompatible := fun e γ hγ => by
    obtain ⟨e', hc, hdom, hcol⟩ := G.exists_strand_withLoops L.toFramedLink _ hd₀ e
    let γ₁ : C(Circle, ↥G.inSphere.imageᶜ) := γ
    show weightDegree (θ₀ (singularHomologyMap 1 ι (loopHomologyClass γ₁))) _
    rw [singularHomologyMap_loopHomologyClass]
    obtain ⟨φ, h1, h2, h3, haxis, hs, hw⟩ := hγ
    have h := hθ₀ e' (ι.comp γ₁)
    have h' := h ⟨φ, h1, h2, h3, fun x => (Set.ext_iff.1 him _).trans (haxis x),
      by
        obtain ⟨s, hs⟩ := hs
        exact ⟨s, hs.1, hs.2.1, fun z => ⟨hdom.symm.subset (hs.2.2 z).1,
          (hs.2.2 z).2.trans (congrFun hc _).symm⟩⟩, hw⟩
    exact hcol ▸ h'
  -- the other presentation read on the sphere
  have hdiff : ∀ x ∈ G'.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) x :=
    fun x hx => ((hg'.exterior_localDiffeomorph _ fun ⟨y, hy, e⟩ =>
      disjoint_left.1 hR'.disjoint (toSphereThree_injective e ▸ hy) hx).mdifferentiableAt
        (by simp)).comp x (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere :=
    EmbeddedRibbonGraph.IsCarriedBy.trans_of_contMDiffOn (g := ⇑D.symm) hdiff isOpen_univ
      (subset_univ _) D.symm.contMDiff.contMDiffOn
      (fun y _ => (D.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)
      hR'.carried hcD.symm
  have hread : (G.sphereTriple θ).IsReadBy P.link P.glue G' g' := by
    refine ⟨hR'.disjoint, hcar, fun i γ γ' hγ hγ' => ?_⟩
    let γ₁ : C(Circle, ↥G.inSphere.imageᶜ) := γ'
    have hoff : ∀ w, D (γ₁ w : SphereThree) ∈ X.graph.imageᶜ := fun w hm => by
      rw [← hcD.image_eq] at hm
      obtain ⟨x, hx, e⟩ := hm
      exact (γ₁ w).2 (D.injective e ▸ hx)
    let γX : C(Circle, ↥X.graph.imageᶜ) :=
      ⟨fun w => ⟨D (γ₁ w : SphereThree), hoff w⟩,
        (D.continuous.comp (continuous_subtype_val.comp γ₁.continuous)).subtype_mk _⟩
    refine (hR'.degree i γ γX hγ fun w => ?_).trans ?_
    · show D (γ₁ w : SphereThree) = _
      rw [show (γ₁ w : SphereThree) = P.glue (toSphereThree (γ w)) from hγ' w]
      exact D.apply_symm_apply _
    · show _ = θ₀ (singularHomologyMap 1 ι (loopHomologyClass γ₁))
      rw [singularHomologyMap_loopHomologyClass]
      exact (hval (ι.comp γ₁) γX fun w => congrFun hDe (γ₁ w : SphereThree)).symm
  have h := hformula P G' G θ g' Ω' hθ hread hP hgen' hΩ'
  rw [SpatialFramedLink.normalizedValue, h]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ (deltaPlus_ne_zero hr))
    (pow_ne_zero _ (deltaMinus_ne_zero hr)))

end Canon

end
