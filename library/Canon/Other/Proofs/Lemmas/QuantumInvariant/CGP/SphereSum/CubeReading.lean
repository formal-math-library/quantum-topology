import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumReading
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures

/-!
# Readings that differ in a compact set off the link

A triple that differs from a read one only over a compact set of space off the link is read by a
graph that differs from the given one only in that set. The degree of a component is unchanged
when loops close to it stay where the class is unchanged.

## Main results

* `Canon.ColouredTriple.IsReadBy.exists_cubeReading`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G₀ : SpaceRibbonGraph r}
  {g₀ : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **The reading of a changed cube.** If the graph `T` is that of a read triple off the image of
the compact set `K` off the link and the class `w` is that of the triple on loops off `K` and `S`,
then `(T, w)` is read by a graph that changes only in `K`; the degrees are kept at the components
with a neighbourhood that `S` misses and are the values of `w` on meridians off `K`. -/
theorem IsReadBy.exists_cubeReading
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G₀ g₀)
    (hP₀ : (RibbonPicture.ofGraph G₀.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph)
    (hcore : ∀ i t, σ i (t, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image)
    {K : Set E3} (hK : IsCompact K) (hLK : Disjoint L.toLink.image K)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier) (hT : T.numEnds = 0)
    (w : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hag : (RibbonPicture.ofGraph T).restrict ((ψ ∘ toSphereThree) '' K)ᶜ =
      (RibbonPicture.ofGraph X.graph).restrict ((ψ ∘ toSphereThree) '' K)ᶜ)
    {S : Set X.manifold.carrier}
    (hw : ∀ (c : C(Circle, ↥X.graph.imageᶜ)) (c' : C(Circle, ↥T.imageᶜ)),
      (∀ u, (c u : X.manifold.carrier) = c' u) →
      (∀ u, (c' u : X.manifold.carrier) ∉ (ψ ∘ toSphereThree) '' K ∪ S) →
      w (loopHomologyClass c') = X.omega (loopHomologyClass c)) :
    ∃ (G : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (⟨X.manifold, T, hT, w⟩ : ColouredTriple r).IsReadBy L ψ G g ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph T ∧
      (RibbonPicture.ofGraph G.1).restrict Kᶜ = (RibbonPicture.ofGraph G₀.1).restrict Kᶜ ∧
      G.1.image ⊆ G₀.1.image ∪ K ∧
      (∀ (i : Fin L.numComponents) (O : Set E3), IsOpen O → range (L.curve i) ⊆ O →
        Disjoint ((ψ ∘ toSphereThree) '' (O \ L.toLink.image)) S → g i = g₀ i) ∧
      ∀ (i : Fin L.numComponents) (μ : C(Circle, ↥(L.toLink.image ∪ (G₀.1.image ∪ K))ᶜ)),
        IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ (G₀.1.image ∪ K)) (L.curve i)
          univ μ →
        ∀ c' : C(Circle, ↥T.imageᶜ),
          (∀ u, (c' u : X.manifold.carrier) = ψ (toSphereThree (μ u))) →
            g i = w (loopHomologyClass c') := by
  set F := ψ ∘ toSphereThree
  set X' : ColouredTriple r := ⟨X.manifold, T, hT, w⟩
  -- off the set the graphs are one
  have hoff : ∀ z ∈ T.image, z ∉ F '' K → z ∈ X.graph.image := fun z hz hzK => by
    rw [← RibbonPicture.points_ofGraph] at hz ⊢
    refine RibbonPicture.points_restrict_subset _ (F '' K)ᶜ (hag ▸ ?_)
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · exact .inl ⟨d, ⟨hd, hzK⟩, rfl⟩
    · obtain ⟨c, hc, p, rfl⟩ := mem_iUnion₂.1 hz
      exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hzK⟩, p, rfl⟩)
  have hout : ∀ z ∈ K, toSphereThree z ∉ L.toLink.sphereImage := fun z hz hm =>
    disjoint_right.1 hLK hz (toSphereThree_injective.mem_set_image.1 hm)
  have hcore' : ∀ i t, σ i (t, 0) ∉ X'.graph.image := fun i t hm =>
    hcore i t (hoff _ hm fun ⟨z, hz, e⟩ => hg.core_notMem i t ⟨_, hout z hz, e⟩)
  have hpole' : ψ SphereThree.northPole ∉ X'.graph.image := fun hm =>
    hpole (hoff _ hm fun ⟨z, hz, e⟩ => toSphereThree_ne_northPole z
      (hg.exterior_injective (hout z hz) L.toLink.northPole_notMem_sphereImage e))
  obtain ⟨G, g, hR', hP⟩ := exists_isReadBy_picture_of_notMem (X := X') hg hcore' hpole'
  have hGV : G.1.image ⊆ L.toLink.imageᶜ := fun z hz => disjoint_right.1 hR'.disjoint hz
  have hG₀V : G₀.1.image ⊆ L.toLink.imageᶜ := fun z hz => disjoint_right.1 hR.disjoint hz
  have hres : ∀ (H : SpaceRibbonGraph r), H.1.image ⊆ L.toLink.imageᶜ →
      (((RibbonPicture.ofGraph H.1).restrict Kᶜ).map F : RibbonPicture (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier) =
        (((RibbonPicture.ofGraph H.1).map F : RibbonPicture (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)).restrict
          (F '' K)ᶜ := fun H hH => by
    rw [RibbonPicture.restrict_map]
    refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
    rw [RibbonPicture.points_ofGraph] at hz
    refine ⟨fun hzK ⟨v, hv, e⟩ => hzK ?_, fun hzK hz' => hzK ⟨z, hz', rfl⟩⟩
    rwa [← hg.injOn_comp_toSphereThree (disjoint_right.1 hLK hv) (hH hz) e]
  have hKeq : (RibbonPicture.ofGraph G.1).restrict Kᶜ =
      (RibbonPicture.ofGraph G₀.1).restrict Kᶜ := by
    refine RibbonPicture.eq_of_map_eq hg.injOn_comp_toSphereThree
      (fun z hz => (bijective_differential (hg.isLocalDiffeomorphAt_comp_toSphereThree hz)
        (by simp)).injective)
      ((RibbonPicture.points_restrict_subset _ _).trans
        ((RibbonPicture.points_ofGraph _).le.trans hGV))
      ((RibbonPicture.points_restrict_subset _ _).trans
        ((RibbonPicture.points_ofGraph _).le.trans hG₀V))
      (fun d hd => RibbonPicture.direction_proj G.1 d hd.1)
      (fun d hd => RibbonPicture.direction_proj G₀.1 d hd.1) ?_
    rw [hres G hGV, hres G₀ hG₀V, hP, hP₀]
    exact hag
  have hsub : G.1.image ⊆ G₀.1.image ∪ K := fun z hz => by
    by_cases hzK : z ∈ K
    · exact .inr hzK
    · refine .inl ?_
      rw [← RibbonPicture.points_ofGraph] at hz ⊢
      refine RibbonPicture.points_restrict_subset _ Kᶜ (hKeq ▸ ?_)
      exact RibbonLevel.mem_points_restrict hz hzK
  have hcl : IsClosed (G₀.1.image ∪ K) := G₀.1.isCompact_image.isClosed.union hK.isClosed
  have hdL : Disjoint L.toLink.image (G₀.1.image ∪ K) := hR.disjoint.union_right hLK
  have hcurve : ∀ i, range (L.curve i) ⊆ L.toLink.image := fun i z hz => mem_iUnion.2 ⟨i, hz⟩
  refine ⟨G, g, hR', hP, hKeq, hsub, fun i O hO hiO hdis => ?_, fun i μ hμ c' hc' => ?_⟩
  · -- a meridian near the component
    obtain ⟨φ, s, hφ, hs⟩ := hg.tubes.exists_isMeridianChart hcl hdL i 0
    obtain ⟨φ', s', hφ', -, -⟩ := hφ.exists_union (C := Oᶜ) hO.isClosed_compl (fun hm => by
      refine hm (hiO ⟨s 0, ?_⟩)
      rw [← hφ.axis 0]
      congr 1
      ext k; fin_cases k <;> simp)
    rw [union_assoc] at hφ'
    obtain ⟨γ, hγ, -⟩ := hφ'.exists_loop
    obtain ⟨γ₀, hγ₀, hγ₀'⟩ := hγ.exists_recast (K := L.toLink.image ∪ G₀.1.image) (hcurve i)
      subset_union_left (union_subset_union_right _ (subset_union_left.trans subset_union_left))
    obtain ⟨γ₁, hγ₁, hγ₁'⟩ := hγ.exists_recast (K := L.toLink.image ∪ G.1.image) (hcurve i)
      subset_union_left (union_subset_union_right _ (hsub.trans subset_union_left))
    obtain ⟨J, hJ⟩ := exists_exteriorMap hg hR.disjoint hR.carried
    obtain ⟨J', hJ'⟩ := exists_exteriorMap (X := X') hg hR'.disjoint hR'.carried
    rw [hR.degree i γ₀ (J.comp γ₀) hγ₀' fun u => hJ _,
      hR'.degree i γ₁ (J'.comp γ₁) hγ₁' fun u => hJ' _]
    refine hw (J.comp γ₀) (J'.comp γ₁) (fun u => ?_) fun u => ?_
    · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
      exact ((hJ _).trans (by rw [hγ₀, hγ₁])).trans (hJ' _).symm
    · rw [ContinuousMap.comp_apply, show (J' (γ₁ u) : X.manifold.carrier) = F (γ u) from
        (hJ' _).trans (by rw [hγ₁]; rfl)]
      have hn := (γ u).2
      simp only [mem_compl_iff, mem_union, not_or, not_not] at hn
      rintro (⟨v, hv, e⟩ | hS)
      · exact hn.2.1.2 (hg.injOn_comp_toSphereThree (disjoint_right.1 hLK hv) hn.1 e ▸ hv)
      · exact disjoint_left.1 hdis ⟨_, ⟨hn.2.2, hn.1⟩, rfl⟩ hS
  · obtain ⟨μ', hμ', hμ''⟩ := hμ.exists_recast (K := L.toLink.image ∪ G.1.image) (hcurve i)
      subset_union_left (union_subset_union_right _ hsub)
    exact hR'.degree i μ' c' hμ'' fun u => (hc' u).trans (by rw [hμ'])

end ColouredTriple

end Canon

end
