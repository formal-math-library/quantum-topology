import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# Graphs pulled back along surgeries

A graph in a surgered manifold that misses the new cores and the point at infinity comes from a
graph in space off the link. The degrees of the link it is read with exist and are unique, as all
meridians of a component have one class.

## Main results

* `Canon.ColouredTriple.exists_isReadBy`, `Canon.ColouredTriple.IsReadBy.degree_unique`
* `Canon.SpaceRibbonGraph.exists_pullback`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace ColouredTriple

variable {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}

/-- The exterior map takes the complement of the link and the graph off the graph of the triple. -/
lemma exists_exteriorMap (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hd : Disjoint L.toLink.image G.1.image)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 X.graph) :
    ∃ j : C(↥(L.toLink.image ∪ G.1.image)ᶜ, ↥X.graph.imageᶜ),
      ∀ p, (j p : X.manifold.carrier) = ψ (toSphereThree p) := by
  have hL : ∀ p : ↥(L.toLink.image ∪ G.1.image)ᶜ, (p : EuclideanSpace ℝ (Fin 3)) ∈
      (L.toLink.image)ᶜ := fun p h => p.2 (.inl h)
  have hm : ∀ p : ↥(L.toLink.image ∪ G.1.image)ᶜ,
      ψ (toSphereThree p) ∉ X.graph.image := fun p h => by
    rw [← hc.image_eq] at h
    obtain ⟨x, hx, e⟩ := h
    exact p.2 (.inr (hg.injOn_comp_toSphereThree (disjoint_right.1 hd hx) (hL p) e ▸ hx))
  refine ⟨⟨fun p => ⟨ψ (toSphereThree p), hm p⟩, Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun p => ?_) _⟩, fun p => rfl⟩
  exact ((hg.isLocalDiffeomorphAt_comp_toSphereThree (hL p)).contMDiffAt.continuousAt).comp
    continuous_subtype_val.continuousAt

/-- A graph off the link that the exterior map carries onto that of the triple is read with some
degrees. -/
theorem exists_isReadBy (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hd : Disjoint L.toLink.image G.1.image)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 X.graph) :
    ∃ g, X.IsReadBy L ψ G g := by
  obtain ⟨j, hj⟩ := exists_exteriorMap hg hd hc
  have hG : IsClosed G.1.image := G.1.isCompact_image.isClosed
  choose γ₀ hγ₀ using hg.tubes.exists_isMeridianLoop_union hG hd
  refine ⟨fun i => X.omega (singularHomologyMap 1 j (loopHomologyClass (γ₀ i))), hd, hc,
    fun i γ γ' hγ hγ' => ?_⟩
  show X.omega (singularHomologyMap 1 j (loopHomologyClass (γ₀ i))) = _
  rw [← hg.tubes.loopHomologyClass_eq hG hd hγ (hγ₀ i), singularHomologyMap_loopHomologyClass]
  congr 2
  ext w
  exact ((hj _).trans (hγ' w).symm)

/-- The degrees with which a graph is read are unique. -/
theorem IsReadBy.degree_unique (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    {g g' : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : X.IsReadBy L ψ G g) (h' : X.IsReadBy L ψ G g') : g = g' := funext fun i => by
  obtain ⟨j, hj⟩ := exists_exteriorMap hg h.disjoint h.carried
  obtain ⟨γ, hγ⟩ :=
    hg.tubes.exists_isMeridianLoop_union G.1.isCompact_image.isClosed h.disjoint i
  exact (h.degree i γ (j.comp γ) hγ fun w => hj _).trans
    (h'.degree i γ (j.comp γ) hγ fun w => hj _).symm

/-- A triple whose graph misses the new cores and the point at infinity is read from space. -/
theorem exists_isReadBy_of_notMem (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image) :
    ∃ (G : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsReadBy L ψ G g := by
  obtain ⟨G, hd, hc⟩ := hg.exists_isCarriedBy X.graph X.isClosed hcore hpole
  exact ⟨G, exists_isReadBy hg hd hc⟩

end ColouredTriple

namespace SpaceRibbonGraph

/-- A graph that misses the new cores and the point at infinity pulls back off the link. -/
theorem exists_pullback (P : SphereSurgery) (G' : SpaceRibbonGraph r)
    (hcore : ∀ i t, P.core i (t, 0) ∉ toSphereThree '' G'.1.image)
    (hpole : P.glue SphereThree.northPole ∉ toSphereThree '' G'.1.image) :
    ∃ G : SpaceRibbonGraph r, Disjoint P.link.toLink.image G.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G.1 G'.inSphere := by
  have himg : G'.inSphere.image = toSphereThree '' G'.1.image := G'.1.image_map _ _ _
  exact P.gluing.exists_isCarriedBy G'.inSphere G'.2 (by rwa [himg]) (by rwa [himg])

end SpaceRibbonGraph

end Canon

end
