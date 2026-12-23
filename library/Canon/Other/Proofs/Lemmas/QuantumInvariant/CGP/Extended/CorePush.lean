import Canon.Other.Proofs.Lemmas.Manifold.Axis.PushFamily
import Canon.Other.Proofs.Lemmas.Manifold.CurveConnected
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPreimage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AuxiliaryKnot

/-!
# Cores pushed across a meridian of a strand

If the class of a triple is outside a given subgroup of `ℂ / 2ℤ` on the meridian of a strand, for
instance non-integral there, the new cores of a surgery are moved across that strand by an isotopy
of the manifold fixed at the point at infinity, after which every component of the link has its
degree outside the subgroup.

## Main results

* `Canon.ColouredTriple.exists_isReadBy_of_core_class`: new cores on which the class is outside a
  subgroup give degrees outside it.
* `Canon.ColouredTriple.IsReadBy.isPreconnected_compl_graph_pole`
* `Canon.ColouredTriple.IsReadBy.exists_isReadBy_of_meridian`
-/

noncomputable section

open Set Function Topology
open scoped Real Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
  {H : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}

/-- When the new cores and the point at infinity miss the graph and the value of the class on
every core is outside `H`, the triple is read with degrees outside `H`. -/
theorem exists_isReadBy_of_core_class (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ X.graph.image)
    (hpole : ψ SphereThree.northPole ∉ X.graph.image)
    (hclass : ∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) →
        X.omega (loopHomologyClass γ) ∉ H) :
    ∃ (G : SpaceRibbonGraph r) (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsReadBy L ψ G g ∧ ∀ i, g i ∉ H := by
  obtain ⟨G, g, hR⟩ := exists_isReadBy_of_notMem hg hcore hpole
  refine ⟨G, g, hR, fun i hi => ?_⟩
  obtain ⟨γ, hγ, -⟩ := hR.exists_coreLoop hg i
  exact hclass i γ hγ ((hR.degree_mem_iff hg i hγ).1 hi)

namespace IsReadBy

variable {G : SpaceRibbonGraph r} {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- The image of the point at infinity misses the graph. -/
theorem pole_notMem_graph (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) :
    ψ SphereThree.northPole ∉ X.graph.image := by
  rw [← hR.carried.image_eq]
  rintro ⟨x, hx, e⟩
  exact toSphereThree_ne_northPole x (hg.exterior_injective
    (fun ⟨y, hy, hye⟩ => disjoint_left.1 hR.disjoint hy (toSphereThree_injective hye ▸ hx))
    L.toLink.northPole_notMem_sphereImage e)

/-- The manifold less the graph and the image of the point at infinity is connected. -/
theorem isPreconnected_compl_graph_pole (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) :
    IsPreconnected (X.graph.image ∪ {ψ SphereThree.northPole})ᶜ := by
  have hA : IsPreconnected ((fun x => ψ (toSphereThree x)) '' (G.1.imageᶜ \ L.toLink.image)) := by
    refine (L.toLink.isPathConnected_sdiff_image G.1.isCompact_image.isClosed.isOpen_compl
      G.1.isPathConnected_compl_image).isConnected.isPreconnected.image _ fun x hx => ?_
    exact (hg.isLocalDiffeomorphAt_comp_toSphereThree hx.2).contMDiffAt.continuousAt
      |>.continuousWithinAt
  refine isPreconnected_of_subset_union_curves (n := 3) (by norm_num)
    (X.graph.isCompact_image.isClosed.union isClosed_singleton).isOpen_compl hA ?_
    (c := fun i t => σ i (t, 0)) (fun i t => ?_) fun y hy => ?_
  · rintro _ ⟨x, ⟨hxG, hxL⟩, rfl⟩ (h | h)
    · rw [← hR.carried.image_eq] at h
      obtain ⟨z, hz, e⟩ := h
      exact hxG (hg.injOn_comp_toSphereThree (disjoint_right.1 hR.disjoint hz) hxL e ▸ hz)
    · exact toSphereThree_ne_northPole x (hg.exterior_injective
        (fun hm => hxL (toSphereThree_injective.mem_set_image.1 hm))
        L.toLink.northPole_notMem_sphereImage h)
  · exact (((hg.solid_localDiffeomorph i (t, 0)).contMDiffAt).comp t
      ((contDiff_id.prodMk contDiff_const).contMDiff t)).of_le (by simp)
  · rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hqN : q ≠ SphereThree.northPole := fun e => hy (.inr (by rw [e]; rfl))
      refine .inl ⟨ofSphereThree q, ⟨fun hm => hy (.inl ?_), fun hm => hq ?_⟩,
        congrArg ψ (toSphereThree_ofSphereThree hqN)⟩
      · rw [← hR.carried.image_eq]
        exact ⟨_, hm, congrArg ψ (toSphereThree_ofSphereThree hqN)⟩
      · exact ⟨_, hm, toSphereThree_ofSphereThree hqN⟩
    · exact .inr (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- A meridian of the graph with a value outside `H` gives, after a move of the cores across it,
degrees outside `H` on the same link. -/
theorem exists_isReadBy_of_meridian (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    {φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hZ : ∀ x, φ x ∈ X.graph.image ↔ x 0 = 0 ∧ x 1 = 0) {μ : C(Circle, ↥X.graph.imageᶜ)}
    (hμ : ∀ w : Circle, (μ w : X.manifold.carrier) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (hμS : X.omega (loopHomologyClass μ) ∉ H) :
    ∃ (ψ' : SphereThree → X.manifold.carrier)
      (σ' : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G' : SpaceRibbonGraph r)
      (g' : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ' σ' ∧ X.IsReadBy L ψ' G' g' ∧
        ∀ i, g' i ∉ H := by
  have hp := hR.pole_notMem_graph hg
  obtain ⟨Φ, hΦ, hoff, hval⟩ := exists_push_curves X.graph.isCompact_image.isClosed
    isClosed_singleton (hR.isPreconnected_compl_graph_pole hg) hφ hinj hZ
    (fun h => hp (h ▸ (hZ 0).2 (by simp))) hμ X.omega H hμS
    (c := fun i t => σ i (t, 0))
    (fun i t => (hg.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
      ((contDiff_id.prodMk contDiff_const).contMDiff t))
    (fun i t => hg.solid_periodic i t 0) hg.core_eq_imp
    (fun i t => curveVelocity_core_ne_zero (hg.solid_localDiffeomorph i (t, 0)))
    fun i t h => h.elim (hR.core_notMem_graph hg i t) fun h =>
      hg.core_notMem i t ⟨_, L.toLink.northPole_notMem_sphereImage, (h : _ = _).symm⟩
  have hΦp : Φ (ψ SphereThree.northPole) = ψ SphereThree.northPole :=
    hΦ.apply_of_notMem fun h => h rfl
  obtain ⟨D, rfl⟩ := hΦ.exists_diffeomorph
  have hg' := hg.postcomp_diffeomorph D hΦ.isCompactlyIsotopicToId.isOrientationPreserving
  obtain ⟨G', g', hR', hg'I⟩ := exists_isReadBy_of_core_class hg'
    (fun i t h => hoff i t (.inl h)) (by rwa [comp_apply, hΦp]) hval
  exact ⟨_, _, G', g', hg', hR', hg'I⟩

end IsReadBy

end ColouredTriple

end Canon

end
