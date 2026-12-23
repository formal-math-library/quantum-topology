import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# Exterior maps without balls

A bijective exterior map whose set of balls is empty is a diffeomorphism of triples.

## Main results

* `Canon.ColouredTriple.IsExteriorMap.isDiffeomorphic`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open Skein (RibbonPicture)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r}
  {g : Y.manifold.carrier → X.manifold.carrier}

/-- A bijective exterior map outside nothing is a diffeomorphism of triples. -/
theorem IsExteriorMap.isDiffeomorphic (h : IsExteriorMap X Y ∅ g) (hg : Bijective g) :
    Y.IsDiffeomorphic X := by
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun p =>
    h.isLocalDiffeomorphAt p (notMem_empty p)
  have himm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) g p) := fun p =>
    (bijective_differential (hl p) (by simp)).injective
  have hres : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
      (P : RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) (𝓡 3) W),
      P.restrict univ = P :=
    fun P => Prod.ext (Set.ext fun d => ⟨And.left, fun hd => ⟨hd, trivial⟩⟩) (Set.ext fun c =>
      ⟨And.left, fun hc => ⟨hc, ⟨0, left_mem_Icc.2 zero_le_one⟩, trivial⟩⟩)
  have hpic : ((RibbonPicture.ofGraph Y.graph).map g : RibbonPicture _ _ (𝓡 3) _) =
      RibbonPicture.ofGraph X.graph := by
    have h' := h.picture
    rwa [compl_empty, image_univ, hg.surjective.range_eq,
      hres, hres] at h'
  rw [← Y.graph.ofGraph_map hl.contMDiff hg.injective himm] at hpic
  refine ⟨hl.diffeomorphOfBijective hg, fun p => h.positive p (notMem_empty p), ?_, ?_⟩
  · refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq hl.contMDiff hg.injective himm ?_ ?_
    · refine Eq.trans (Y.graph.strandsAlong_map hl.contMDiff hg.injective himm
        (g := id) fun _ => mdifferentiableAt_id).symm ?_
      rw [EmbeddedRibbonGraph.strandsAlong_id_eq_ribbons,
        EmbeddedRibbonGraph.strandsAlong_id_eq_ribbons, hpic]
    · refine Eq.trans (b := (Y.graph.map hl.contMDiff hg.injective himm).couponsAlong id) rfl ?_
      rw [EmbeddedRibbonGraph.couponsAlong_id_eq_coupons,
        EmbeddedRibbonGraph.couponsAlong_id_eq_coupons, hpic]
  · obtain ⟨f, j, hf, hj, hω⟩ := h.omega
    let c : C(↥Y.graph.imageᶜ, ↥(Y.graph.image ∪ ∅)ᶜ) :=
      ⟨fun p => ⟨p.1, fun hp => hp.elim p.2 id⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨f.comp c, fun p => hf (c p), fun z => ?_⟩
    rw [singularHomologyMap_comp, hω, ← singularHomologyMap_comp,
      show j.comp c = ContinuousMap.id _ from ContinuousMap.ext fun p => Subtype.ext (hj (c p)),
      singularHomologyMap_id]

end Canon.ColouredTriple

end
