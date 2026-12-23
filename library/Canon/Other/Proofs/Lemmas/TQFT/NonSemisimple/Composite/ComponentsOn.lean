import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Components

/-!
# Component decompositions on given pieces

When connected closed manifolds are carried onto the components of a closed decorated cobordism,
they hold graphs and classes that make them the pieces of a component decomposition.

## Main results

* `Canon.DecoratedCobordism.exists_isComponentDecomposition_of_pieces`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- Connected closed manifolds carried bijectively and preserving orientation onto a closed
decorated cobordism carry a component decomposition of it. -/
theorem exists_isComponentDecomposition_of_pieces
    (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) {n : ℕ}
    {A : Fin n → ClosedOrientedManifold 3} {e : ∀ i, (A i).carrier → C.Carrier}
    (hA : ∀ i, ConnectedSpace (A i).carrier)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e i))
    (ho : ∀ i, IsOrientationPreserving (A i).orientation C.bordism.orientation (e i))
    (hb : Bijective fun p : Σ i, (A i).carrier => e p.1 p.2) :
    ∃ (G : ∀ i, EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) (A i).carrier)
      (hG : ∀ i, (G i).numEnds = 0)
      (om : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      C.IsComponentDecomposition (fun i => ⟨A i, G i, hG i, om i⟩) e := by
  have hinj : ∀ i, Injective (e i) := fun i a b he =>
    eq_of_heq (Sigma.mk.inj (hb.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) he)).2
  have hcl : ∀ i, IsClopen (range (e i)) := fun i =>
    ⟨(isCompact_range (hd i).contMDiff.continuous).isClosed, (hd i).isOpen_range⟩
  have hcover : ∀ p, ∃ i, p ∈ range (e i) := fun p => by
    obtain ⟨⟨i, x⟩, hx⟩ := hb.2 p
    exact ⟨i, x, hx⟩
  have hpart : ∀ i, ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) (A i).carrier, G.numEnds = 0 ∧
      e i '' G.image = C.graph.image ∩ range (e i) ∧
      G.strandsAlong (collarModel 2) (e i) univ =
        C.graph.strandsAlong (collarModel 2) id (range (e i)) ∧
      G.couponsAlong (e i) = C.graph.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ range (e i)} := fun i => by
    obtain ⟨P, him, hs, hc⟩ := ClosedEmbeddedRibbonGraph.exists_strandsAlong_eq
      ⟨C.graph, C.numEnds_eq_zero⟩ (hcl i)
    obtain ⟨T, hn, -, hcar, hTs, hTc⟩ := EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn
      isOpen_univ (hinj i).injOn (fun x _ => hd i x) P.1
      (by rw [image_univ, him]; exact inter_subset_right)
    exact ⟨T, hn.trans P.2, hcar.image_eq.trans him, hTs.trans hs, hTc.trans hc⟩
  choose G hG him hs hc using hpart
  have hj : ∀ i, ∀ p ∉ (G i).image, e i p ∉ C.graph.image := fun i p hp hm => by
    obtain ⟨q, hq, he⟩ := (him i).symm.subset ⟨hm, p, rfl⟩
    exact hp (hinj i he ▸ hq)
  let j : ∀ i, C(↥(G i).imageᶜ, C.Complement) := fun i =>
    ⟨fun p => ⟨e i p, hj i p p.2⟩,
      ((hd i).contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨G, hG, fun i => (RelativeCohomologyOne.toHomologyHom C.omega).comp
    (singularHomologyMap 1 (j i)), hA, hd, ho, hb, ?_, ?_, ?_,
    fun i => ⟨j i, fun _ => rfl, fun _ => rfl⟩⟩
  · refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, hi⟩ := hcover p
      exact mem_iUnion.2 ⟨i, (him i).symm.subset ⟨hp, hi⟩⟩
    · exact (him i).subset.trans inter_subset_left
  · refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨c, rfl⟩ := hq
      obtain ⟨i, hi⟩ := hcover (C.graph.coupon c 0)
      exact mem_iUnion.2 ⟨i, (hc i).symm.subset
        ⟨⟨c, rfl⟩, fun p => (C.graph.coupon_apply_mem_iff (hcl i) c p.2).2 hi⟩⟩
    · exact (hc i).subset.trans inter_subset_left
  · refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨a, t, ht, -, rfl⟩ := hq
      obtain ⟨i, hi⟩ := hcover (C.graph.curve a t)
      exact mem_iUnion.2 ⟨i, (hs i).symm.subset ⟨a, t, ht, hi, rfl⟩⟩
    · refine (hs i).subset.trans ?_
      rintro q ⟨a, t, ht, -, rfl⟩
      exact ⟨a, t, ht, trivial, rfl⟩

end Canon.DecoratedCobordism

end
