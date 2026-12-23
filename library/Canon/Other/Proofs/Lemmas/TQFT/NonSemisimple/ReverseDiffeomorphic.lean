import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism

/-!
# Diffeomorphic cobordisms read backwards

A diffeomorphism that carries a graph of arcs and loops onto another carries the graph read
backwards onto the other read backwards: the parameters and homotopies of the bands are read
backwards. So diffeomorphic cobordisms without coupons stay diffeomorphic when they are reversed.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.reverseEdges`;
* `Canon.DecoratedCobordism.IsDiffeomorphic.reverse`;
* `Canon.DecoratedCobordism.isDiffeomorphic_reverse_relabel`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A parameter of the interval conjugated by the reversal of the interval. -/
def IntervalReparam.flip (h : IntervalReparam) : IntervalReparam where
  toFun t := 1 - h.toFun (1 - t)
  smooth := contDiff_const.sub (h.smooth.comp (contDiff_const.sub contDiff_id))
  deriv_pos t := by
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact h.deriv_pos _
  map_zero := by simp [h.map_one]
  map_one := by simp [h.map_zero]
  surjective y := by
    obtain ⟨x, hx⟩ := h.surjective (1 - y)
    exact ⟨1 - x, by simp [hx]⟩

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N} {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

/-- What carries a graph without coupons carries it backwards. -/
theorem IsCarriedBy.reverseEdges (h : IsCarriedBy f T T') (hc : T.numCoupons = 0)
    (hc' : T'.numCoupons = 0) : IsCarriedBy f (T.reverseEdges hc) (T'.reverseEdges hc') := by
  obtain ⟨eL, eE, eC, hlc, hec, hlab, -, hloop, hedge⟩ := h
  have : IsEmpty (Fin T.numCoupons) := by rw [hc]; infer_instance
  have hneg : ∀ {v w : E'}, LinearIndependent ℝ ![v, w] → LinearIndependent ℝ ![-v, w] :=
    fun h ↦ LinearIndependent.pair_iff.2 fun a b hab ↦
      (LinearIndependent.pair_iff.1 h (-a) b (by rw [← hab, neg_smul, smul_neg])).imp_left
        neg_eq_zero.1
  refine ⟨eL, eE, eC, hlc, hec, hlab, fun c ↦ isEmptyElim c, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨g, F, ⟨h1, h2, h3, h4, h5⟩, hper⟩ := hloop i
    refine ⟨g.flip, fun q ↦ F (q.1, -q.2), ⟨fun t _ ↦ ?_, ?_, fun u hu t _ ↦ ⟨?_, ?_⟩,
      fun t _ ↦ ⟨(h4 (-t) trivial).1, ?_⟩, fun u _ t ht ↦ ht.elim⟩, fun u t ↦ ?_⟩
    · show f (T.loop i (-t)).proj = (T'.loop (eL i) (- -g.toFun (-t))).proj
      rw [neg_neg]
      exact h1 (-t) trivial
    · exact h2.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn
        fun q hq ↦ ⟨hq.1, trivial⟩
    · show (F (u, -t)).proj = (T'.loop (eL i) (- -g.toFun (-t))).proj
      rw [neg_neg]
      exact (h3 u hu (-t) trivial).1
    · have hv : (T'.reverseEdges hc').velocity (Sum.inl (eL i)) (g.flip.toFun t) =
          -T'.velocity (Sum.inl (eL i)) (g.toFun (-t)) := by
        show (mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.loop (eL i) (-u)).proj) univ (-g.toFun (-t))
            (1 : ℝ) : E') =
          -(mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.loop (eL i) u).proj) univ (g.toFun (-t)) (1 : ℝ) : E')
        rw [mfderivWithin_univ, mfderivWithin_univ]
        refine (T'.curveVelocity_loop_neg (eL i) (-g.toFun (-t))).trans ?_
        rw [neg_neg]
        rfl
      rw [hv]
      exact hneg (h3 u hu (-t) trivial).2
    · show (F (1, -t)).2 = (T'.loop (eL i) (- -g.toFun (-t))).2
      rw [neg_neg]
      exact (h4 (-t) trivial).2
    · show F (u, -(t + 1)) = F (u, -t)
      rw [← hper u (-(t + 1))]
      congr 2
      ring
  · obtain ⟨g, F, h1, h2, h3, h4, h5⟩ := hedge i
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, g.flip.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
      have hm := (strictMono_of_deriv_pos g.flip.deriv_pos).monotone
      exact ⟨g.flip.map_zero ▸ hm ht.1, g.flip.map_one ▸ hm ht.2⟩
    refine ⟨g.flip, fun q ↦ F (q.1, 1 - q.2), fun t ht ↦ ?_, ?_, fun u hu t ht ↦ ⟨?_, ?_⟩,
      fun t ht ↦ ⟨(h4 _ (mapsTo_one_sub ht)).1, ?_⟩, fun u hu t ht ↦ ?_⟩
    · show f (T.edge i (1 - t)).proj = (T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).proj
      rw [sub_sub_cancel]
      exact h1 _ (mapsTo_one_sub ht)
    · exact h2.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff.contMDiffOn
        fun q hq ↦ ⟨hq.1, mapsTo_one_sub hq.2⟩
    · show (F (u, 1 - t)).proj = (T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).proj
      rw [sub_sub_cancel]
      exact (h3 u hu _ (mapsTo_one_sub ht)).1
    · have hv : (T'.reverseEdges hc').velocity (Sum.inr (eE i)) (g.flip.toFun t) =
          -T'.velocity (Sum.inr (eE i)) (g.toFun (1 - t)) := by
        refine (T'.mfderivWithin_edge_one_sub (eE i) (hI t ht)).trans ?_
        show -(mfderivWithin 𝓘(ℝ) J (fun u ↦ (T'.edge (eE i) u).proj) (Icc 0 1)
          (1 - (1 - g.toFun (1 - t))) (1 : ℝ) : E') = _
        rw [sub_sub_cancel]
        rfl
      rw [hv]
      exact hneg (h3 u hu _ (mapsTo_one_sub ht)).2
    · show (F (1, 1 - t)).2 = (T'.edge (eE i) (1 - (1 - g.toFun (1 - t)))).2
      rw [sub_sub_cancel]
      exact (h4 _ (mapsTo_one_sub ht)).2
    · refine h5 u hu _ ?_
      rcases ht with rfl | rfl <;> simp

end EmbeddedRibbonGraph

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M N : DecoratedCobordism S T}

/-- Diffeomorphic cobordisms without coupons are diffeomorphic read backwards. -/
theorem IsDiffeomorphic.reverse (h : M.IsDiffeomorphic N) (hc : M.graph.numCoupons = 0)
    (hc' : N.graph.numCoupons = 0)
    (hM : ∀ x : M.Carrier, ¬ Disjoint (connectedComponent x) M.bordism.outBoundary)
    (hN : ∀ x : N.Carrier, ¬ Disjoint (connectedComponent x) N.bordism.outBoundary) :
    (M.reverse hc hM).IsDiffeomorphic (N.reverse hc' hN) := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, hfv, hm⟩ := h
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; infer_instance
  have : IsEmpty (Fin N.graph.numCoupons) := by rw [hc']; infer_instance
  let rM := M.reverseComplement (rev := M.graph.label) isEmptyElim isEmptyElim
  let rN := N.reverseComplement (rev := N.graph.label) isEmptyElim isEmptyElim
  let f' : C((M.reverse hc hM).Complement, (N.reverse hc' hN).Complement) :=
    ⟨fun p ↦ ⟨(f (rM p)).1, fun h ↦ (f (rM p)).2
        ((EmbeddedRibbonGraph.image_reverseWith N.graph.label isEmptyElim isEmptyElim).subset h)⟩,
      (continuous_subtype_val.comp (f.continuous.comp rM.continuous)).subtype_mk _⟩
  refine ⟨congrArg Neg.neg hw, φ, isOrientationPreserving_neg_neg_iff.2 hφ, hout, hin,
    hg.reverseEdges hc hc', f', fun p hp ↦ N.reverse_basePoints.superset
      (hf (show rM p ∈ _ from M.reverse_basePoints.subset hp)), fun p ↦ hfv _, ?_⟩
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_
    ((RelativeCohomologyOne.map_map rM _ f hf N.omega).symm.trans
      (congrArg (RelativeCohomologyOne.map rM _) hm)))
  exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext rfl) _ _ _

/-- Relabelling, reversing and relabelling back is reversing. -/
theorem isDiffeomorphic_reverse_relabel {U : DecoratedSurface r}
    (L : DecoratedSurface.Relabelling T U) (hc : M.graph.numCoupons = 0)
    (hM : ∀ x : M.Carrier, ¬ Disjoint (connectedComponent x) M.bordism.outBoundary)
    (hL : ∀ x : (M.relabel L).Carrier,
      ¬ Disjoint (connectedComponent x) (M.relabel L).bordism.outBoundary) :
    (M.reverse hc hM).IsDiffeomorphic (((M.relabel L).reverse hc hL).relabelIn L) := by
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; infer_instance
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x ↦ congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_apply x).symm, fun _ ↦ rfl,
    (M.graph.reverseWith M.graph.label isEmptyElim isEmptyElim).isCarriedBy_id,
    ContinuousMap.id _, fun _ hp ↦
      (precomp_basePoints ((M.relabel L).reverse hc hL).bordism L).superset
        ((M.relabel L).reverse_basePoints.superset
          ((postcomp_basePoints M.bordism L).superset (M.reverse_basePoints.subset hp))),
    fun _ ↦ rfl, ?_⟩
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_))
  exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext rfl) _ _ _

end DecoratedCobordism

end Canon

end
