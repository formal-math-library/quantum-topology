import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic

/-!
# The picture in the collars of a sphere cut

In the collars of the two capped balls of a sphere cut the graph has no coupons, as the first
collar shows a row and the cut map matches it with the second. So a coupon lies in a ball or off
both, and the image of a part of the exterior has as picture the image of the picture of that part.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.coupon_notMem_ball`
* `Canon.DecoratedCobordism.IsSphereCut.apply_mem_image_iff`
* `Canon.DecoratedCobordism.IsSphereCut.picture_image`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- What the picture shows at a point is one framed point with the positive multiples of one
direction and one colour. -/
theorem exists_smul_direction_of_proj_eq (T : EmbeddedRibbonGraph κ Coupon I M)
    {d d' : Skein.RibbonPoint κ I M} (hd : d ∈ (RibbonPicture.ofGraph T).ribbons)
    (hd' : d' ∈ (RibbonPicture.ofGraph T).ribbons) (h : d.framed.proj = d'.framed.proj) :
    ∃ a : ℝ, 0 < a ∧
      d' = (d.framed, ⟨d.direction.proj, a • (d.direction.2 : E)⟩, d.colour) := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
  obtain ⟨e', t', ht', r', hr', rfl⟩ := hd'
  obtain ⟨rfl, hb, hv⟩ := T.band_velocity_eq_of_curve_eq ht ht' h
  refine ⟨r' / r, by positivity, Prod.ext hb (Prod.ext
    (Bundle.TotalSpace.ext (h.symm :) (heq_of_eq ?_)) rfl)⟩
  show r' • T.velocity e' t' = (r' / r) • r • T.velocity e' t
  rw [smul_smul, div_mul_cancel₀ _ hr.ne', hv]

end EmbeddedRibbonGraph

namespace DecoratedCobordism.IsSphereCut

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)

include h

/-- The collars lie outside the balls. -/
theorem collar_subset_compl : φ₁ '' collarShell ∪ φ₂ '' collarShell ⊆
    (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ := by
  have key : ∀ {φ ψ : E3 → M'.Carrier}, Injective φ →
      Disjoint (φ '' closedBall 0 4) (ψ '' closedBall 0 4) → ∀ v ∈ collarShell,
        φ v ∉ φ '' closedBall 0 1 ∪ ψ '' closedBall 0 1 := by
    rintro φ ψ hi hd v hv (⟨w, hw, e⟩ | hw)
    · rw [hi e] at hw
      linarith [mem_closedBall_zero_iff.1 hw, hv.1]
    · exact disjoint_left.1 hd ⟨v, mem_closedBall_zero_iff.2 hv.2.le, rfl⟩
        (image_mono (closedBall_subset_closedBall (by norm_num)) hw)
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact key h.chart₁.1.injective h.disjoint v hv
  · exact union_comm (φ₁ '' closedBall 0 1) _ ▸ key h.chart₂.1.injective h.disjoint.symm v hv

/-- Outside the balls the cut map carries the points of the graph onto those of the graph. -/
theorem apply_mem_image_iff {p : M'.Carrier}
    (hp : p ∉ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) :
    e p ∈ M.graph.image ↔ p ∈ M'.graph.image := by
  refine ⟨fun hm => by_contra fun hn => ?_, fun hm => ?_⟩
  · obtain ⟨f, -, -, -, hf, -⟩ := h.exterior.exists_class
    exact (f ⟨p, fun hc => hc.elim hn hp⟩).2 ((hf _).symm ▸ hm)
  · rw [← RibbonPicture.points_ofGraph, ← h.exterior.picture, RibbonPicture.points_map]
    refine ⟨p, ?_, rfl⟩
    rcases RibbonPicture.points_ofGraph M'.graph ▸ hm with ⟨d, hd, rfl⟩ | hu
    · exact .inl ⟨d, ⟨hd, hp⟩, rfl⟩
    · obtain ⟨c, hc', q, rfl⟩ := mem_iUnion₂.1 hu
      exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc', q, hp⟩, q, rfl⟩)

private theorem coupon_notMem_collar₁ {c} (hc : c ∈ (RibbonPicture.ofGraph M'.graph).coupons)
    (p) : c.1 p ∉ φ₁ '' collarShell := by
  rintro ⟨v, hv, hvp⟩
  obtain ⟨c', hc', rfl⟩ := (congrArg RibbonPicture.coupons h.ball₁).subset
    (show c ∈ ((RibbonPicture.ofGraph M'.graph).restrict (φ₁ '' closedBall 0 4)).coupons from
      ⟨hc, p, v, mem_closedBall_zero_iff.2 hv.2.le, hvp⟩)
  exact (congrArg (c' ∈ ·) h.cap.row.coupons).mp
    ⟨hc', p, h.chart₁.1.injective hvp ▸ hv⟩

/-- A point of the first collar on the graph lies on a strand. -/
private theorem exists_ribbon₁ {v : E3} (hv : v ∈ collarShell)
    (hm : φ₁ v ∈ M'.graph.image) :
    ∃ d ∈ (RibbonPicture.ofGraph M'.graph).ribbons, d.framed.proj = φ₁ v := by
  rcases RibbonPicture.points_ofGraph M'.graph ▸ hm with hd | hc
  · exact hd
  · obtain ⟨c, hc, q, hq⟩ := mem_iUnion₂.1 hc
    exact absurd ⟨v, hv, hq.symm⟩ (h.coupon_notMem_collar₁ hc q)

/-- A coupon meets neither collar. -/
theorem coupon_notMem_collar {c} (hc : c ∈ (RibbonPicture.ofGraph M'.graph).coupons) (p) :
    c.1 p ∉ φ₁ '' collarShell ∪ φ₂ '' collarShell := by
  rintro (hp | hp)
  · exact h.coupon_notMem_collar₁ hc p hp
  obtain ⟨k', hk'⟩ := hc
  -- near the point the image square lies on the strands, so in their finitely many ends
  have hC : ((e ∘ c.1), c.2) ∈ (RibbonPicture.ofGraph M.graph).coupons := by
    rw [← h.exterior.picture]
    exact ⟨c, ⟨⟨k', hk'⟩, p, h.collar_subset_compl (.inr hp)⟩, rfl⟩
  obtain ⟨k, hk⟩ := hC
  have hcoup : ∀ q : Icc (0 : ℝ × ℝ) 1, M.graph.coupon k q = e (c.1 q) := fun q =>
    congrFun (congrArg Prod.fst hk) q
  set W : Set (Icc (0 : ℝ × ℝ) 1) := c.1 ⁻¹' (φ₂ '' collarShell)
  have hcc : Continuous c.1 := by
    rw [← hk']
    exact (M'.graph.smooth_coupon k').continuous.comp continuous_subtype_val
  have hW : IsOpen W := (h.chart₂.1.isOpenMap _
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))).preimage hcc
  have : Nontrivial (Icc (0 : ℝ × ℝ) 1) :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ⟨1, right_mem_Icc.2 zero_le_one⟩, fun he =>
      zero_ne_one (congrArg Subtype.val he)⟩
  have : PreconnectedSpace (Icc (0 : ℝ × ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (by
      show IsPreconnected (Icc ((0 : ℝ), (0 : ℝ)) (1, 1))
      rw [← Icc_prod_Icc]
      exact isPreconnected_Icc.prod isPreconnected_Icc)
  have : ConnectedSpace (Icc (0 : ℝ × ℝ) 1) := { toNonempty := ⟨p⟩ }
  refine infinite_of_mem_nhds p (hW.mem_nhds hp) (Set.Finite.of_injOn (f := fun q => e (c.1 q))
    (t := range fun a : Fin M.graph.numEdges × Fin 2 =>
      (M.graph.edge a.1 ((a.2 : ℕ) : ℝ)).proj) ?_ ?_ (finite_range _))
  · rintro q ⟨v, hv, hvq⟩
    have hv' := sphereTurn_mem_collarShell hv
    have hev : e (φ₁ (sphereTurn v)) = e (c.1 q) := by
      rw [h.turn _ hv', sphereTurn_sphereTurn, hvq]
    have hcg : c.1 q ∈ M'.graph.image := RibbonPicture.points_ofGraph M'.graph ▸
      .inr (mem_iUnion₂.2 ⟨c, ⟨k', hk'⟩, q, rfl⟩)
    obtain ⟨d, hd, hdv⟩ := h.exists_ribbon₁ hv'
      ((h.apply_mem_image_iff (h.collar_subset_compl (.inl ⟨_, hv', rfl⟩))).1 (hev ▸
        (h.apply_mem_image_iff (h.collar_subset_compl (.inr ⟨v, hv, hvq⟩))).2 hcg))
    obtain ⟨a, s, hs, r, hr, hD⟩ : _ ∈ (RibbonPicture.ofGraph M.graph).ribbons :=
      (congrArg RibbonPicture.ribbons h.exterior.picture).subset
        ⟨d, ⟨hd, by rw [hdv]; exact h.collar_subset_compl (.inl ⟨_, hv', rfl⟩)⟩, rfl⟩
    have has : M.graph.curve a s = M.graph.coupon k q := by
      rw [hcoup, ← hev, ← hdv]
      exact (congrArg (fun D => D.1.proj) hD).symm
    rcases a with i | i
    · exact absurd ⟨q, q.2, has.symm⟩ (M.graph.loop_notMem_coupon i s k)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hio
      · exact ⟨(i, 0), (show _ = M.graph.curve (.inr i) 0 by
          simp [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]).trans (has.trans (hcoup q))⟩
      · exact ⟨(i, 1), (show _ = M.graph.curve (.inr i) 1 by
          simp [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band]).trans (has.trans (hcoup q))⟩
      · exact absurd ⟨q, q.2, has.symm⟩ (M.graph.edge_notMem_coupon i s hio k)
  · intro q _ q' _ hqq
    exact Subtype.ext (congrArg Prod.snd (M.graph.injOn_coupon (x₁ := (k, q.1)) (x₂ := (k, q'.1))
      q.2 q'.2 ((hcoup q).trans (hqq.trans (hcoup q').symm))))

/-- A coupon that leaves the balls lies outside them. -/
theorem coupon_notMem_ball {c} (hc : c ∈ (RibbonPicture.ofGraph M'.graph).coupons)
    (hp : ∃ p, c.1 p ∉ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) :
    ∀ q, c.1 q ∉ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) := by
  obtain ⟨p, hp⟩ := hp
  have hcc : Continuous c.1 := by
    obtain ⟨k, rfl⟩ := hc
    exact (M'.graph.smooth_coupon k).continuous.comp continuous_subtype_val
  have : PreconnectedSpace (Icc (0 : ℝ × ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (by
      show IsPreconnected (Icc ((0 : ℝ), (0 : ℝ)) (1, 1))
      rw [← Icc_prod_Icc]
      exact isPreconnected_Icc.prod isPreconnected_Icc)
  have hball : c.1 ⁻¹' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) =
      c.1 ⁻¹' (φ₁ '' ball 0 4 ∪ φ₂ '' ball 0 4) := by
    refine Subset.antisymm (preimage_mono (union_subset_union
      (image_mono (closedBall_subset_ball (by norm_num)))
      (image_mono (closedBall_subset_ball (by norm_num))))) ?_
    have key : ∀ (φ : E3 → M'.Carrier) q, c.1 q ∈ φ '' ball 0 4 →
        c.1 q ∈ φ '' closedBall 0 1 ∨ c.1 q ∈ φ '' collarShell := by
      rintro φ q ⟨v, hv, hvq⟩
      rcases le_or_gt ‖v‖ 1 with h1 | h1
      · exact .inl ⟨v, mem_closedBall_zero_iff.2 h1, hvq⟩
      · exact .inr ⟨v, ⟨h1, mem_ball_zero_iff.1 hv⟩, hvq⟩
    rintro q (hq | hq)
    · exact (key _ q hq).elim Or.inl fun hs => absurd (Or.inl hs) (h.coupon_notMem_collar hc q)
    · exact (key _ q hq).elim Or.inr fun hs => absurd (Or.inr hs) (h.coupon_notMem_collar hc q)
  have hclo : IsClopen (c.1 ⁻¹' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) :=
    ⟨h.exterior.isClosed.preimage hcc, hball ▸
    (((h.chart₁.1.isOpenMap _ isOpen_ball).union
      (h.chart₂.1.isOpenMap _ isOpen_ball)).preimage hcc)⟩
  rcases isClopen_iff.1 hclo with he | he
  · exact fun q => eq_empty_iff_forall_notMem.1 he q
  · exact absurd (he.ge (mem_univ p)) hp

/-- The image of a part of the exterior has as picture the image of the picture of the part. -/
theorem picture_image {U : Set M'.Carrier}
    (hU : U ⊆ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ) :
    (((RibbonPicture.ofGraph M'.graph).restrict U).map e :
      RibbonPicture _ _ (collarModel 2) M.Carrier) =
        (RibbonPicture.ofGraph M.graph).restrict (e '' U) := by
  refine Prod.ext (Set.ext fun D => ⟨?_, ?_⟩) (Set.ext fun C => ⟨?_, ?_⟩)
  · rintro ⟨d, ⟨hd, hdU⟩, rfl⟩
    exact ⟨(congrArg RibbonPicture.ribbons h.exterior.picture).subset ⟨d, ⟨hd, hU hdU⟩, rfl⟩,
      d.framed.proj, hdU, rfl⟩
  · rintro ⟨hD, u, hu, hDu⟩
    obtain ⟨d, ⟨hd, hdB⟩, rfl⟩ :=
      (congrArg RibbonPicture.ribbons h.exterior.picture).symm.subset hD
    -- the point of the part lies on a strand as well
    have hug : u ∈ M'.graph.image := by
      rw [← h.apply_mem_image_iff (hU hu), hDu]
      exact (h.apply_mem_image_iff hdB).2 (RibbonPicture.points_ofGraph M'.graph ▸
        .inl ⟨d, hd, rfl⟩)
    obtain ⟨d', hd', hdu⟩ : ∃ d' ∈ (RibbonPicture.ofGraph M'.graph).ribbons,
        d'.framed.proj = u := by
      rcases RibbonPicture.points_ofGraph M'.graph ▸ hug with hr | hu'
      · exact hr
      obtain ⟨c, hc', q, rfl⟩ := mem_iUnion₂.1 hu'
      rcases h.eq_iff _ (hU hu) _ hdB hDu with hq | ⟨v, hv, ⟨hq, -⟩ | ⟨-, hq⟩⟩
      · exact ⟨d, hd, hq.symm⟩
      · exact absurd (.inl ⟨v, hv, hq.symm⟩) (h.coupon_notMem_collar hc' q)
      · exact absurd (.inr ⟨_, sphereTurn_mem_collarShell hv, hq.symm⟩)
          (h.coupon_notMem_collar hc' q)
    obtain ⟨a, ha, hDa⟩ := M.graph.exists_smul_direction_of_proj_eq
      ((congrArg RibbonPicture.ribbons h.exterior.picture).subset
        ⟨d', ⟨hd', show d'.framed.proj ∈ _ by
          rw [hdu]; exact hU hu⟩, rfl⟩) hD
      (show e d'.framed.proj = _ by rw [hdu]; exact hDu)
    refine ⟨_, ⟨M'.graph.smul_direction_mem hd' ha, show d'.framed.proj ∈ U by rwa [hdu]⟩, ?_⟩
    rw [hDa]
    exact Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (map_smul _ _ _))) rfl)
  · rintro ⟨c, ⟨hc, q, hq⟩, rfl⟩
    exact ⟨(congrArg RibbonPicture.coupons h.exterior.picture).subset
      ⟨c, ⟨hc, q, hU hq⟩, rfl⟩, q, c.1 q, hq, rfl⟩
  · rintro ⟨hC, q, u, hu, hq⟩
    obtain ⟨c, ⟨hc, hcB⟩, rfl⟩ :=
      (congrArg RibbonPicture.coupons h.exterior.picture).symm.subset hC
    refine ⟨c, ⟨hc, q, ?_⟩, rfl⟩
    rcases h.eq_iff _ (hU hu) _ (h.coupon_notMem_ball hc hcB q) hq with he | ⟨v, hv, h' | h'⟩
    · exact he ▸ hu
    · exact absurd (.inr ⟨_, sphereTurn_mem_collarShell hv, h'.2.symm⟩)
        (h.coupon_notMem_collar hc q)
    · exact absurd (.inl ⟨v, hv, h'.1.symm⟩) (h.coupon_notMem_collar hc q)

end DecoratedCobordism.IsSphereCut

end Canon

end
