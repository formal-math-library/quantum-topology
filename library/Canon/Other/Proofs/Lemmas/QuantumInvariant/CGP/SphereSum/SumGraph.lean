import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic

/-!
# The graph of a sum on the two exteriors

The squares of both triples lie in the capped balls or off their collars, so outside the ball of
either triple the points and the picture of the graph are those of the sum. A graph in space that
a map carries onto that of the sum is carried by a factor of the map onto that of the triple.

## Main results

* `Canon.ColouredTriple.IsSphereSum.coupon_subset₁`,
  `Canon.ColouredTriple.IsSphereSum.coupon_subset₂`
* `Canon.ColouredTriple.IsExteriorMap.apply_mem_image_iff`
* `Canon.ColouredTriple.IsExteriorMap.restrict_map_eq`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y Y₁ Y₂ : ColouredTriple r} {φ₁ : E3 → Y₁.manifold.carrier}
  {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- Where the charts agree in the collar, the point of the first exterior is outside the ball. -/
lemma IsBallChart.notMem_of_mem_collarShell {φ : E3 → Y.manifold.carrier} (h : Y.IsBallChart φ)
    {v : E3} (hv : v ∈ collarShell) : φ v ∉ φ '' closedBall 0 1 := fun ⟨u, hu, e⟩ => by
  rw [h.injective e] at hu
  linarith [mem_closedBall_zero_iff.1 hu, hv.1]

/-- A square of a graph that misses the image of the collar lies inside the ball or off the ball
of radius four. -/
private lemma coupon_subset {φ : E3 → Y.manifold.carrier} (hφ : Y.IsBallChart φ)
    (hcol : ∀ c ∈ (RibbonPicture.ofGraph Y.graph).coupons, ∀ p, c.1 p ∉ φ '' collarShell)
    {c} (hc : c ∈ (RibbonPicture.ofGraph Y.graph).coupons) :
    range c.1 ⊆ φ '' closedBall 0 1 ∨ Disjoint (range c.1) (φ '' ball 0 4) := by
  obtain ⟨k, rfl⟩ := hc
  set f : Icc (0 : ℝ × ℝ) 1 → Y.manifold.carrier := fun p => Y.graph.coupon k p
  have hf : Continuous f :=
    (Y.graph.smooth_coupon k).continuous.comp continuous_subtype_val
  have : PreconnectedSpace ↥(Icc (0 : ℝ × ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (by
      show IsPreconnected (Icc ((0 : ℝ), (0 : ℝ)) (1, 1))
      rw [← Icc_prod_Icc]
      exact isPreconnected_Icc.prod isPreconnected_Icc)
  have hA : IsClosed (f ⁻¹' (φ '' closedBall 0 1)) :=
    (((isCompact_closedBall (0 : E3) 1).image
      hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed).preimage hf
  have hB : IsClosed (f ⁻¹' (φ '' ball 0 4)ᶜ) :=
    ((hφ.isLocalDiffeomorph.isOpenMap _ isOpen_ball).isClosed_compl).preimage hf
  have hsub : (f ⁻¹' (φ '' ball 0 4)ᶜ) = (f ⁻¹' (φ '' closedBall 0 1))ᶜ := by
    ext p
    refine ⟨fun hp hm => hp (image_mono (closedBall_subset_ball (by norm_num)) hm),
      fun hp hm => ?_⟩
    obtain ⟨v, hv, e⟩ := hm
    refine hcol _ ⟨k, rfl⟩ p ⟨v, ⟨not_le.1 fun h1 => hp ⟨v, mem_closedBall_zero_iff.2 h1, e⟩,
      mem_ball_zero_iff.1 hv⟩, e⟩
  rcases isClopen_iff.1 ⟨hA, isClosed_compl_iff.1 (hsub ▸ hB)⟩ with h | h
  · refine .inr (disjoint_left.2 ?_)
    rintro _ ⟨p, rfl⟩ hm
    exact (hsub.ge (show p ∈ (f ⁻¹' (φ '' closedBall 0 1))ᶜ by rw [h]; exact notMem_empty p)) hm
  · exact .inl fun _ ⟨p, hp⟩ => hp ▸ (show p ∈ f ⁻¹' (φ '' closedBall 0 1) by rw [h]; trivial)

/-- A square of the first triple lies in the ball or off the ball of radius four. -/
theorem IsSphereSum.coupon_subset₁ (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) {c}
    (hc : c ∈ (RibbonPicture.ofGraph Y₁.graph).coupons) :
    range c.1 ⊆ φ₁ '' closedBall 0 1 ∨ Disjoint (range c.1) (φ₁ '' ball 0 4) := by
  refine coupon_subset h.chart₁ (fun c hc p hp => ?_) hc
  obtain ⟨P, hP, hPe⟩ := h.row
  have hm : c ∈ ((RibbonPicture.ofGraph Y₁.graph).restrict (φ₁ '' collarShell)).coupons :=
    ⟨hc, p, hp⟩
  rw [hPe] at hm
  obtain ⟨c', hc', -⟩ := hm
  exact eq_empty_iff_forall_notMem.1 hP.coupons c' hc'

/-- A square of the first triple that leaves the ball lies outside it. -/
theorem IsSphereSum.coupon_mem_compl₁ (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) :
    ∀ c ∈ (RibbonPicture.ofGraph Y₁.graph).coupons,
      (∃ p, c.1 p ∈ (φ₁ '' closedBall 0 1)ᶜ) → ∀ p, c.1 p ∈ (φ₁ '' closedBall 0 1)ᶜ :=
  fun _ hc ⟨q, hq⟩ p => (h.coupon_subset₁ hc).elim (fun hs => absurd (hs ⟨q, rfl⟩) hq)
    fun hd hm => disjoint_left.1 hd ⟨p, rfl⟩ (image_mono (closedBall_subset_ball (by norm_num)) hm)

/-- A square of the second triple lies in the ball or off the ball of radius four. -/
theorem IsSphereSum.coupon_subset₂ (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) {c}
    (hc : c ∈ (RibbonPicture.ofGraph Y₂.graph).coupons) :
    range c.1 ⊆ φ₂ '' closedBall 0 1 ∨ Disjoint (range c.1) (φ₂ '' ball 0 4) := by
  refine coupon_subset h.chart₂ (fun c hc p hp => ?_) hc
  obtain ⟨u, hu, hpu⟩ := hp
  have hu' := sphereTurn_mem_collarShell hu
  have hout : c.1 p ∈ (φ₂ '' closedBall 0 1)ᶜ := hpu ▸ h.chart₂.notMem_of_mem_collarShell hu
  have hX : ((e₂ ∘ c.1), c.2) ∈ ((RibbonPicture.ofGraph X.graph).restrict
      (e₂ '' (φ₂ '' closedBall 0 1)ᶜ)).coupons := by
    rw [← h.exterior₂.picture]
    exact ⟨c, ⟨hc, p, hout⟩, rfl⟩
  have hturn : e₂ (c.1 p) = e₁ (φ₁ (sphereTurn u)) := by
    rw [h.turn _ hu', sphereTurn_sphereTurn, hpu]
  have hX' : ((e₂ ∘ c.1), c.2) ∈ ((RibbonPicture.ofGraph X.graph).restrict
      (e₁ '' (φ₁ '' closedBall 0 1)ᶜ)).coupons :=
    ⟨hX.1, p, ⟨_, h.chart₁.notMem_of_mem_collarShell hu', hturn.symm⟩⟩
  rw [← h.exterior₁.picture] at hX'
  obtain ⟨c₁, ⟨hc₁, q, hq⟩, he⟩ := hX'
  have he' : e₁ (c₁.1 p) = e₁ (φ₁ (sphereTurn u)) :=
    (congrFun (congrArg Prod.fst he) p).trans hturn
  have hp₁ := h.injOn₁ (h.coupon_mem_compl₁ c₁ hc₁ ⟨q, hq⟩ p)
    (h.chart₁.notMem_of_mem_collarShell hu') he'
  rcases h.coupon_subset₁ hc₁ with hs | hd
  · exact hq (hs ⟨q, rfl⟩)
  · exact disjoint_left.1 hd ⟨p, rfl⟩ ⟨_, mem_ball_zero_iff.2 hu'.2, hp₁.symm⟩

/-- A square of the second triple that leaves the ball lies outside it. -/
theorem IsSphereSum.coupon_mem_compl₂ (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x) :
    ∀ c ∈ (RibbonPicture.ofGraph Y₂.graph).coupons,
      (∃ p, c.1 p ∈ (φ₂ '' closedBall 0 1)ᶜ) → ∀ p, c.1 p ∈ (φ₂ '' closedBall 0 1)ᶜ :=
  fun _ hc ⟨q, hq⟩ p => (h.coupon_subset₂ hc).elim (fun hs => absurd (hs ⟨q, rfl⟩) hq)
    fun hd hm => disjoint_left.1 hd ⟨p, rfl⟩ (image_mono (closedBall_subset_ball (by norm_num)) hm)

namespace IsExteriorMap

variable {B : Set Y.manifold.carrier} {e : Y.manifold.carrier → X.manifold.carrier}

/-- Outside the ball the map of an exterior carries the points of the graph onto those of the
graph, if no square straddles the ball. -/
theorem apply_mem_image_iff (h : IsExteriorMap X Y B e) (hinj : InjOn e Bᶜ)
    (hc : ∀ c ∈ (RibbonPicture.ofGraph Y.graph).coupons, (∃ p, c.1 p ∈ Bᶜ) → ∀ p, c.1 p ∈ Bᶜ)
    {y : Y.manifold.carrier} (hy : y ∉ B) : e y ∈ X.graph.image ↔ y ∈ Y.graph.image := by
  rw [← RibbonPicture.points_ofGraph, ← RibbonPicture.points_ofGraph]
  constructor
  · rintro (⟨d, hd, he⟩ | hm)
    · have hm : d ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).ribbons :=
        ⟨hd, ⟨y, hy, he.symm⟩⟩
      rw [← h.picture] at hm
      obtain ⟨d', ⟨hd', hB⟩, rfl⟩ := hm
      exact hinj hB hy he ▸ .inl ⟨d', hd', rfl⟩
    · obtain ⟨c, hcX, p, hp⟩ := mem_iUnion₂.1 hm
      have hm : c ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons :=
        ⟨hcX, p, hp ▸ ⟨y, hy, rfl⟩⟩
      rw [← h.picture] at hm
      obtain ⟨c', ⟨hc', hB⟩, rfl⟩ := hm
      exact hinj (hc c' hc' hB p) hy hp ▸ .inr (mem_iUnion₂.2 ⟨c', hc', p, rfl⟩)
  · rintro (⟨d, hd, rfl⟩ | hm)
    · obtain ⟨d', hd', he'⟩ : ∃ d' ∈ (((RibbonPicture.ofGraph Y.graph).restrict Bᶜ).map e :
          RibbonPicture _ _ (𝓡 3) X.manifold.carrier).ribbons,
          d'.framed.proj = e d.framed.proj := ⟨_, ⟨d, ⟨hd, hy⟩, rfl⟩, rfl⟩
      rw [h.picture] at hd'
      exact .inl ⟨d', hd'.1, he'⟩
    · obtain ⟨c, hcY, p, rfl⟩ := mem_iUnion₂.1 hm
      have hm : ((e ∘ c.1), c.2) ∈
          ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons := by
        rw [← h.picture]
        exact ⟨c, ⟨hcY, p, hy⟩, rfl⟩
      exact .inr (mem_iUnion₂.2 ⟨_, hm.1, p, rfl⟩)

/-- A graph in space carried onto the graph of the sum is, in the region that goes to an exterior,
carried by the factor of the map onto the graph of the triple there. -/
theorem restrict_map_eq (h : IsExteriorMap X Y B e) (hinj : InjOn e Bᶜ)
    (hc : ∀ c ∈ (RibbonPicture.ofGraph Y.graph).coupons, (∃ p, c.1 p ∈ Bᶜ) → ∀ p, c.1 p ∈ Bᶜ)
    {F : E3 → X.manifold.carrier} {F₀ : E3 → Y.manifold.carrier} {V W : Set E3}
    {G : SpaceRibbonGraph r} (hGV : G.1.image ⊆ V)
    (hG : (RibbonPicture.ofGraph G.1).map F = RibbonPicture.ofGraph X.graph)
    (hW : ∀ w ∈ V ∩ W, F₀ w ∉ B ∧ MDifferentiableAt (𝓡 3) (𝓡 3) F₀ w ∧ F =ᶠ[𝓝 w] e ∘ F₀)
    (hiff : ∀ w ∈ V, F w ∈ e '' Bᶜ → w ∈ W) :
    ((RibbonPicture.ofGraph G.1).restrict W).map F₀ =
      (RibbonPicture.ofGraph Y.graph).restrict Bᶜ := by
  set P := (RibbonPicture.ofGraph G.1).restrict W
  have hP : P.points ⊆ V ∩ W := by
    intro z hz
    refine ⟨hGV (RibbonPicture.points_ofGraph G.1 ▸ RibbonPicture.points_restrict_subset _ _ hz),
      ?_⟩
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · exact hd.2
    · obtain ⟨c, ⟨hcG, q, hq⟩, p, rfl⟩ := mem_iUnion₂.1 hz
      have hV : ∀ p, c.1 p ∈ V := fun p => hGV (RibbonPicture.points_ofGraph G.1 ▸
        .inr (mem_iUnion₂.2 ⟨c, hcG, p, rfl⟩))
      have hm : (F ∘ c.1, c.2) ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons := by
        rw [← hG]
        obtain ⟨h0, -, hev⟩ := hW _ ⟨hV q, hq⟩
        exact ⟨⟨c, hcG, rfl⟩, q, ⟨_, h0, hev.self_of_nhds.symm⟩⟩
      rw [← h.picture] at hm
      obtain ⟨c', ⟨hc', hB⟩, he⟩ := hm
      exact hiff _ (hV p) ⟨_, hc c' hc' hB p, congrFun (congrArg Prod.fst he) p⟩
  have hdir : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj :=
    fun d hd => RibbonPicture.direction_proj G.1 d hd.1
  have heq : (P.map F : RibbonPicture _ _ (𝓡 3) X.manifold.carrier) =
      (RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ) := by
    rw [← hG, RibbonPicture.restrict_map]
    refine congrArg _ (RibbonPicture.restrict_congr _ fun z hz => ?_)
    rw [RibbonPicture.points_ofGraph] at hz
    refine ⟨fun hzW => ?_, hiff z (hGV hz)⟩
    obtain ⟨h0, -, hev⟩ := hW z ⟨hGV hz, hzW⟩
    exact ⟨_, h0, hev.self_of_nhds.symm⟩
  rw [← RibbonPicture.map_map_of_eventuallyEq hdir (fun p hp => (hW p (hP hp)).2.2.symm)
      (fun p hp => (hW p (hP hp)).2.1)
      (fun p hp => (h.isLocalDiffeomorphAt _ (hW p (hP hp)).1).mdifferentiableAt (by simp)),
    ← h.picture] at heq
  refine RibbonPicture.eq_of_map_eq hinj (fun y hy =>
    (bijective_differential (h.isLocalDiffeomorphAt y hy) (by simp)).injective) ?_ ?_ ?_ ?_ heq
  · rw [RibbonPicture.points_map]
    rintro _ ⟨z, hz, rfl⟩
    exact (hW z (hP hz)).1
  · rintro z (⟨d, hd, rfl⟩ | hz)
    · exact hd.2
    · obtain ⟨c, ⟨hcY, hB⟩, p, rfl⟩ := mem_iUnion₂.1 hz
      exact hc c hcY hB p
  · rintro _ ⟨d, hd, rfl⟩
    exact congrArg F₀ (hdir d hd)
  · exact fun d hd => RibbonPicture.direction_proj Y.graph d hd.1

end IsExteriorMap

end Canon.ColouredTriple

end
