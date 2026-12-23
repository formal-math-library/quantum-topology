import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BrokenStrand
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue

/-!
# The graph of a modification

A strand through the box of a modification is replaced inside the box by two coupons and their
legs: outside the box the graph is the old one, inside it is what the diagram of the coupons draws.

## Main results

* `Canon.ColouredTriple.IsBoxStrand.ribbons_iff_near`
* `Canon.ColouredTriple.IsModificationBox.exists_graph`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function Canon.Skein Canon.ModifiedStrand
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {P : UnrolledWeightModule r}
  {φ : E3 → X.manifold.carrier}

/-- A decorated point of space moved by a map. -/
private def moved {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] (ψ : E3 → N)
    (d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) :
    RibbonPoint (UnrolledWeightModule r) (𝓡 3) N :=
  (tangentMap (𝓡 3) (𝓡 3) ψ d.framed, tangentMap (𝓡 3) (𝓡 3) ψ d.direction, d.colour)

/-- The two coupons drawn by the diagram of a modification. -/
private lemma drawnCoupons_modificationDiagram {V W : UnrolledWeightModule r}
    (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]) :
    (modificationDiagram f g).drawnCoupons = range fun k : Fin 2 =>
      (labels f g k, fun p : Icc (0 : ℝ × ℝ) 1 =>
        SlicedTangle.couponBox ((k : ℕ) : ℝ) 0 p) := by
  ext ⟨l, C⟩
  constructor
  · rintro ⟨k, x, hx, hgen, hC⟩
    obtain ⟨s, t, bx⟩ := l
    simp only at hgen
    rcases k with _ | _ | k
    · cases hx; cases hgen
      exact ⟨0, Prod.ext rfl (funext fun p => (hC p).trans (by simp) |>.symm)⟩
    · cases hx; cases hgen
      exact ⟨1, Prod.ext rfl (funext fun p => (hC p).trans (by simp) |>.symm)⟩
    · cases hx
  · rintro ⟨k, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
    fin_cases k
    · exact ⟨0, _, rfl, rfl, fun p => by simp⟩
    · exact ⟨1, _, rfl, rfl, fun p => by simp⟩

variable {e : X.graph.Strand} {a b η : ℝ} {c w : ℝ → E3}
  (hb : X.IsBoxStrand P (boxCoordinates φ) e a b η c w)
include hb

/-- The curve of the strand in the box, with what it carries, is what the graph carries near the
box. -/
theorem IsBoxStrand.ribbons_iff_near
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) X.manifold.carrier}
    (hd : d.framed.proj ∈ boxCoordinates φ '' boxNear η) :
    d ∈ (RibbonPicture.ofGraph X.graph).ribbons ↔
      d ∈ moved (boxCoordinates φ) '' curveRibbons P c w a b := by
  set ψ := boxCoordinates φ
  have heq : ∀ t ∈ Icc a b, ∀ ρ : ℝ,
      ((X.graph.band e t, ⟨X.graph.curve e t, ρ • X.graph.velocity e t⟩, X.graph.strandColour e) :
        RibbonPoint (UnrolledWeightModule r) (𝓡 3) X.manifold.carrier) =
      moved ψ (⟨c t, w t⟩, ⟨c t, ρ • deriv c t⟩, P) := fun t ht ρ => by
    refine Prod.ext (Bundle.TotalSpace.ext (hb.curve_eq t ht) (heq_of_eq (hb.band_eq t ht).symm))
      (Prod.ext (Bundle.TotalSpace.ext (hb.curve_eq t ht) (heq_of_eq ?_)) hb.colour)
    exact ((map_smul (differential (𝓡 3) (𝓡 3) ψ (c t)) ρ (deriv c t)).trans
      (congrArg (ρ • ·) (hb.velocity_eq t ht))).symm
  constructor
  · rintro ⟨e', t', ht', ρ, hρ, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hd
    obtain ⟨t, ht, rfl⟩ := hb.alone x hx
      (.inl (mem_iUnion.2 ⟨e', t', ht', hxe.symm⟩) : ψ x ∈ X.graph.image)
    have ht₁ := Ioo_subset_Icc_self ht
    have hct : X.graph.curve e t = X.graph.curve e' t' :=
      (hb.curve_eq t ht₁).trans hxe
    obtain ⟨rfl, hband, hvel⟩ := X.graph.band_velocity_eq_of_curve_eq
      (interior_subset (hb.mem_interior t ht₁)) ht' hct
    refine ⟨_, ⟨t, ht₁, ρ, hρ, rfl⟩, (heq t ht₁ ρ).symm.trans ?_⟩
    rw [hband, hct, hvel]
  · rintro ⟨_, ⟨t, ht, ρ, hρ, rfl⟩, rfl⟩
    exact ⟨e, t, interior_subset (hb.mem_interior t ht), ρ, hρ, (heq t ht ρ).symm⟩

namespace IsModificationBox

variable (h : X.IsModificationBox P φ) {V W : UnrolledWeightModule r}
  (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
  (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)])

include h

/-- The strand in the box broken by two coupons. -/
theorem exists_graph :
    ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier,
      G.numEnds = 0 ∧
      G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
        placeStrand φ '' (modificationDiagram f g).drawnStrands ∧
      G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
        X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ ∧
      G.couponsAlong id = X.graph.couponsAlong id ∪
        (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram f g).drawnCoupons := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  have hψd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) ψ x) := fun x =>
    (bijective_differential (hψ x) (by simp : (∞ : ℕ∞ω) ≠ 0)).injective
  have hη := hb.eta_pos
  -- the framed curve in space
  have hind : ∀ t ∈ Icc a b, LinearIndependent ℝ ![deriv c t, w t] := fun t ht => by
    have h2 : LinearIndependent ℝ (M := E3) ![X.graph.velocity e t, (X.graph.band e t).2] := by
      have hI := hb.mem_interior t ht
      rcases e with i | i
      · show LinearIndependent ℝ (M := E3) ![mfderivWithin 𝓘(ℝ) (𝓡 3)
          (fun u => (X.graph.loop i u).proj) univ t (1 : ℝ), _]
        rw [mfderivWithin_univ]
        exact X.graph.isFramedLinkBand.independent i t
      · exact X.graph.independent_edge i t (interior_subset hI)
    rw [← hb.velocity_eq t ht, ← hb.band_eq t ht] at h2
    rw [LinearIndependent.pair_iff] at h2 ⊢
    exact fun x y he => h2 x y (by
      rw [← map_smul (differential (𝓡 3) (𝓡 3) ψ (c t)), ← map_smul, ← map_add, he, map_zero])
  obtain ⟨T, hT0, hTη, hTk, hTf⟩ := exists_brokenStrand (Coupon := CouponColour _) f g hb.lt hη
    hb.smooth hb.rising hb.near hb.below hb.above hb.straight hind
  set S := T.map hψ.contMDiff hψi hψd
  have hS : (RibbonPicture.ofGraph S) = (RibbonPicture.ofGraph T).map ψ :=
    T.ofGraph_map hψ.contMDiff hψi hψd
  have hSr : ∀ {d}, d ∈ (RibbonPicture.ofGraph S).ribbons ↔
      d ∈ moved ψ '' (RibbonPicture.ofGraph T).ribbons := by
    intro d
    rw [hS]
    rfl
  have hSnear : ∀ {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) X.manifold.carrier},
      d.framed.proj ∈ ψ '' (boxNear η \ boxNear 0) →
      (d ∈ (RibbonPicture.ofGraph S).ribbons ↔
        d ∈ (RibbonPicture.ofGraph X.graph).ribbons) := by
    rintro d ⟨x, ⟨hx, hx0⟩, hxe⟩
    rw [hb.ribbons_iff_near ⟨x, hx, hxe⟩, hSr]
    constructor <;> rintro ⟨d₀, hd₀, rfl⟩ <;> refine ⟨d₀, ?_, rfl⟩ <;>
      have hp : d₀.framed.proj = x := (hψi hxe).symm <;> subst hp
    exacts [(hTη d₀ hx hx0).1 hd₀, (hTη d₀ hx hx0).2 hd₀]
  -- the region of the change
  set O : Set E3 := {x | x 0 ∈ Ioo (-(η / 2)) (3 + η / 2) ∧
    x 1 ∈ Ioo (-1 - η / 2) (1 + η / 2) ∧ x 2 ∈ Ioo (1 - η / 2) (3 + η / 2)}
  have hp : ∀ i, Continuous fun x : E3 => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hO : IsOpen O := (isOpen_Ioo.preimage (hp 0)).inter
    ((isOpen_Ioo.preimage (hp 1)).inter (isOpen_Ioo.preimage (hp 2)))
  set U := ψ '' O
  have hU : IsOpen U := hψ.isOpenMap O hO
  have h0O : boxNear 0 ⊆ O := fun x hx => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hOη : O ⊆ boxNear η := fun x hx => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hhalf : boxNear (η / 2) ⊆ boxNear η := fun x hx => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hclos : closure U ⊆ ψ '' boxNear (η / 2) := by
    refine closure_minimal (image_mono fun x hx => ⟨Ioo_subset_Icc_self hx.1,
      Ioo_subset_Icc_self hx.2.1, Ioo_subset_Icc_self hx.2.2⟩)
      ((IsCompact.image ?_ hψ.contMDiff.continuous).isClosed)
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage (hp 0)).inter
      ((isClosed_Icc.preimage (hp 1)).inter (isClosed_Icc.preimage (hp 2)))) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 7)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    obtain ⟨⟨p, p'⟩, ⟨q, q'⟩, s, s'⟩ := hx
    have := hb.eta_le
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith
  -- where the curve crosses its boundary
  obtain ⟨S₀, hS₀, habS, hc, -⟩ := hb.smooth
  have hzc : ContinuousOn (fun t => c t 2) (Icc a b) :=
    (hp 2).comp_continuousOn (hc.continuousOn.mono habS)
  have hmono : StrictMonoOn (fun t => c t 2) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hzc fun t ht => ?_
    have hd : HasDerivAt (fun u => c u 2) (deriv c t 2) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        ((hc.contDiffAt (hS₀.mem_nhds (habS (interior_subset ht)))).differentiableAt
          (by simp)).hasDerivAt
    rw [hd.deriv]
    exact hb.rising t (interior_subset ht)
  obtain ⟨u₁, hu₁, hu₁e⟩ := intermediate_value_Icc hb.lt.le hzc
    (show (1 - η / 2) ∈ Icc (c a 2) (c b 2) from
      ⟨by linarith [hb.below], by linarith [hb.above]⟩)
  obtain ⟨u₂, hu₂, hu₂e⟩ := intermediate_value_Icc hb.lt.le hzc
    (show (3 + η / 2) ∈ Icc (c a 2) (c b 2) from
      ⟨by linarith [hb.below], by linarith [hb.above]⟩)
  simp only at hu₁e hu₂e
  classical
  set X₁ : Finset X.manifold.carrier := {ψ (c u₁), ψ (c u₂)}
  have hcross : ∀ t ∈ Icc a b, c t ∈ boxNear (η / 2) → ψ (c t) ∈ U ∪ X₁ := fun t ht hm => by
    obtain ⟨-, -, hz1, hz2⟩ := hm
    rcases hz1.eq_or_lt with e1 | e1
    · exact .inr (by simp [X₁, hmono.injOn ht hu₁ (by simp only; linarith)])
    rcases hz2.eq_or_lt with e2 | e2
    · exact .inr (by simp [X₁, hmono.injOn ht hu₂ (by simp only; linarith)])
    obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hb.near t ht
    exact .inl ⟨_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, e1, e2⟩, rfl⟩
  have hX₁ : ∀ y ∈ X₁, ∃ x ∈ boxNear (η / 2),
      (x 2 = 1 - η / 2 ∨ x 2 = 3 + η / 2) ∧ y = ψ x := by
    intro y hy
    simp only [X₁, Finset.mem_insert, Finset.mem_singleton] at hy
    obtain ⟨u, hu, hue, rfl⟩ : ∃ u ∈ Icc a b,
        (c u 2 = 1 - η / 2 ∨ c u 2 = 3 + η / 2) ∧ y = ψ (c u) := by
      rcases hy with rfl | rfl
      exacts [⟨u₁, hu₁, .inl hu₁e, rfl⟩, ⟨u₂, hu₂, .inr hu₂e, rfl⟩]
    obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hb.near u hu
    refine ⟨c u, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩, hue, rfl⟩
    rcases hue with e' | e' <;> constructor <;> linarith
  have hUη : ∀ y ∈ U ∪ X₁, y ∈ ψ '' boxNear η := by
    rintro y (⟨x, hx, rfl⟩ | hy)
    · exact ⟨x, hOη hx, rfl⟩
    · obtain ⟨x, hx, -, rfl⟩ := hX₁ y hy
      exact ⟨x, hhalf hx, rfl⟩
  have hXoff : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, X.graph.coupon k p ∉ U ∪ X₁ := fun k p hp hmem => by
    obtain ⟨x, hx, hxe⟩ := hUη _ hmem
    have hk : X.graph.coupon k p ∈ X.graph.coupon k '' Icc 0 1 := ⟨p, hp, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hb.alone x hx (.inr (mem_iUnion.2 ⟨k, hxe ▸ hk⟩))
    have ht₁ := Ioo_subset_Icc_self ht
    rw [← hxe, ← hb.curve_eq t ht₁] at hk
    have hI := hb.mem_interior t ht₁
    rcases e with i | i
    · exact X.graph.loop_notMem_coupon i t k hk
    · exact X.graph.edge_notMem_coupon i t (by simpa [EmbeddedRibbonGraph.domain] using hI) k hk
  have hScoupon : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon k p ∈ U := fun k p hp => by
    obtain ⟨j, hj⟩ := hTk.subset ⟨k, rfl⟩
    refine ⟨_, h0O ?_, rfl⟩
    have hj' : box j p = T.coupon k p := congrFun (congrArg Prod.fst hj) ⟨p, hp⟩
    rw [← hj']
    obtain ⟨⟨hx, hx'⟩, hz⟩ := box_mem (c := j) hp
    refine ⟨⟨by linarith, by linarith⟩, by simp [box, SlicedTangle.couponBox], ?_⟩
    fin_cases j <;> simp at hz ⊢ <;> constructor <;> linarith [hz.1, hz.2]
  obtain ⟨⟨G, hG0⟩, hG⟩ := RibbonPicture.exists_glue ⟨X.graph, X.isClosed⟩ S hU X₁
    (disjoint_left.2 fun y hy hyU => by
      obtain ⟨x, -, hx, rfl⟩ := hX₁ y hy
      obtain ⟨x', hx', hxe⟩ := hyU
      rw [hψi hxe] at hx'
      rcases hx with e' | e' <;> linarith [hx'.2.2.1, hx'.2.2.2])
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hclos (closure_mono inter_subset_right hy.1)
      obtain ⟨d, hd, hde⟩ := hy.2
      obtain ⟨e', t', ht', ρ, hρ, rfl⟩ := hd
      obtain ⟨t, ht, rfl⟩ := hb.alone x (hhalf hx)
        (.inl (mem_iUnion.2 ⟨e', t', ht', hde⟩))
      exact hcross t (Ioo_subset_Icc_self ht) hx)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hclos (closure_mono inter_subset_right hy.1)
      obtain ⟨d, hd, hde⟩ := hy.2
      obtain ⟨d₀, hd₀, rfl⟩ := hSr.1 hd
      have hp₀ : d₀.framed.proj = x := hψi hde
      by_cases hx0 : x ∈ boxNear 0
      · exact .inl ⟨x, h0O hx0, rfl⟩
      obtain ⟨t, ht, ρ, -, rfl⟩ :=
        (hTη d₀ (hp₀ ▸ hhalf hx) (hp₀ ▸ hx0)).1 hd₀
      subst hp₀
      exact hcross t ht hx)
    (fun k => .inr (hXoff k))
    (fun k => .inl (hScoupon k))
    (fun i j k hk hmem => by
      obtain ⟨x, hx, hxe⟩ := hUη _ hmem
      exact hTf i j k hk (hψi hxe ▸ hx))
    (fun y hy => by
      obtain ⟨x, hx, hz, rfl⟩ := hX₁ y hy
      set Z : Set E3 := {x | x 0 ∈ Ioo (-η) (3 + η) ∧ x 1 ∈ Ioo (-1 - η) (1 + η) ∧
        x 2 ∈ Ioo (1 - η) 1 ∪ Ioo 3 (3 + η)}
      have hZ : IsOpen Z := (isOpen_Ioo.preimage (hp 0)).inter ((isOpen_Ioo.preimage (hp 1)).inter
        ((isOpen_Ioo.union isOpen_Ioo).preimage (hp 2)))
      refine ⟨ψ '' Z, hψ.isOpenMap Z hZ, ⟨x, ?_, rfl⟩, fun d hd => ?_⟩
      · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hx
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
        rcases hz with e' | e'
        · exact .inl ⟨by linarith, by linarith⟩
        · exact .inr ⟨by linarith, by linarith⟩
      · obtain ⟨x', ⟨h1, h2, h3⟩, hd'⟩ := hd
        refine (hSnear ⟨x', ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, ?_⟩, ?_⟩, hd'⟩).symm
        · rcases h3 with h3 | h3 <;> constructor <;> linarith [h3.1, h3.2]
        · intro h0
          obtain ⟨-, -, h5, h6⟩ := h0
          rcases h3 with h3 | h3 <;> linarith [h3.1, h3.2])
  -- what it covers
  have hGr : ∀ {d}, d ∈ (RibbonPicture.ofGraph G).ribbons ↔
      (d ∈ (RibbonPicture.ofGraph X.graph).ribbons ∧ d.framed.proj ∉ U) ∨
        (d ∈ (RibbonPicture.ofGraph S).ribbons ∧ d.framed.proj ∈ U) := by
    intro d
    rw [hG]
    rfl
  have hbox : φ '' modificationBox = ψ '' boxNear 0 := (boxCoordinates_image φ).symm
  have hplace : ∀ q : UnrolledWeightModule r × E3 × E3, placeStrand ψ (raise q) = placeStrand φ q :=
    fun q => by
      have hq : q.2.1 + !₂[0, 0, 1] - !₂[0, 0, 1] = q.2.1 := add_sub_cancel_right _ _
      simp only [placeStrand, raise, ψ, h.differential_coordinates, boxCoordinates]
      generalize q.2.1 + !₂[0, 0, 1] - !₂[0, 0, 1] = y at hq ⊢
      subst hq
      rfl
  have hray : ∀ (q : UnrolledWeightModule r × E3 × E3) (ρ : ℝ), 0 < ρ →
      (moved ψ (⟨q.2.1, planeFraming q.2.2⟩, ⟨q.2.1, ρ • q.2.2⟩, q.1)).withRay =
        placeStrand ψ q := fun q ρ hρ => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (congrArg (fun v : E3 => (fun a : ℝ => a • v) '' Ioi 0)
      (map_smul (differential (𝓡 3) (𝓡 3) ψ q.2.1) ρ q.2.2)).trans (image_smul_smul_Ioi _ hρ)
  refine ⟨G, hG0, ?_, ?_, ?_⟩
  · rw [G.strandsAlong_id_eq_ribbons, show (modificationDiagram f g).drawnStrands = legs P V W 0
      from drawnStrands_inserted f g]
    have hleg : legs P V W 1 = raise '' legs P V W 0 := raise_legs P V W
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨d, ⟨hd, hdB⟩, rfl⟩
      rw [hbox] at hdB
      obtain ⟨x, hx, hxe⟩ := hdB
      rcases hGr.1 hd with ⟨-, hn⟩ | ⟨hd, -⟩
      · exact absurd ⟨x, h0O hx, hxe⟩ hn
      obtain ⟨d₀, hd₀, rfl⟩ := hSr.1 hd
      have hp₀ : d₀.framed.proj = x := (hψi hxe).symm
      obtain ⟨q, hq, ρ, hρ, rfl⟩ := (hT0 d₀ (hp₀ ▸ hx)).1 hd₀
      rw [hleg] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      exact ⟨q, hq, ((hray (raise q) ρ hρ).trans (hplace q)).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hq1 : raise q ∈ legs P V W 1 := hleg ▸ ⟨q, hq, rfl⟩
      have hqb := (legs_cases hq1).2.1
      refine ⟨_, ⟨hGr.2 (.inr ⟨hSr.2 ⟨_, (hT0 _ hqb).2 ⟨_, hq1, 1, one_pos, rfl⟩, rfl⟩,
        ⟨_, h0O hqb, rfl⟩⟩), hbox ▸ ⟨_, hqb, rfl⟩⟩, (hray (raise q) 1 one_pos).trans (hplace q)⟩
  · rw [G.strandsAlong_id_eq_ribbons, X.graph.strandsAlong_id_eq_ribbons, hbox]
    refine congrArg (RibbonPoint.withRay '' ·) (Set.ext fun d => and_congr_left fun hn => ?_)
    by_cases hdU : d.framed.proj ∈ U
    · rw [hGr]
      obtain ⟨x, hx, hxe⟩ := hdU
      have hx0 : x ∉ boxNear 0 := fun h0 => hn ⟨x, h0, hxe⟩
      rw [hSnear ⟨x, ⟨hOη hx, hx0⟩, hxe⟩]
      exact ⟨fun h' => h'.elim And.left And.left, fun h' => .inr ⟨h', x, hx, hxe⟩⟩
    · rw [hGr]
      exact ⟨fun h' => h'.elim And.left fun h'' => absurd h''.2 hdU, fun h' => .inl ⟨h', hdU⟩⟩
  · have hco : (RibbonPicture.ofGraph G).coupons = (RibbonPicture.ofGraph X.graph).coupons ∪
        (RibbonPicture.ofGraph S).coupons := by
      rw [hG]
      refine congrArg₂ (· ∪ ·) ?_ ?_
      · exact Set.sep_eq_self_iff_mem_true.2 (by
          rintro _ ⟨k, rfl⟩
          exact ⟨⟨0, left_mem_Icc.2 zero_le_one⟩,
            fun h' => hXoff k 0 (left_mem_Icc.2 zero_le_one) (.inl h')⟩)
      · exact Set.sep_eq_self_iff_mem_true.2 (by
          rintro _ ⟨k, rfl⟩
          exact ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, hScoupon k 0 (left_mem_Icc.2 zero_le_one)⟩)
    rw [G.couponsAlong_id_eq_coupons, X.graph.couponsAlong_id_eq_coupons, hco, image_union, hS]
    congr 1
    change Prod.swap '' ((fun q => (ψ ∘ q.1, q.2)) '' (RibbonPicture.ofGraph T).coupons) = _
    rw [hTk, image_image, ← range_comp, drawnCoupons_modificationDiagram, ← range_comp]
    refine congrArg range (funext fun k => Prod.ext rfl (funext fun p => ?_))
    show ψ (box k p) = φ (SlicedTangle.couponBox ((k : ℕ) : ℝ) 0 p)
    refine congrArg φ ?_
    fin_cases k <;> ext i <;> fin_cases i <;> simp [box, SlicedTangle.couponBox] <;> ring

end IsModificationBox

end Canon.ColouredTriple

end
