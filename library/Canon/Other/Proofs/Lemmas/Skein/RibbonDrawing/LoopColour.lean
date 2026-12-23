import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Component
import Canon.Other.Proofs.Lemmas.Skein.DrawingCoupons
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# The colour of one loop in a drawing

Isotopic graphs have the same strands with the same colours, the coupons of a drawing carry the
labels of the coupons of the graph, and a colour that one loop alone has is connected in the
drawing.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.exists_strandEquiv`
* `Canon.Skein.IsDrawing.forall_couponLabel`
* `Canon.Skein.isPreconnected_colourSet_loop`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Isotopic graphs have the same closed strands and the same arcs, with the same colours. -/
theorem ClosedEmbeddedRibbonGraph.IsIsotopic.exists_strandEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M} (h : T.IsIsotopic T') :
    ∃ (eL : Fin T.1.numLoops ≃ Fin T'.1.numLoops) (eE : Fin T.1.numEdges ≃ Fin T'.1.numEdges),
      ∀ e, T'.1.strandColour (Equiv.sumCongr eL eE e) = T.1.strandColour e := by
  induction h with
  | rel T T' h =>
    obtain ⟨_, _, _, -, -, -, -, -, -, -, eL, eE, -, hL, hE, -⟩ := h
    exact ⟨eL, eE, fun e => by rcases e with i | i; exacts [hL i, hE i]⟩
  | refl T => exact ⟨Equiv.refl _, Equiv.refl _, fun e => by cases e <;> rfl⟩
  | symm T T' _ ih =>
    obtain ⟨eL, eE, h⟩ := ih
    exact ⟨eL.symm, eE.symm, fun e => by
      conv_rhs => rw [← (Equiv.sumCongr eL eE).apply_symm_apply e, h]
      rfl⟩
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨eL, eE, h⟩ := ih
    obtain ⟨eL', eE', h'⟩ := ih'
    refine ⟨eL.trans eL', eE.trans eE', fun e => ?_⟩
    rw [← h e, ← h']
    cases e <;> rfl

namespace Skein

open SlicedTangle RibbonPicture

/-- The coupons of a drawing carry labels of the coupons of the graph. -/
theorem IsDrawing.forall_couponLabel
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (ofGraph T) d)
    (p : CouponLabel κ Coupon → Prop) (h : ∀ j, p (T.label j)) :
    ∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      x.gen = .coupon box → p ⟨s, t, box⟩ := by
  classical
  let f : CouponLabel κ Coupon → ℕ := fun a => if p a then 1 else 0
  obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture f hd.2.1
  have hone : ∏ c ∈ S, f c.2 = 1 := Finset.prod_eq_one fun c hc => by
    obtain ⟨⟨j, rfl⟩, -⟩ := (hS c).1 hc
    exact if_pos (h j)
  rintro x hx s t box hgen
  have hx' : sliceFactor f x ∣ (d.slices.map (sliceFactor f)).prod :=
    List.dvd_prod (List.mem_map_of_mem hx)
  rw [← hprod, hone, sliceFactor, hgen] at hx'
  by_contra hp
  simp [f, hp] at hx'

/-- A colour that one loop alone has fills a connected set, and no point of another ribbon lies
on it. -/
theorem isPreconnected_colourSet_loop
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {δ : κ}
    (i : Fin T.numLoops) (hi : T.loopColour i = δ)
    (huniq : ∀ e, T.strandColour e = δ → e = Sum.inl i) :
    IsPreconnected (colourSet (ofGraph T) {δ}) ∧
      ∀ p ∈ (ofGraph T).ribbons, ∀ p' ∈ (ofGraph T).ribbons,
        p.framed.proj = p'.framed.proj → p.colour = δ → p'.colour = δ := by
  have e : colourSet (ofGraph T) {δ} = range (T.curve (Sum.inl i)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨e, t, -, r, -, rfl⟩, hc⟩, rfl⟩
      obtain rfl := huniq e hc
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(T.band (Sum.inl i) t, ⟨T.curve (Sum.inl i) t, (1 : ℝ) • T.velocity (Sum.inl i) t⟩,
        T.strandColour (Sum.inl i)), ⟨⟨Sum.inl i, t, mem_univ _, 1, one_pos, rfl⟩, hi⟩, rfl⟩
  refine ⟨e ▸ isPreconnected_range ?_, ?_⟩
  · exact (FiberBundle.continuous_proj _ _).comp (T.isFramedLinkBand.smooth i).continuous
  · rintro _ ⟨e₁, t₁, ht₁, r₁, -, rfl⟩ _ ⟨e₂, t₂, ht₂, r₂, -, rfl⟩ heq hc
    obtain rfl := huniq e₁ hc
    rcases e₂ with j | j
    · obtain ⟨rfl, -⟩ := T.isFramedLinkBand.injective i j t₁ t₂ heq
      exact hi
    · exact absurd heq (T.loop_ne_edge i j t₁ t₂ ht₂)

end Skein

end Canon

end
