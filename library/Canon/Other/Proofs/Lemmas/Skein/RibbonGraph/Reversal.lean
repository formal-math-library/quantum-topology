import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BandFamilies
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# Reversing loops of chosen colours

The loops of chosen colours of a closed ribbon graph in space are run backwards, their framing
vectors negated so that drawings stay framed to the left. Isotopic graphs give isotopic graphs, and
a drawing of a diagram gives a drawing of the diagram with the ends of these colours turned round.

## Main definitions

* `Canon.ClosedEmbeddedRibbonGraph.reverseLoops`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.reverseLoops`
* `Canon.Skein.IsDrawing.reverseLoops`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle (redirectEnd redirectEnd_flip)

universe u v

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A framed loop as a function of its parameter, run backwards with negative framing if so
chosen. -/
def reversedBand (b : Bool) (γ : ℝ → TangentBundle (𝓡 3) Space) (t : ℝ) :
    TangentBundle (𝓡 3) Space :=
  bif b then negVector (𝓡 3) (γ (-t)) else γ t

lemma proj_reversedBand (b : Bool) (γ : ℝ → TangentBundle (𝓡 3) Space) (t : ℝ) :
    (reversedBand b γ t).proj = (γ (bif b then -t else t)).proj := by
  cases b <;> rfl

/-- A velocity of a loop run backwards is the negative of one of the loop. -/
lemma mfderiv_comp_neg (g : ℝ → Space) (t : ℝ) :
    (mfderiv 𝓘(ℝ) (𝓡 3) (fun u => g (-u)) t (1 : ℝ) : Space) =
      -(mfderiv 𝓘(ℝ) (𝓡 3) g (-t) (1 : ℝ) : Space) := by
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  show fderiv ℝ (fun u => g (-u)) t 1 = -(fderiv ℝ g (-t) 1)
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, deriv_comp_neg]

lemma IsFramedLinkBand.reversed {n : ℕ} {γ : Fin n → ℝ → TangentBundle (𝓡 3) Space}
    (h : IsFramedLinkBand γ) (b : Fin n → Bool) :
    IsFramedLinkBand fun i => reversedBand (b i) (γ i) where
  smooth i := by
    cases hb : b i
    · exact h.smooth i
    · exact contMDiff_negVector.comp ((h.smooth i).comp contDiff_neg.contMDiff)
  periodic i t := by
    cases hb : b i <;> simp only [reversedBand, cond_false, cond_true]
    · exact h.periodic i t
    · rw [neg_add, ← sub_eq_add_neg, (h.periodic i).sub_eq]
  injective i j s t hst := by
    rw [proj_reversedBand, proj_reversedBand] at hst
    obtain ⟨rfl, k, hk⟩ := h.injective i j _ _ hst
    cases hb : b i
    · exact ⟨rfl, k, by simpa [hb] using hk⟩
    · refine ⟨rfl, -k, ?_⟩
      simp [hb] at hk
      push_cast
      linarith
  independent i t := by
    cases hb : b i
    · exact h.independent i t
    · have e := h.independent i (-t)
      rw [LinearIndependent.pair_iff] at e ⊢
      intro p q hpq
      have hv : (curveVelocity (𝓡 3) (fun u => (γ i (-u)).proj) t : Space) =
          -(curveVelocity (𝓡 3) (fun u => (γ i u).proj) (-t) : Space) :=
        mfderiv_comp_neg (fun u => (γ i u).proj) t
      change p • (curveVelocity (𝓡 3) (fun u => (γ i (-u)).proj) t : Space) +
        q • (-(γ i (-t)).2 : Space) = 0 at hpq
      rw [hv, smul_neg, smul_neg, ← neg_add, neg_eq_zero] at hpq
      exact e p q hpq

namespace ClosedEmbeddedRibbonGraph

/-- The graph with the loops of the colours that `s` picks run backwards, with negative framing. -/
def reverseLoops (s : κ → Bool) (G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) :
    ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  ⟨{ G.1 with
      loop := fun i => reversedBand (s (G.1.loopColour i)) (G.1.loop i)
      isFramedLinkBand := G.1.isFramedLinkBand.reversed _
      loop_ne_edge := fun i j u t ht => by
        rw [proj_reversedBand]; exact G.1.loop_ne_edge i j _ t ht
      loop_notMem_coupon := fun i u c => by
        rw [proj_reversedBand]; exact G.1.loop_notMem_coupon i _ c }, G.2⟩

variable {s : κ → Bool}

/-- Reversal keeps the pieces, reversed. -/
theorem hasPieces_reverseLoops {S T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {loop : Fin T.1.numLoops → ℝ → TangentBundle (𝓡 3) Space}
    {edge : Fin T.1.numEdges → ℝ → TangentBundle (𝓡 3) Space}
    {coupon : Fin T.1.numCoupons → ℝ × ℝ → Space} (h : S.1.HasPieces T.1 loop edge coupon) :
    (S.reverseLoops s).1.HasPieces (T.reverseLoops s).1
      (fun i => reversedBand (s (T.1.loopColour i)) (loop i)) edge coupon := by
  obtain ⟨eL, eE, eC, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨eL, eE, eC, h₁, h₂, h₃, fun (i : Fin T.1.numLoops) t => ?_, h₅, h₆⟩
  show reversedBand (s (S.1.loopColour (eL i))) (S.1.loop (eL i)) t =
    reversedBand (s (T.1.loopColour i)) (loop i) t
  rw [h₁ i, show S.1.loop (eL i) = loop i from funext (h₄ i)]

/-- Reversal takes isotopic graphs to isotopic graphs. -/
theorem IsIsotopic.reverseLoops (s : κ → Bool)
    {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} (h : T.IsIsotopic T') :
    (T.reverseLoops s).IsIsotopic (T'.reverseLoops s) := by
  induction h with
  | rel T T' h =>
    obtain ⟨loop, edge, coupon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨fun i p => reversedBand (s (T.1.loopColour i))
      (fun t => loop i (p.1, t)) p.2, edge, coupon, fun i => ?_, h₂, h₃, fun u => ?_,
      fun i t => ?_, h₆, h₇, hasPieces_reverseLoops h₈⟩
    · show ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ fun p : ℝ × ℝ => bif s (T.1.loopColour i) then
        negVector (𝓡 3) (loop i (p.1, -p.2)) else loop i (p.1, p.2)
      cases s (T.1.loopColour i)
      · exact h₁ i
      · exact contMDiff_negVector.comp ((h₁ i).comp
          (contDiff_fst.prodMk contDiff_snd.neg).contMDiff)
    · obtain ⟨S, hS⟩ := h₄ u
      exact ⟨_, hasPieces_reverseLoops hS⟩
    · show reversedBand (s (T.1.loopColour i)) (fun t => loop i (0, t)) t =
        reversedBand (s (T.1.loopColour i)) (T.1.loop i) t
      rw [show (fun t => loop i (0, t)) = T.1.loop i from funext (h₅ i)]
  | refl T => exact Relation.EqvGen.refl _
  | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end ClosedEmbeddedRibbonGraph

namespace Skein

open SlicedTangle

variable (s : κ → Bool) (G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
  (hedge : ∀ i, s (G.1.edgeColour i) = false)
  (g : ∀ {a b : List (TangleEnd κ)}, Coupon a b →
    Coupon (a.map (redirectEnd _root_.id s)) (b.map (redirectEnd _root_.id s)))
  (hg : ∀ j, (⟨_, _, g (G.1.label j).box⟩ : CouponLabel κ Coupon) = G.1.label j)

include hedge hg in
/-- The picture of the reversed graph is the picture with the chosen ends turned round. -/
theorem RibbonPicture.ofGraph_reverseLoops :
    ofGraph (G.reverseLoops s).1 = (ofGraph G.1).mapEnds (redirectEnd _root_.id s) g := by
  have hneg : ∀ p : RibbonPoint κ (𝓡 3) Space, p.mapEnd (redirectEnd _root_.id s) =
      bif s p.colour then (negVector (𝓡 3) p.framed, negVector (𝓡 3) p.direction, p.colour)
      else p := by
    rintro ⟨a, b, c⟩
    cases hc : s c <;> simp [RibbonPoint.mapEnd, redirectEnd, hc, negVector]
  have hvel : ∀ i t, s (G.1.loopColour i) = true →
      ((G.reverseLoops s).1.velocity (.inl i) t : Space) =
        -(G.1.velocity (.inl i) (-t) : Space) := by
    intro i t hi
    have hc : (G.reverseLoops s).1.curve (.inl i) = fun u => G.1.curve (.inl i) (-u) :=
      funext fun u => by
        show (bif s (G.1.loopColour i) then negVector (𝓡 3) (G.1.loop i (-u))
          else G.1.loop i u).proj = _
        rw [hi]
        rfl
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) ((G.reverseLoops s).1.curve (.inl i)) univ t (1 : ℝ) : Space) =
      _
    rw [hc]
    simp only [mfderivWithin_univ]
    rw [mfderiv_comp_neg]
    show -(mfderiv 𝓘(ℝ) (𝓡 3) _ (-t) (1 : ℝ) : Space) =
      -(mfderivWithin 𝓘(ℝ) (𝓡 3) _ univ (-t) (1 : ℝ) : Space)
    rw [mfderivWithin_univ]
  have hpt : ∀ (e : G.1.Strand) (t r : ℝ),
      ((G.reverseLoops s).1.band e t,
        (⟨(G.reverseLoops s).1.curve e t, r • ((G.reverseLoops s).1.velocity e t : Space)⟩ :
          TangentBundle (𝓡 3) Space), G.1.strandColour e) =
      RibbonPoint.mapEnd (redirectEnd _root_.id s)
        (G.1.band e (bif s (G.1.strandColour e) then -t else t),
          (⟨G.1.curve e (bif s (G.1.strandColour e) then -t else t),
            r • (G.1.velocity e (bif s (G.1.strandColour e) then -t else t) : Space)⟩ :
            TangentBundle (𝓡 3) Space),
          G.1.strandColour e) := by
    intro e t r
    refine Eq.trans ?_ (hneg _).symm
    rcases e with i | i
    · show ((bif s (G.1.loopColour i) then negVector (𝓡 3) (G.1.loop i (-t)) else G.1.loop i t),
        (⟨(bif s (G.1.loopColour i) then negVector (𝓡 3) (G.1.loop i (-t)) else G.1.loop i t).proj,
          r • ((G.reverseLoops s).1.velocity (.inl i) t : Space)⟩ : TangentBundle (𝓡 3) Space),
          G.1.loopColour i) =
        bif s (G.1.loopColour i) then
          (negVector (𝓡 3) (G.1.loop i (bif s (G.1.loopColour i) then -t else t)),
            negVector (𝓡 3) (⟨(G.1.loop i (bif s (G.1.loopColour i) then -t else t)).proj,
              r • (G.1.velocity (.inl i) (bif s (G.1.loopColour i) then -t else t) : Space)⟩ :
                TangentBundle (𝓡 3) Space), G.1.loopColour i)
        else (G.1.loop i (bif s (G.1.loopColour i) then -t else t),
          (⟨(G.1.loop i (bif s (G.1.loopColour i) then -t else t)).proj,
            r • (G.1.velocity (.inl i) (bif s (G.1.loopColour i) then -t else t) : Space)⟩ :
              TangentBundle (𝓡 3) Space), G.1.loopColour i)
      cases hi : s (G.1.loopColour i)
      · have hc : (G.reverseLoops s).1.curve (.inl i) = G.1.curve (.inl i) := funext fun u => by
          show (bif s (G.1.loopColour i) then negVector (𝓡 3) (G.1.loop i (-u))
            else G.1.loop i u).proj = _
          rw [hi]
          rfl
        have hv : ((G.reverseLoops s).1.velocity (.inl i) t : Space) =
            (G.1.velocity (.inl i) t : Space) :=
          congrArg (fun c : ℝ → Space => (mfderivWithin 𝓘(ℝ) (𝓡 3) c univ t (1 : ℝ) : Space)) hc
        rw [hv]
        rfl
      · rw [hvel i t hi, smul_neg]
        rfl
    · have hi : s (G.1.strandColour (.inr i)) = false := hedge i
      rw [hi]
      rfl
  refine Prod.ext (Set.ext fun d => ?_) ?_
  · constructor
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      refine ⟨_, ⟨e, bif s (G.1.strandColour e) then -t else t, ?_, r, hr, rfl⟩,
        (hpt e t r).symm.trans ?_⟩
      · rcases e with i | i
        · exact mem_univ _
        · show (bif s (G.1.edgeColour i) then -t else t) ∈ _
          rw [hedge i]
          exact ht
      · rcases e with i | i <;> rfl
    · rintro ⟨_, ⟨e, u, hu, r, hr, rfl⟩, rfl⟩
      refine ⟨e, bif s (G.1.strandColour e) then -u else u, ?_, r, hr, ?_⟩
      · rcases e with i | i
        · exact mem_univ _
        · show (bif s (G.1.edgeColour i) then -u else u) ∈ _
          rw [hedge i]
          exact hu
      · have h := hpt e (bif s (G.1.strandColour e) then -u else u) r
        have hu' : (bif s (G.1.strandColour e) then
            -(bif s (G.1.strandColour e) then -u else u)
            else (bif s (G.1.strandColour e) then -u else u)) = u := by
          cases s (G.1.strandColour e) <;> simp
        rw [hu'] at h
        exact h.symm.trans (by rcases e with i | i <;> rfl)
  · show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun j => ?_)
    exact Prod.ext rfl (hg j).symm

variable {G} in
include hedge hg in
/-- A drawing with chosen closed strands reversed draws the diagram with their ends turned
round. -/
theorem IsDrawing.reverseLoops {d : SlicedTangle κ Coupon [] []}
    (hd : IsDrawing (RibbonPicture.ofGraph G.1) d) :
    IsDrawing (RibbonPicture.ofGraph (G.reverseLoops s).1)
      (d.mapEnds (redirectEnd _root_.id s) g (redirectEnd_flip _root_.id s)) := by
  refine ⟨?_, ?_, RibbonPicture.isOfArcs_ofGraph _⟩ <;>
    rw [RibbonPicture.ofGraph_reverseLoops s G hedge g hg]
  · rw [RibbonPicture.points_mapEnds]
    exact hd.1
  · exact hd.2.1.mapEnds (redirectEnd_flip _root_.id s)

end Skein

end Canon

end
