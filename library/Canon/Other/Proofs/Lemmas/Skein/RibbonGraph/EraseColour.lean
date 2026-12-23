import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# A ribbon graph without the closed strands of a colour

Dropping the closed strands of one colour gives a graph, closed if the graph is, and isotopic
graphs give isotopic ones. If no arc has the colour, the picture of the graph loses exactly the
ribbon points of that colour.

## Main definitions

* `Canon.EmbeddedRibbonGraph.eraseColour`, `Canon.Skein.RibbonPicture.eraseColour`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.eraseColour`
* `Canon.Skein.RibbonPicture.ofGraph_eraseColour`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M) (δ : κ)

open scoped Classical in
/-- The closed strands of other colours, numbered. -/
def keptLoops : Fin (Fintype.card {i // T.loopColour i ≠ δ}) ≃ {i // T.loopColour i ≠ δ} :=
  (Fintype.equivFin _).symm

open scoped Classical in
/-- The graph without the closed strands of a colour. -/
def eraseColour : EmbeddedRibbonGraph κ Coupon I M where
  numLoops := Fintype.card {i // T.loopColour i ≠ δ}
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i := T.loop (T.keptLoops δ i)
  edge := T.edge
  coupon := T.coupon
  loopColour i := T.loopColour (T.keptLoops δ i)
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand :=
    ⟨fun _ => T.isFramedLinkBand.smooth _, fun _ => T.isFramedLinkBand.periodic _,
      fun _ _ s t h => (T.isFramedLinkBand.injective _ _ s t h).imp
        (fun e => (T.keptLoops δ).injective (Subtype.ext e)) id,
      fun _ => T.isFramedLinkBand.independent _⟩
  smooth_edge := T.smooth_edge
  independent_edge := T.independent_edge
  smooth_coupon := T.smooth_coupon
  immersed_coupon := T.immersed_coupon
  injOn_edge := T.injOn_edge
  injOn_coupon := T.injOn_coupon
  loop_ne_edge _ := T.loop_ne_edge _
  loop_notMem_coupon _ := T.loop_notMem_coupon _
  edge_notMem_coupon := T.edge_notMem_coupon
  end_notMem_coupon := T.end_notMem_coupon
  attached := T.attached

variable {T δ} {S : EmbeddedRibbonGraph κ Coupon I M}
  {l : Fin T.numLoops → ℝ → TangentBundle I M} {e : Fin T.numEdges → ℝ → TangentBundle I M}
  {c : Fin T.numCoupons → ℝ × ℝ → M}

lemma HasPieces.eraseColour (h : S.HasPieces T l e c) :
    (S.eraseColour δ).HasPieces (T.eraseColour δ) (fun i => l (T.keptLoops δ i)) e c := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  let f : Fin (T.eraseColour δ).numLoops ≃ Fin (S.eraseColour δ).numLoops :=
    (T.keptLoops δ).trans ((eL.subtypeEquiv fun i => by rw [hl]).trans (S.keptLoops δ).symm)
  have hf : ∀ i, ((S.keptLoops δ (f i)) : Fin S.numLoops) = eL (T.keptLoops δ i) := fun i => by
    show ((S.keptLoops δ ((S.keptLoops δ).symm _)) : Fin S.numLoops) = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨f, eE, eC, fun i => ?_, he, hc, fun i t => ?_, hE, hC⟩
  · show S.loopColour (S.keptLoops δ (f i)) = T.loopColour (T.keptLoops δ i)
    rw [hf, hl]
  · show S.loop (S.keptLoops δ (f i)) t = _
    rw [hf, hL]

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

/-- The closed graph without the closed strands of a colour. -/
def eraseColour (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (δ : κ) :
    ClosedEmbeddedRibbonGraph κ Coupon I M :=
  ⟨T.1.eraseColour δ, T.2⟩

/-- Isotopic graphs without the closed strands of a colour are isotopic. -/
theorem IsIsotopic.eraseColour {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T.IsIsotopic T') (δ : κ) : (T.eraseColour δ).IsIsotopic (T'.eraseColour δ) := by
  induction h with
  | rel A B h =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, h1⟩ := h
    exact .rel _ _ ⟨fun i => loop (A.1.keptLoops δ i), edge, coupon, fun _ => hl _, he, hc,
      fun s => let ⟨S, h⟩ := hS s; ⟨S.eraseColour δ, h.eraseColour⟩, fun _ => hl0 _, he0, hc0,
      h1.eraseColour⟩
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

end ClosedEmbeddedRibbonGraph

namespace Skein.RibbonPicture

/-- The picture without the ribbon points of a colour. -/
def eraseColour (P : RibbonPicture κ Coupon I M) (δ : κ) : RibbonPicture κ Coupon I M :=
  ({d ∈ P.ribbons | d.colour ≠ δ}, P.coupons)

/-- Where no arc has the colour, the graph without the closed strands of the colour has the
picture without its ribbon points. -/
theorem ofGraph_eraseColour (T : EmbeddedRibbonGraph κ Coupon I M) (δ : κ)
    (h : ∀ i, T.edgeColour i ≠ δ) :
    ofGraph (T.eraseColour δ) = (ofGraph T).eraseColour δ := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    · exact ⟨⟨.inl (T.keptLoops δ i), t, ht, r, hr, rfl⟩, (T.keptLoops δ i).2⟩
    · exact ⟨⟨.inr i, t, ht, r, hr, rfl⟩, h i⟩
  · rintro ⟨⟨i | i, t, ht, r, hr, rfl⟩, hne⟩
    · obtain ⟨k, hk⟩ := (T.keptLoops δ).surjective ⟨i, hne⟩
      refine ⟨.inl k, t, ht, r, hr, ?_⟩
      obtain rfl : (T.keptLoops δ k : Fin T.numLoops) = i := congrArg Subtype.val hk
      rfl
    · exact ⟨.inr i, t, ht, r, hr, rfl⟩

end Skein.RibbonPicture

end Canon

end
