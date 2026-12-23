import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution

/-!
# Ribbon graphs labelled by their strands

A ribbon graph gets new labels from any map of its strands to a set of labels: a coupon is then
coloured by its own number, with the labels of the strands at its places. A substitution that
takes the labels to the colours of the graph, and each coupon to its colour, gives the graph back.

## Main definitions

* `Canon.EmbeddedRibbonGraph.RelabelledBox`, `Canon.EmbeddedRibbonGraph.relabel`
* `Canon.EmbeddedRibbonGraph.originalBox`

## Main results

* `Canon.EmbeddedRibbonGraph.mapColours_relabelLabel`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u u' v w

variable {κ : Type u} {ι : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The colour of a label read at equal lists of ends. -/
def CouponLabel.transportBox (a : CouponLabel κ Coupon) {s t : List (TangleEnd κ)}
    (hs : a.bottom = s) (ht : a.top = t) : Coupon s t :=
  hs ▸ ht ▸ a.box

/-- A label with its colour read at equal lists of ends is the label. -/
lemma CouponLabel.mk_transportBox (a : CouponLabel κ Coupon) {s t : List (TangleEnd κ)}
    (hs : a.bottom = s) (ht : a.top = t) :
    (⟨s, t, a.transportBox hs ht⟩ : CouponLabel κ Coupon) = a := by
  subst hs ht
  rfl

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M) (σ : T.Strand → ι)

/-- The label and direction of the strand at a place of a coupon. -/
def strandEnd (c : Fin T.numCoupons) (p : (T.label c).Port) : TangleEnd ι :=
  (σ (Sum.inr (T.endpoint.symm (Sum.inl ⟨c, p⟩)).1), ((T.label c).portEnd p).2)

/-- The ends on the bottom of a coupon, by the labels of the strands. -/
def bottomStrands (c : Fin T.numCoupons) : List (TangleEnd ι) :=
  List.ofFn fun j => T.strandEnd σ c (.inl j)

/-- The ends on the top of a coupon, by the labels of the strands. -/
def topStrands (c : Fin T.numCoupons) : List (TangleEnd ι) :=
  List.ofFn fun j => T.strandEnd σ c (.inr j)

/-- The colours of coupons after relabelling: the coupons with the given ends. -/
def RelabelledBox (s t : List (TangleEnd ι)) : Type :=
  {c : Fin T.numCoupons // T.bottomStrands σ c = s ∧ T.topStrands σ c = t}

/-- The label of a coupon after relabelling. -/
def relabelLabel (c : Fin T.numCoupons) : CouponLabel ι (T.RelabelledBox σ) :=
  ⟨T.bottomStrands σ c, T.topStrands σ c, ⟨c, rfl, rfl⟩⟩

/-- The places of a relabelled coupon are those of the coupon. -/
def relabelPort (c : Fin T.numCoupons) : (T.label c).Port ≃ (T.relabelLabel σ c).Port :=
  Equiv.sumCongr (finCongr List.length_ofFn.symm) (finCongr List.length_ofFn.symm)

lemma portEnd_relabelPort (c : Fin T.numCoupons) (p : (T.label c).Port) :
    (T.relabelLabel σ c).portEnd (T.relabelPort σ c p) = T.strandEnd σ c p := by
  rcases p with p | p <;> exact List.get_ofFn _ _

lemma portPoint_relabelPort (c : Fin T.numCoupons) (p : (T.label c).Port) :
    (T.relabelLabel σ c).portPoint (T.relabelPort σ c p) = (T.label c).portPoint p := by
  rcases p with p | p
  · show (((p : ℕ) + 1 : ℝ) / ((T.bottomStrands σ c).length + 1), (0 : ℝ)) = _
    rw [bottomStrands, List.length_ofFn]
    rfl
  · show (((p : ℕ) + 1 : ℝ) / ((T.topStrands σ c).length + 1), (1 : ℝ)) = _
    rw [topStrands, List.length_ofFn]
    rfl

lemma arrives_relabelPort (c : Fin T.numCoupons) (p : (T.label c).Port) :
    (T.relabelLabel σ c).arrives (T.relabelPort σ c p) = (T.label c).arrives p := by
  rcases p with p | p
  · exact congrArg Prod.snd (T.portEnd_relabelPort σ c (.inl p))
  · exact congrArg (fun a : TangleEnd ι => !a.2) (T.portEnd_relabelPort σ c (.inr p))

/-- The graph with the strands labelled by `σ` and each coupon coloured by its number. -/
def relabel : EmbeddedRibbonGraph ι (T.RelabelledBox σ) I M where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop := T.loop
  edge := T.edge
  coupon := T.coupon
  loopColour := σ ∘ Sum.inl
  edgeColour := σ ∘ Sum.inr
  label := T.relabelLabel σ
  endpoint := T.endpoint.trans (Equiv.sumCongr
    (Equiv.sigmaCongrRight (T.relabelPort σ)) (Equiv.refl _))
  isFramedLinkBand := T.isFramedLinkBand
  smooth_edge := T.smooth_edge
  independent_edge := T.independent_edge
  smooth_coupon := T.smooth_coupon
  immersed_coupon := T.immersed_coupon
  injOn_edge := T.injOn_edge
  injOn_coupon := T.injOn_coupon
  loop_ne_edge := T.loop_ne_edge
  loop_notMem_coupon := T.loop_notMem_coupon
  edge_notMem_coupon := T.edge_notMem_coupon
  end_notMem_coupon i b e h := by
    rcases hx : T.endpoint (i, b) with x | x <;>
      simp [Equiv.trans_apply, hx] at h
    exact T.end_notMem_coupon i b x hx
  attached i b c p h := by
    rcases hx : T.endpoint (i, b) with ⟨c', p'⟩ | x <;>
      simp [Equiv.trans_apply, hx] at h
    obtain ⟨rfl, h⟩ := h
    subst h
    rw [T.portEnd_relabelPort σ, T.portPoint_relabelPort σ, T.arrives_relabelPort σ]
    obtain ⟨-, h₂, h₃⟩ := T.attached i b c' p' hx
    refine ⟨?_, h₂, h₃⟩
    show σ (Sum.inr i) = σ (Sum.inr (T.endpoint.symm (Sum.inl ⟨c', p'⟩)).1)
    rw [← hx, Equiv.symm_apply_apply]

/-- Relabelling does not change the points covered. -/
theorem image_relabel : (T.relabel σ).image = T.image := rfl

/-- The relabelled graph has the labels for colours. -/
theorem strandColour_relabel (e : T.Strand) : (T.relabel σ).strandColour e = σ e := by
  cases e <;> rfl

variable {σ} {f : ι → κ}

/-- Where the new labels give back the colours, so do the ends of a coupon. -/
lemma map_strandEnd (hf : ∀ e, f (σ e) = T.strandColour e) (c : Fin T.numCoupons)
    (p : (T.label c).Port) : Prod.map f id (T.strandEnd σ c p) = (T.label c).portEnd p := by
  refine Prod.ext ((hf _).trans ?_) rfl
  exact (T.attached _ _ c p (T.endpoint.apply_symm_apply (Sum.inl ⟨c, p⟩))).1

lemma map_bottomStrands (hf : ∀ e, f (σ e) = T.strandColour e) (c : Fin T.numCoupons) :
    (T.bottomStrands σ c).map (Prod.map f id) = (T.label c).bottom := by
  rw [bottomStrands, List.map_ofFn]
  exact (congrArg List.ofFn (funext fun j => T.map_strandEnd hf c (.inl j))).trans
    (List.ofFn_get _)

lemma map_topStrands (hf : ∀ e, f (σ e) = T.strandColour e) (c : Fin T.numCoupons) :
    (T.topStrands σ c).map (Prod.map f id) = (T.label c).top := by
  rw [topStrands, List.map_ofFn]
  exact (congrArg List.ofFn (funext fun j => T.map_strandEnd hf c (.inr j))).trans
    (List.ofFn_get _)

/-- The colour of the coupon with a given number, for labels that give back the colours. -/
def originalBox (hf : ∀ e, f (σ e) = T.strandColour e) {s t : List (TangleEnd ι)}
    (x : T.RelabelledBox σ s t) : Coupon (s.map (Prod.map f id)) (t.map (Prod.map f id)) :=
  (T.label x.1).transportBox
    ((T.map_bottomStrands hf x.1).symm.trans (congrArg (List.map (Prod.map f id)) x.2.1))
    ((T.map_topStrands hf x.1).symm.trans (congrArg (List.map (Prod.map f id)) x.2.2))

/-- The substitution gives back the label of each coupon. -/
theorem mapColours_relabelLabel (hf : ∀ e, f (σ e) = T.strandColour e) (c : Fin T.numCoupons) :
    CouponLabel.mapColours f (T.originalBox hf) (T.relabelLabel σ c) = T.label c :=
  CouponLabel.mk_transportBox _ _ _

end EmbeddedRibbonGraph

/-- The closed graph with the strands labelled by `σ`. -/
abbrev ClosedEmbeddedRibbonGraph.relabel (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (σ : T.1.Strand → ι) : ClosedEmbeddedRibbonGraph ι (T.1.RelabelledBox σ) I M :=
  ⟨T.1.relabel σ, T.2⟩

end Canon

end
