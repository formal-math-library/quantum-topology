import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Colourings of a ribbon graph

A map of the colours and new colours for the coupons turn a ribbon graph into one of the same
shape. A colouring of level at most `N` of a shape is such a graph whose strands have colours of
level at most `N`.

## Main definitions

* `Canon.EmbeddedRibbonGraph.recolour`, `Canon.ClosedEmbeddedRibbonGraph.recolour`
* `Canon.ClosedEmbeddedRibbonGraph.IsColouring`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v u' v' w

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CouponLabel

variable (a : CouponLabel κ Coupon) (f : κ → κ')
  (box : Coupon' (a.bottom.map (Prod.map f id)) (a.top.map (Prod.map f id)))

/-- The label with the colours changed by `f` and with the colour `box`. -/
abbrev mapLabel : CouponLabel κ' Coupon' :=
  ⟨a.bottom.map (Prod.map f id), a.top.map (Prod.map f id), box⟩

/-- The places of the changed label are those of the label. -/
def portEquiv : a.Port ≃ (a.mapLabel f box).Port :=
  Equiv.sumCongr (finCongr (List.length_map _).symm) (finCongr (List.length_map _).symm)

theorem portEnd_portEquiv (p : a.Port) :
    (a.mapLabel f box).portEnd (a.portEquiv f box p) = Prod.map f id (a.portEnd p) := by
  rcases p with p | p <;> simp [portEquiv, portEnd]

theorem portPoint_portEquiv (p : a.Port) :
    (a.mapLabel f box).portPoint (a.portEquiv f box p) = a.portPoint p := by
  rcases p with p | p <;> simp [portEquiv, portPoint]

theorem arrives_portEquiv (p : a.Port) :
    (a.mapLabel f box).arrives (a.portEquiv f box p) = a.arrives p := by
  rcases p with p | p <;> simp [portEquiv, arrives]

end CouponLabel

namespace EmbeddedRibbonGraph

variable (X : EmbeddedRibbonGraph κ Coupon I M) (f : κ → κ')
  (g : ∀ c, Coupon' ((X.label c).bottom.map (Prod.map f id)) ((X.label c).top.map (Prod.map f id)))

/-- The graph of the same shape with the colours changed by `f` and the coupons coloured by `g`. -/
def recolour : EmbeddedRibbonGraph κ' Coupon' I M where
  numLoops := X.numLoops
  numEdges := X.numEdges
  numCoupons := X.numCoupons
  numEnds := X.numEnds
  loop := X.loop
  edge := X.edge
  coupon := X.coupon
  loopColour := f ∘ X.loopColour
  edgeColour := f ∘ X.edgeColour
  label c := (X.label c).mapLabel f (g c)
  endpoint := X.endpoint.trans (Equiv.sumCongr
    (Equiv.sigmaCongrRight fun c => (X.label c).portEquiv f (g c)) (Equiv.refl _))
  isFramedLinkBand := X.isFramedLinkBand
  smooth_edge := X.smooth_edge
  independent_edge := X.independent_edge
  smooth_coupon := X.smooth_coupon
  immersed_coupon := X.immersed_coupon
  injOn_edge := X.injOn_edge
  injOn_coupon := X.injOn_coupon
  loop_ne_edge := X.loop_ne_edge
  loop_notMem_coupon := X.loop_notMem_coupon
  edge_notMem_coupon := X.edge_notMem_coupon
  end_notMem_coupon i b e h := by
    rcases hx : X.endpoint (i, b) with x | x <;>
      simp [Equiv.trans_apply, hx] at h
    exact X.end_notMem_coupon i b x hx
  attached i b c p h := by
    rcases hx : X.endpoint (i, b) with ⟨c', p'⟩ | x <;>
      simp [Equiv.trans_apply, hx] at h
    obtain ⟨rfl, h⟩ := h
    subst h
    rw [CouponLabel.portEnd_portEquiv, CouponLabel.portPoint_portEquiv,
      CouponLabel.arrives_portEquiv]
    obtain ⟨h₁, h₂, h₃⟩ := X.attached i b c' p' hx
    exact ⟨by simp [h₁], h₂, h₃⟩

/-- The image does not depend on the colours. -/
theorem recolour_image : (X.recolour f g).image = X.image := rfl

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (X : ClosedEmbeddedRibbonGraph κ Coupon I M) (f : κ → κ')
  (g : ∀ c, Coupon' ((X.1.label c).bottom.map (Prod.map f id))
    ((X.1.label c).top.map (Prod.map f id)))

/-- The closed graph of the same shape with new colours. -/
def recolour : ClosedEmbeddedRibbonGraph κ' Coupon' I M := ⟨X.1.recolour f g, X.2⟩

/-- `T` is a colouring of the shape `X` whose strands have colours of level at most `N`. -/
def IsColouring (lvl : κ' → ℕ) (N : ℕ) (T : ClosedEmbeddedRibbonGraph κ' Coupon' I M) : Prop :=
  ∃ f g, (∀ a, lvl (f a) ≤ N) ∧ T = X.recolour f g

theorem IsColouring.image_eq {lvl : κ' → ℕ} {N : ℕ}
    {T : ClosedEmbeddedRibbonGraph κ' Coupon' I M} (h : X.IsColouring lvl N T) :
    T.1.image = X.1.image := by
  obtain ⟨f, g, -, rfl⟩ := h
  rfl

theorem IsColouring.mono {lvl : κ' → ℕ} {N N' : ℕ}
    {T : ClosedEmbeddedRibbonGraph κ' Coupon' I M} (h : X.IsColouring lvl N T) (hN : N ≤ N') :
    X.IsColouring lvl N' T := by
  obtain ⟨f, g, hf, rfl⟩ := h
  exact ⟨f, g, fun a => (hf a).trans hN, rfl⟩

end ClosedEmbeddedRibbonGraph

end Canon

end
