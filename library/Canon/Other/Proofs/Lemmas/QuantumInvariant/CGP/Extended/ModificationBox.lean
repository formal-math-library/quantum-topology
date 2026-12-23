import Canon.Other.Proofs.QuantumInvariant.CGP.Extension

/-!
# Boxes of modifications

The box in which a local modification of a triple is made, named: a chart of space in which the
graph is one straight strand, and the modifications made in a given box.

## Main definitions

* `Canon.ColouredTriple.IsModificationBox`: a box on a strand of projective colour.
* `Canon.ColouredTriple.IsModificationWith`: a modification in a given box by given coupons.
* `Canon.ColouredTriple.IsModificationIn`: a modification made in a given box.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r)

/-- In the chart `φ` the box meets the graph of the triple in one straight upward strand of the
projective colour `P` and in no coupon. -/
structure IsModificationBox (P : UnrolledWeightModule r)
    (φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier) : Prop where
  /-- The colour of the strand is projective. -/
  projective : Projective P
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x
  /-- The chart is injective. -/
  injective : Function.Injective φ
  /-- The chart preserves orientation. -/
  isOrientationPreserving :
    IsOrientationPreserving (standardOrientation 3) X.manifold.orientation φ
  /-- No coupon meets the box. -/
  disjoint_coupon : ∀ c, Disjoint (X.graph.coupon c '' Icc 0 1) (φ '' modificationBox)
  /-- The graph in the box is one straight strand. -/
  strandsAlong_eq : X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox) =
    placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])}

/-- The two coupons of a modification, as a sliced diagram. -/
abbrev modificationDiagram {P V W : UnrolledWeightModule r}
    (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]) :
    SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      [(P, true)] [(P, true)] :=
  ⟨[⟨[], .coupon f, []⟩, ⟨[], .coupon g, []⟩], rfl, rfl, rfl⟩

/-- The graph `G` with the class `ω'` is the modification of the triple in the box of the chart
`φ` by the coupons `f` and `g`, one over the other. -/
structure IsModificationWith (φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier)
    {P W : UnrolledWeightModule r} {α : ℂ}
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)])
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop where
  /-- The box holds one straight strand of the triple. -/
  isModificationBox : X.IsModificationBox P φ
  /-- The new degree is no integer. -/
  ne_int : ∀ n : ℤ, α ≠ n
  /-- The lower coupon followed by the upper one is the identity. -/
  comp_eq_id : f ≫ g = 𝟙 _
  /-- In the box the graph is what the two coupons draw. -/
  strandsAlong_box : G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
    placeStrand φ '' (modificationDiagram f g).drawnStrands
  /-- Outside the box the graph is that of the triple. -/
  strandsAlong_compl : G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
    X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ
  /-- The coupons are those of the triple and the two new ones. -/
  couponsAlong_eq : G.couponsAlong id = X.graph.couponsAlong id ∪
    (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram f g).drawnCoupons
  /-- The new triple is compatible. -/
  isCompatible : ∃ hG, IsCompatible ⟨X.manifold, G, hG, ω'⟩
  /-- Outside the box the classes agree. -/
  agreesOutside : X.AgreesOutside G ω' (φ '' modificationBox)

/-- The graph `G` with the class `ω'` is a modification of the triple made in the box of the
chart `φ`, by some coupons. -/
def IsModificationIn (φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier)
    (ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∃ (P W : UnrolledWeightModule r) (α : ℂ)
    (f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(highestWeightModule r α, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
      [(P, true)]),
    X.IsModificationWith φ f g G ω'

variable {X}

/-- A local modification is a modification made in some box. -/
theorem isLocalModification_iff
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier}
    {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    X.IsLocalModification G ω' ↔ ∃ φ, X.IsModificationIn φ G ω' := by
  constructor
  · rintro ⟨P, W, α, f, g, φ, hP, hα, hfg, hd, hi, ho, hc, hs, ⟨h₁, h₂, h₃⟩, hG, hag⟩
    exact ⟨φ, P, W, α, f, g, ⟨⟨hP, hd, hi, ho, hc, hs⟩, hα, hfg, h₁, h₂, h₃, hG, hag⟩⟩
  · rintro ⟨φ, P, W, α, f, g, ⟨⟨hP, hd, hi, ho, hc, hs⟩, hα, hfg, h₁, h₂, h₃, hG, hag⟩⟩
    exact ⟨P, W, α, f, g, φ, hP, hα, hfg, hd, hi, ho, hc, hs, ⟨h₁, h₂, h₃⟩, hG, hag⟩

end Canon.ColouredTriple

end
