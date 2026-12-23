import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSource

/-!
# Saddle graphs over the families of a slot

Simplices over a slot of the step of Morse points may carry, naturally, saddle graphs which lift to
their families at the centres.  The neighbourhoods in which the families are these graphs are
then where a squeeze is to end, and all that follows uses only this.

## Main definitions

* `TangleGeneral.Higher.SlotSaddles`: natural saddle graphs over the families of a slot.
* `TangleGeneral.Higher.slotSaddles`: those of the simplices with saddle graphs.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} (q : Y ⟶ morseSlot h₀ hle j t)

/-- **Natural saddle graphs over the families of a slot**, lifting to them at the centres. -/
structure SlotSaddles extends SqueezeTarget q where
  /-- The saddles. -/
  graph : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Y.obj L → SaddleGraph k n j L.unop.len
  /-- The radii over which the families are the graphs. -/
  radius : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Y.obj L → ExtSimplex L.unop.len → ℝ
  /-- The saddles lift to the families. -/
  isLift : ∀ ⦃L⦄ (y : Y.obj L), (graph y).IsLift
    (morseStepFamily h₀ hle j (q.app L y).1).toPBordSimplex (radius y) (near y)
  /-- At their centres. -/
  centre_eq : ∀ ⦃L⦄ (y : Y.obj L), (graph y).centre = morseCentre h₀ hle j (q.app L y).1
  /-- They pull back. -/
  graph_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (y : Y.obj L),
    graph (Y.map f y) = (graph y).spatial f.unop.toOrderHom
  /-- So do the radii. -/
  radius_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (y : Y.obj L),
    radius (Y.map f y) = radius y ∘ ExtSimplex.map f.unop.toOrderHom

variable {q}

/-- The families are centred at the centres of the saddles. -/
theorem SlotSaddles.isCentred (S : SlotSaddles q) (hj : j ≤ n + 1) {L : SimplexCategoryᵒᵖ}
    (y : Y.obj L) :
    IsCentredFamily (d := k + n) (morseStepFamily h₀ hle j (q.app L y).1).toPBordSimplex
      (S.graph y).centre :=
  (S.centre_eq y).symm ▸ isCentredFamily_morseCentre h₀ hle j (q.app L y).1 hj

section Source

variable {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hj : j ≤ n + 1)
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **The saddle graphs of the simplices which carry them.** -/
def slotSaddles :
    SlotSaddles (SaddleSource.graphsProj (hasPatches_morseSlotSource @h₀ @hle hj t)) where
  toSqueezeTarget := saddleTarget @h₀ @hle hj t
  graph _ y := SaddleSource.saddleGraph (hasPatches_morseSlotSource @h₀ @hle hj t) y
  radius _ y := SaddleSource.saddleRadius (hasPatches_morseSlotSource @h₀ @hle hj t) y
  isLift _ y := SaddleSource.isLift_saddleGraph (hasPatches_morseSlotSource @h₀ @hle hj t) y
  centre_eq _ y := SaddleSource.saddleGraph_centre (hasPatches_morseSlotSource @h₀ @hle hj t) y
  graph_map _ _ f y := SaddleSource.saddleGraph_map (hasPatches_morseSlotSource @h₀ @hle hj t) y f
  radius_map _ _ f y := SaddleSource.saddleRadius_map (hasPatches_morseSlotSource @h₀ @hle hj t) y f

end Source

end TangleGeneral.Higher

end
