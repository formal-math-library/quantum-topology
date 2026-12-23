/-
The Kirby tangles that a planar diagram draws.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.StatementNotions.KirbyEnds
import Canon.StatementNotions.ErasedDots
import Canon.Tangle.Diagram
import Canon.Tangle.FramedElementary

/-!
# The Kirby tangles drawn by a diagram

The planar diagram of a Kirby tangle is its projection along the `y`-axis, which maps the disks of
the dotted unknots bijectively onto disjoint planar disks.  It is strictly regular when the undotted
strands meet the disks as in the elementary diagram with a dotted unknot.  Strictly regular diagrams
are given by expressions in elementary diagrams, up to planar isotopy.

## Main definitions

* `StatementNotions.KirbyTangle.HasRegularProjection K`: the projection of `K` is a planar diagram.
* `StatementNotions.Draws D K`: the expression `D` is a strictly regular planar diagram of `K`.
-/

open Metric Set TangleB Kirby
open scoped ComplexConjugate ContDiff

noncomputable section

namespace StatementNotions

variable {a c m : ℕ}

namespace KirbyTangle

/-- The projection of the Kirby tangle `K` to the `(x, z)`-plane is a planar diagram: it is generic
on the dotted and the undotted components, and it maps the disks of the dotted unknots bijectively
onto disjoint planar disks. -/
def HasRegularProjection (K : KirbyTangle a c m) : Prop :=
  K.eraseDots.HasGenericProjection ∧
    ∀ i j, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1,
      proj (K.disk i w) = proj (K.disk j w') → i = j ∧ w = w'

/-- The disk of the dotted unknot around `n` vertical strands.  It lies in the plane `y = 2 z - 1`,
so that the unknot passes in front of the strands on its lower side and behind them on its upper
side. -/
def ringDisk (n : ℕ) (w : ℂ) : ℝ × ℝ × ℝ :=
  (max 1 (n : ℝ) / 2 + (max 1 (n : ℝ) / 2 - 1 / 4) * w.re, w.im / 2, 1 / 2 + w.im / 4)

/-- Vertical strands with the directions `v`, which all pierce the disk of one dotted unknot; `s` is
the orientation of the unknot. -/
def ring (v : List Bool) (s : Bool) : KirbyTangle v.length 0 1 where
  toFramedTangleB := FramedTangleB.strands v
  source := endSet (strands v) false
  target := endSet (strands v) true
  disk _ w := ringDisk v.length (cond s w (conj w))
  card_source_add_card_target := card_endSet_add_card_endSet _
  arc_end_mem := arc_end_mem_endSet _
  isBlackboard := ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  areSpanningDisks := by
    cases s
    exacts [areSpanningDisks_strands v false, areSpanningDisks_strands v true]

/-- The Kirby tangle `K'` is the image of `K` under a rescaling `(x, y, z) ↦ (f x, y, g z)` of the
box, where `f` and `g` are increasing diffeomorphisms. -/
def IsRescaling (K K' : KirbyTangle a c m) : Prop :=
  ∃ f g : ℝ → ℝ, K.toTangleB.IsRescalingVia K'.toTangleB f g ∧
    ∀ i w, K'.disk i w = (f (K.disk i w).1, (K.disk i w).2.1, g (K.disk i w).2.2)

/-- The planar diagrams of the Kirby tangles `K` and `K'` are **isotopic**: after a rescaling of the
box of `K`, and up to the numbering and the parametrisation of the components, a smooth family of
Kirby tangles with planar diagrams leads from `K` to `K'`. -/
def IsPlanarIsotopic (K K' : KirbyTangle a c m) : Prop :=
  ∃ (K₁ : KirbyTangle a c m) (T : ℝ → KirbyTangle a c m), K.IsRescaling K₁ ∧
    FramedTangleB.IsSmoothFamily (fun s => (T s).toFramedTangleB) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (T p.1).disk i p.2) ∧ (∀ s, (T s).HasRegularProjection) ∧
      K₁.toFramedTangleB.IsReparam (T 0).toFramedTangleB ∧ range K₁.disk = range (T 0).disk ∧
      (T 1).toFramedTangleB.IsReparam K'.toFramedTangleB ∧ range (T 1).disk = range K'.disk

end KirbyTangle

/-- The crossing of `m` strands with one strand on their right, composed of crossings of two
strands; the `m` strands pass in front if `isOver`. -/
def strandCrossings (isOver : Bool) : (m : ℕ) → KirbyDiagram (m + 1) (1 + m)
  | 0 => KirbyDiagram.id 1
  | m + 1 => ((KirbyDiagram.id m).tensor (KirbyDiagram.bundleCrossing isOver 1 1)).comp
      ((strandCrossings isOver m).tensor (KirbyDiagram.id 1))

/-- The crossing of two bundles of `m` and `n` strands, composed of crossings of two strands. -/
def simpleCrossings (isOver : Bool) (m : ℕ) : (n : ℕ) → KirbyDiagram (m + n) (n + m)
  | 0 => KirbyDiagram.strands (Nat.zero_add m).symm
  | n + 1 => ((simpleCrossings isOver m n).tensor (KirbyDiagram.id 1)).comp
      (((KirbyDiagram.id n).tensor (strandCrossings isOver m)).comp
        (KirbyDiagram.strands (Nat.add_assoc n 1 m).symm))

/-- The planar diagram `D` **draws** the Kirby tangle `K`: it is a strictly regular planar diagram
of `K`, composed of elementary diagrams that are put on top of each other and side by side, up to
planar isotopy.  The elementary diagrams without dotted unknots are parallel strands, a crossing of
two strands, a minimum and a maximum, in all directions; in the remaining one vertical strands pass
through the disk of one dotted unknot.

See more: bbrp-algebraic-presentation-4 p.33
See more: bbrp-algebraic-presentation-4 p.32
Convention: the components and the disks of `K` may have any directions; an isotopy keeps the intersections with the disks, and may slide the ends along their lines and rescale the box; planar diagrams are given by expressions in the elementary diagrams; the lower half of a dotted unknot is in front. -/
inductive Draws : {p q : ℕ} → KirbyDiagram p q → {a c m : ℕ} → KirbyTangle a c m → Prop
  | id (v : List Bool) {K : KirbyTangle v.length 0 0} :
      K.toFramedTangleB = FramedTangleB.strands v → Draws (KirbyDiagram.id v.length) K
  | crossing (isOver s t : Bool) {K : KirbyTangle 2 0 0} :
      K.toFramedTangleB = FramedTangleB.crossing isOver s t →
        Draws (KirbyDiagram.bundleCrossing isOver 1 1) K
  | cup (s : Bool) {K : KirbyTangle 1 0 0} :
      K.toFramedTangleB = FramedTangleB.cup s → Draws KirbyDiagram.cup K
  | cap (s : Bool) {K : KirbyTangle 1 0 0} :
      K.toFramedTangleB = FramedTangleB.cap s → Draws KirbyDiagram.cap K
  | ring (v : List Bool) (s : Bool) : Draws (KirbyDiagram.ring v.length) (KirbyTangle.ring v s)
  | bundleCrossing (isOver : Bool) (p q : ℕ) {a c m : ℕ} {K : KirbyTangle a c m} :
      Draws (simpleCrossings isOver p q) K → Draws (KirbyDiagram.bundleCrossing isOver p q) K
  | comp {p q r : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram q r} {a₁ c₁ m₁ a₂ c₂ m₂ a c m : ℕ}
      {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂} {K : KirbyTangle a c m} :
      Draws D K₁ → Draws E K₂ → K₂.toTangleB.IsProduct K₁.toTangleB K.toTangleB →
        range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk →
          K.HasRegularProjection → Draws (D.comp E) K
  | tensor {p q r s : ℕ} {D : KirbyDiagram p q} {E : KirbyDiagram r s}
      {a₁ c₁ m₁ a₂ c₂ m₂ a c m : ℕ} {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂}
      {K : KirbyTangle a c m} :
      Draws D K₁ → Draws E K₂ → K₁.toTangleB.IsTensor K₂.toTangleB K.toTangleB →
        range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk →
          K.HasRegularProjection → Draws (D.tensor E) K
  | planarIsotopy {p q : ℕ} {D : KirbyDiagram p q} {a c m : ℕ} {K K' : KirbyTangle a c m} :
      Draws D K → K.IsPlanarIsotopic K' → Draws D K'

end StatementNotions

end
