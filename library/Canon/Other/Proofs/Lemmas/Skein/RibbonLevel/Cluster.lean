import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Basic
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Events of polygonal ribbon graphs

At a vertex or a coupon the level of a polygonal ribbon graph changes: the strands that end there
form a small cluster round its point, one just below it and one just above it. A cluster is
standard when everything lies on the `x`-axis and is framed as in a drawing; its word is then one
padded slice. The word of any cluster is that of a path to a standard one, followed by the slice
and the path back.

## Main definitions

* `Canon.Skein.RibbonLevel.Event`: a passing vertex, a minimum, a maximum or a coupon.
* `Canon.Skein.RibbonLevel.Cluster`: the data of an event among other points.
* `Canon.Skein.RibbonLevel.Cluster.word`: the word of a cluster.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- The framing of an end in a drawing: to the left of its strand. -/
def drawnFrame (a : TangleEnd κ) : ℝ × ℝ := (if a.2 then -1 else 1, 0)

variable (κ Coupon) in
/-- What happens at an event. -/
inductive Event
  /-- A strand passes a vertex. -/
  | pass (a : TangleEnd κ)
  /-- A minimum, `a` being the end of the first leg. -/
  | minimum (a : TangleEnd κ)
  /-- A maximum, `a` being the end of the first leg. -/
  | maximum (a : TangleEnd κ)
  /-- A coupon. -/
  | coupon (x : CouponLabel κ Coupon)

namespace Event

/-- The ends of the legs below an event. -/
def src : Event κ Coupon → List (TangleEnd κ)
  | pass a => [a]
  | minimum _ => []
  | maximum a => [a, a.flip]
  | coupon x => x.bottom

/-- The ends of the legs above an event. -/
def tgt : Event κ Coupon → List (TangleEnd κ)
  | pass a => [a]
  | minimum a => [a, a.flip]
  | maximum _ => []
  | coupon x => x.top

/-- The word of an event drawn in the standard way. -/
def drawnWord : Event κ Coupon → List (Slice κ Coupon)
  | pass _ => []
  | minimum a => [⟨[], .cup a, []⟩]
  | maximum a => [⟨[], .cap a, []⟩]
  | coupon x => [⟨[], .coupon x.box, []⟩]

/-- The standard word of an event leads from the ends below to the ends above. -/
theorem isPath_drawnWord (g : Event κ Coupon) : IsPath g.src g.drawnWord g.tgt := by
  cases g <;> simp [src, tgt, drawnWord, IsPath, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]

end Event

/-- The determinant of two vectors of the plane. -/
def planeDet (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- Two legs of one turning: they differ in place, and their framings come from one framing in
space that is not tangent while the direction turns. -/
def IsTurn (p q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  p.1 ≠ q.1 ∧ planeDet (q.1 - p.1) p.2 = planeDet (q.1 - p.1) q.2 ∧
    (planeDet (q.1 - p.1) p.2 ≠ 0 ∨ p.2.1 * q.2.1 + p.2.2 * q.2.2 < 0)

/-- The legs of an event, given by their offsets from the point of the event and their framings,
are as a polygonal ribbon graph has them: a framing does not vanish while a strand passes, and
the legs of a coupon are in their order with the framings of a drawing. -/
def Event.IsShaped : (g : Event κ Coupon) → Level (Fin g.src.length) → Level (Fin g.tgt.length) →
    Prop
  | .pass _, b, c => (0 : ℝ × ℝ) ∉ segment ℝ (b ⟨0, Nat.one_pos⟩).2 (c ⟨0, Nat.one_pos⟩).2
  | .minimum _, _, c => IsTurn (c ⟨0, Nat.two_pos⟩) (c ⟨1, Nat.one_lt_two⟩)
  | .maximum _, b, _ => IsTurn (b ⟨0, Nat.two_pos⟩) (b ⟨1, Nat.one_lt_two⟩)
  | .coupon x, b, c =>
      (StrictMono fun j => (b j).1.1) ∧ (StrictMono fun j => (c j).1.1) ∧
        (∀ j, (b j).2 = drawnFrame (x.bottom.get j)) ∧ ∀ j, (c j).2 = drawnFrame (x.top.get j)

/-- An event among other points: their level, the point of the event, and the offsets and
framings of its legs below and above. -/
abbrev Cluster (g : Event κ Coupon) (ι : Type w) : Type w :=
  Level ι × (ℝ × ℝ) × Level (Fin g.src.length) × Level (Fin g.tgt.length)

namespace Cluster

variable {g : Event κ Coupon} (C : Cluster g ι)

/-- The other points. -/
def others : Level ι := C.1

/-- The point of the event. -/
def centre : ℝ × ℝ := C.2.1

/-- The legs below, by offsets and framings. -/
def below : Level (Fin g.src.length) := C.2.2.1

/-- The legs above, by offsets and framings. -/
def above : Level (Fin g.tgt.length) := C.2.2.2

/-- The level just below the event. -/
def belowLevel : Level (ι ⊕ Fin g.src.length) :=
  Sum.elim C.others fun j => (C.centre + (C.below j).1, (C.below j).2)

/-- The level just above the event. -/
def aboveLevel : Level (ι ⊕ Fin g.tgt.length) :=
  Sum.elim C.others fun j => (C.centre + (C.above j).1, (C.above j).2)

/-- The legs are close to the point of the event compared with the other points, and have their
shape. -/
structure IsValid : Prop where
  isLevel_others : IsLevel C.others
  ne_centre : ∀ i, (C.others i).1 ≠ C.centre
  near_below : ∀ i j, 4 * ‖(C.below j).1‖ < ‖(C.others i).1 - C.centre‖
  near_above : ∀ i j, 4 * ‖(C.above j).1‖ < ‖(C.others i).1 - C.centre‖
  shaped : g.IsShaped C.below C.above

variable (e : ι → TangleEnd κ)

/-- The ends of the level just below. -/
def belowEnd (g : Event κ Coupon) : ι ⊕ Fin g.src.length → TangleEnd κ := Sum.elim e g.src.get

/-- The ends of the level just above. -/
def aboveEnd (g : Event κ Coupon) : ι ⊕ Fin g.tgt.length → TangleEnd κ := Sum.elim e g.tgt.get

/-- Everything is on the `x`-axis, in order, and framed as in a drawing. -/
structure IsStandard : Prop extends IsValid C where
  others_axis : ∀ i, (C.others i).1.2 = 0 ∧ (C.others i).2 = drawnFrame (e i)
  centre_axis : C.centre.2 = 0
  below_axis : ∀ j, (C.below j).1.2 = 0 ∧ (C.below j).2 = drawnFrame (g.src.get j)
  above_axis : ∀ j, (C.above j).1.2 = 0 ∧ (C.above j).2 = drawnFrame (g.tgt.get j)
  strictMono_below : StrictMono fun j => (C.below j).1.1
  strictMono_above : StrictMono fun j => (C.above j).1.1

variable [Fintype ι]

/-- The ends of the other points left of the event. -/
def leftEnds : List (TangleEnd κ) :=
  ((listing C.others).filter fun i => decide ((C.others i).1.1 < C.centre.1)).map e

/-- The ends of the other points right of the event. -/
def rightEnds : List (TangleEnd κ) :=
  ((listing C.others).filter fun i => decide (C.centre.1 < (C.others i).1.1)).map e

/-- The word of a standard cluster: the drawing of the event between the other strands. -/
def paddedWord : List (Slice κ Coupon) :=
  g.drawnWord.map (Slice.whisker · (C.leftEnds e) (C.rightEnds e))

/-- A word of the cluster: that of a path to a standard cluster, the padded word there and the
path back above. -/
def IsWord (w : List (Slice κ Coupon)) : Prop :=
  ∃ γ : ℝ → Cluster g ι, ContinuousOn γ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid) ∧
    γ 0 = C ∧ (γ 1).IsStandard e ∧
    w = levelWord (belowEnd e g) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).paddedWord e ++
      levelWord (aboveEnd e g) (fun s => (γ (1 - s)).aboveLevel) 0 1

/-- The word of a cluster. -/
def word : List (Slice κ Coupon) := Classical.epsilon (C.IsWord e)

end Cluster

end Canon.Skein.RibbonLevel

end
