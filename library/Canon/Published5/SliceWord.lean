/-
The word of elementary slices of a diagram of a coloured ribbon graph.
-/
import Canon.Lemmas.Autonomous.WordCat.Basic
import Canon.RibbonDiagram.Basic
import Canon.RibbonGraph.Diagram

/-!
# The word of a diagram of a coloured ribbon graph

A diagram of a coloured ribbon graph in general position is cut by horizontal levels into slices.
Each slice has one elementary piece, a crossing, a minimum, a maximum or a coupon, between strands
that run from its lower level to its upper level. The slices, from bottom to top, are the word of
the diagram.

The ribbon graph is given as a figure in space, with points `(x, y, t)` of height `t`. It is drawn
in the plane of the coordinates `y` and `t` and seen from the side of large `x`, so that rows are
read in the direction of `y`.

## Main definitions

* `Published5.ribbonSig C`: the elementary pieces of diagrams of `C`-coloured ribbon graphs. A
  slice is a slab of this signature, `Autonomous.WordCat.Slab`.
* `Published5.LevelStrand C`: strands without turning points.
* `Published5.IsSlice F s t σ`: between the heights `s` and `t` the figure `F` is the slice `σ`.
* `Published5.IsSliceWord F s t X w Y`: between these heights the figure reads as the word `w`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB Autonomous.WordCat

universe v u

namespace Published5

section Letters

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The crossings `RibbonBox.crossing` and the coupons `RibbonBox.coupon` of diagrams of
`C`-coloured ribbon graphs. The labels of strands are signed colours. -/
def RibbonBox : Type max u v :=
  (Bool × ULift.{v} (C × Bool) × ULift.{v} (C × Bool)) ⊕
    Σ X Y : List (ULift.{v} (C × Bool)),
      tensorList (X.map fun a => signedObj a.down) ⟶ tensorList (Y.map fun a => signedObj a.down)

variable {C} in
/-- Two strands cross. The strand with the label `a` comes from the left; it passes in front of the
other one when `front = true`, and behind it when `front = false`. -/
@[match_pattern] def RibbonBox.crossing (front : Bool) (a b : ULift.{v} (C × Bool)) : RibbonBox C :=
  .inl (front, a, b)

variable {C} in
/-- A coupon of the colour `f`, with legs of the labels `X` at its lower base and of the labels `Y`
at its upper base. -/
@[match_pattern] def RibbonBox.coupon (X Y : List (ULift.{v} (C × Bool)))
    (f : tensorList (X.map fun a => signedObj a.down) ⟶
      tensorList (Y.map fun a => signedObj a.down)) : RibbonBox C :=
  .inr ⟨X, Y, f⟩

/-- **The elementary pieces of diagrams of `C`-coloured ribbon graphs.** The label of a strand is
its signed colour: its colour, with the sign `true` when the strand is directed upwards and `false`
when it is directed downwards. The boxes are the crossings and the coupons, and the cups and caps
of this signature are the minima and the maxima: at a minimum the left branch has a label `a` and
the right branch the label with the other sign. Labels are lifted to the universe of the boxes. -/
@[reducible] def ribbonSig : Sig.{max u v} where
  Label := ULift.{v} (C × Bool)
  dual := ⟨fun a => ⟨a.down.1, !a.down.2⟩, fun a => ⟨a.down.1, !a.down.2⟩,
    fun a => by simp, fun a => by simp⟩
  Box := RibbonBox C
  dom
    | .crossing _ a b => [a, b]
    | .coupon X _ _ => X
  cod
    | .crossing _ a b => [b, a]
    | .coupon _ Y _ => Y

/-- A strand without turning points, of a drawing in the plane of `y` and `t`: the heights of its
lower and of its upper end, a function `place` and a signed colour. Over each height `h` between its
ends the strand has the one point `(x, y, h)` with `place h = (x, y)`. -/
abbrev LevelStrand := ℝ × ℝ × (ℝ → ℝ × ℝ) × (ribbonSig C).Label

end Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace LevelStrand

/-- The height of the lower end of a strand. -/
abbrev lo (a : LevelStrand C) : ℝ := a.1

/-- The height of the upper end of a strand. -/
abbrev hi (a : LevelStrand C) : ℝ := a.2.1

/-- The coordinates `x` and `y` of the point of a strand over a height. -/
abbrev place (a : LevelStrand C) : ℝ → ℝ × ℝ := a.2.2.1

/-- The signed colour of a strand. -/
abbrev label (a : LevelStrand C) : (ribbonSig C).Label := a.2.2.2

/-- The point of the strand `a` over the height `h`. -/
def point (a : LevelStrand C) (h : ℝ) : ℝ × ℝ × ℝ :=
  ((a.place h).1, (a.place h).2, h)

/-- The strand `a` runs on the left of the strand `b`, over all heights that they have in common. -/
def LeftOf (a b : LevelStrand C) : Prop :=
  ∀ h ∈ Icc a.lo a.hi ∩ Icc b.lo b.hi, (a.place h).2 < (b.place h).2

/-- The point `z` of a ribbon, with its tangent and framing vectors and its colour, lies on the
strand `a`: it is the point of `a` over its height and has the colour of `a`, its framing faces the
viewer, and between the ends of `a` it is directed upwards or downwards as the sign of `a` says. -/
def Carries (a : LevelStrand C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  z.1.2.2 ∈ Icc a.lo a.hi ∧ z.1 = a.point z.1.2.2 ∧ z.2.2.2 = a.label.down.1 ∧
    (∃ b > (0 : ℝ), ∃ c : ℝ, z.2.2.1 = b • (1, 0, 0) + c • z.2.1) ∧
    (z.1.2.2 ∈ Ioo a.lo a.hi → 0 < outward a.label.down.2 * z.2.1.2.2)

end LevelStrand

/-- Between the heights `s` and `t` the figure `F` is drawn by the strands `N` and has the
coupons `K`. -/
def IsDrawnBy (F : Figure C) (s t : ℝ) (N : List (LevelStrand C))
    (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) : Prop :=
  (∀ a ∈ N, ContinuousOn a.place (Icc a.lo a.hi) ∧
    ∀ h ∈ Icc a.lo a.hi, ∃ z ∈ F.1, z.1.2.2 = h ∧ a.Carries z) ∧
  (∀ z ∈ F.1, z.1.2.2 ∈ Icc s t → ∃ a ∈ N, a.Carries z) ∧
  {w ∈ F.2 | ∃ q, (w.1 q).2.2 ∈ Icc s t} = K

/-- The strands `L` run from the height `s` to the height `t` next to each other, and from left to
right they have the labels `X`. -/
def AreParallel (L : List (LevelStrand C)) (s t : ℝ) (X : List (ribbonSig C).Label) : Prop :=
  L.map LevelStrand.label = X ∧ (∀ a ∈ L, a.lo = s ∧ a.hi = t) ∧ L.Pairwise LevelStrand.LeftOf

/-- The square `κ` is drawn upright between the heights `c` and `d`: it is drawn in the plane of
`y` and `t` without double points, between these heights, and its bases lie at the heights `c` and
`d` and run from left to right. -/
def IsUprightSquare (κ : unitSquare → ℝ × ℝ × ℝ) (c d : ℝ) : Prop :=
  Continuous κ ∧ Function.Injective (fun q => (κ q).2) ∧ (∀ q, (κ q).2.2 ∈ Icc c d) ∧
    (∀ q, q.1.2 = 0 → (κ q).2.2 = c) ∧ (∀ q, q.1.2 = 1 → (κ q).2.2 = d) ∧
    ∀ q q', q.1.2 = q'.1.2 → q.1.2 = 0 ∨ q.1.2 = 1 → q.1.1 < q'.1.1 → (κ q).2.1 < (κ q').2.1

/-- The strands `N` and the coupons `K` draw, between the heights `s` and `t`, one elementary piece.
It lies between the heights `c` and `d`, which are the same height for a crossing, for a minimum and
for a maximum. -/
def DrawsPiece (N : List (LevelStrand C)) (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C))
    (s c d t : ℝ) : Gen (ribbonSig C) → Prop
  | .box (.crossing front a b) => c = d ∧ K = ∅ ∧ ∃ P Q : ℝ → ℝ × ℝ,
      N = [⟨s, t, P, a⟩, ⟨s, t, Q, b⟩] ∧ (∀ h ∈ Ico s c, (P h).2 < (Q h).2) ∧
      (∀ h ∈ Ioc c t, (Q h).2 < (P h).2) ∧ if front then (Q c).1 < (P c).1 else (P c).1 < (Q c).1
  | .cup a => c = d ∧ K = ∅ ∧ ∃ P Q : ℝ → ℝ × ℝ,
      N = [⟨c, t, P, a⟩, ⟨c, t, Q, (ribbonSig C).dual a⟩] ∧ P c = Q c ∧
      ∀ h ∈ Ioc c t, (P h).2 < (Q h).2
  | .cap a => c = d ∧ K = ∅ ∧ ∃ P Q : ℝ → ℝ × ℝ,
      N = [⟨s, c, P, (ribbonSig C).dual a⟩, ⟨s, c, Q, a⟩] ∧ P c = Q c ∧
      ∀ h ∈ Ico s c, (P h).2 < (Q h).2
  | .box (.coupon X Y f) => c < d ∧ ∃ (κ : unitSquare → ℝ × ℝ × ℝ) (B T : List (LevelStrand C)),
      K = {(κ, Arrow.mk f)} ∧ IsUprightSquare κ c d ∧ N = B ++ T ∧
      AreParallel B s c X ∧ (∀ a ∈ B, ∃ q, q.1.2 = 0 ∧ κ q = a.point c) ∧
      AreParallel T d t Y ∧ ∀ a ∈ T, ∃ q, q.1.2 = 1 ∧ κ q = a.point d

/-- Between the heights `s` and `t` the figure `F` is **the slice `σ`**: it has the elementary piece
of `σ`, on its left strands that run from the one height to the other with the left labels of `σ`,
and on its right such strands with the right labels of `σ`. -/
def IsSlice (F : Figure C) (s t : ℝ) (σ : Slab (ribbonSig C)) : Prop :=
  ∃ (L N R : List (LevelStrand C)) (K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) (c d : ℝ),
    s < c ∧ d < t ∧ IsDrawnBy F s t (L ++ N ++ R) K ∧ AreParallel L s t σ.left ∧
    DrawsPiece N K s c d t σ.gen ∧ AreParallel R s t σ.right ∧
    (∀ a ∈ L, ∀ b ∈ N ++ R, a.LeftOf b) ∧ (∀ a ∈ N, ∀ b ∈ R, a.LeftOf b) ∧
    ∀ w ∈ K, ∀ q, (∀ a ∈ L, (a.place (w.1 q).2.2).2 < (w.1 q).2.1) ∧
      ∀ a ∈ R, (w.1 q).2.1 < (a.place (w.1 q).2.2).2

/-- Between the heights `s` and `t` the figure `F` of a coloured ribbon graph **reads as the word
`w`**, from the row `X` of labels at the height `s` to the row `Y` at the height `t`. Parallel
strands read as the empty word, and a slice reads as the word of this one letter. A horizontal level
that is crossed by parallel strands only cuts the figure into a lower and an upper part: the figure
is their product, joined along these strands, and its word is the word of the lower part followed by
the word of the upper part. Links and tangles are the ribbon graphs without coupons.

The viewer is on the side of large `x` and reads rows in the direction of `y`. At one height there
is at most one piece.

See more: standard textbooks
Convention: wider than the drawings of smooth ribbon graphs: strands need only be continuous, so a figure that comes from no ribbon graph may have a word too. Drawings are in general position, with one piece at a height, the framing towards the viewer and upright coupons; a strand of the colour `V` itself, not of its dual, runs upwards. -/
inductive IsSliceWord (F : Figure C) : ℝ → ℝ → List (ribbonSig C).Label →
    List (Slab (ribbonSig C)) → List (ribbonSig C).Label → Prop
  | strands {s t : ℝ} {L : List (LevelStrand C)} {X : List (ribbonSig C).Label} (hst : s < t)
      (hL : AreParallel L s t X) (hF : IsDrawnBy F s t L ∅) : IsSliceWord F s t X [] X
  | slice {s t : ℝ} {σ : Slab (ribbonSig C)} (hσ : IsSlice F s t σ) :
      IsSliceWord F s t σ.src [σ] σ.tgt
  | append {r s t a b : ℝ} {L : List (LevelStrand C)} {X Y Z : List (ribbonSig C).Label}
      {w w' : List (Slab (ribbonSig C))} (ha : a < s) (hb : s < b) (hL : AreParallel L a b Y)
      (hF : IsDrawnBy F a b L ∅) (hw : IsSliceWord F r s X w Y) (hw' : IsSliceWord F s t Y w' Z) :
      IsSliceWord F r t X (w ++ w') Z

end Published5
