/-
The Reidemeister moves between plane diagrams of tangles, after Khovanov, A functor-valued
invariant of tangles, §3.1, Figures 16–19.
-/
import Canon.Tangle.Diagram

/-!
# Reidemeister moves of tangle diagrams

A plane diagram of a tangle is recorded by a tangle in generic position
(`TangleB.HasGenericProjection`).  A Reidemeister move changes a diagram inside a disc of the
`(x, z)`-plane; here the disc is a closed coordinate rectangle.  Two tangles are related by a move
when their images coincide away from the open rectangle, and over the rectangle each of them
consists of one, two or three strands with prescribed crossings.  The relations only involve the
images of the tangles, so they do not depend on parametrisations or orientations.

## Main definitions

* `TangleB.IsCurlMove`: addition or removal of a curl (first Reidemeister move), left-twisted or
  right-twisted.
* `TangleB.IsTangencyMove`: the tangency move (second Reidemeister move).
* `TangleB.IsTriplePointMove`: the triple point move (third Reidemeister move).
-/

open Set

namespace TangleB

variable {m n : ℕ}

/-- The closed rectangle `[a.1, b.1] × [a.2, b.2]` of the `(x, z)`-plane. -/
def rect (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc a.1 b.1 ×ˢ Icc a.2 b.2

/-- The open rectangle `(a.1, b.1) × (a.2, b.2)` of the `(x, z)`-plane. -/
def openRect (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo a.1 b.1 ×ˢ Ioo a.2 b.2

/-- The tangles `T` and `T'` lie in the same box, both are in generic position, and they coincide
away from the open rectangle with corners `a` and `b`, a rectangle with nonempty interior whose
closure lies in the open strip onto which the open box projects. -/
def AgreeOutside (a b : ℝ × ℝ) (T T' : TangleB m n) : Prop :=
  T.width = T'.width ∧ T.height = T'.height ∧
  T.HasGenericProjection ∧ T'.HasGenericProjection ∧
  rect a b ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height ∧ (openRect a b).Nonempty ∧
  T.carrier \ proj ⁻¹' openRect a b = T'.carrier \ proj ⁻¹' openRect a b

/-- The restriction of `α` to `[0, 1]` is a strand across the rectangle with corners `a` and `b`:
an arc (a continuous injective image of the interval) whose two end points lie over the boundary of
the rectangle and whose other points lie over its interior. -/
def IsStrandIn (a b : ℝ × ℝ) (α : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, proj (α t) ∈ openRect a b) ∧
  proj (α 0) ∈ rect a b \ openRect a b ∧ proj (α 1) ∈ rect a b \ openRect a b

/-- The sets `A` and `B` cross exactly once in the projection, `A` passing over `B`: the points
`p` of `A` and `q` of `B` are the only points of `A` and of `B` that lie over a common point of
the plane, and `p` is in front of `q`. -/
def CrossOnceAt (A B : Set (ℝ × ℝ × ℝ)) (p q : ℝ × ℝ × ℝ) : Prop :=
  p ∈ A ∧ q ∈ B ∧ InFront p q ∧ ∀ p' ∈ A, ∀ q' ∈ B, proj p' = proj q' → p' = p ∧ q' = q

/-- `T'` is obtained from `T` by adding a curl: inside a rectangle a strand of `T` without
crossings is replaced by a strand with the same end points that crosses itself exactly once; the
new crossing is positive or negative as prescribed. -/
def AddsCurl (positive : Bool) (T T' : TangleB m n) : Prop :=
  ∃ a b : ℝ × ℝ, AgreeOutside a b T T' ∧ ∃ α α' : ℝ → ℝ × ℝ × ℝ,
    IsStrandIn a b α ∧ IsStrandIn a b α' ∧ α 0 = α' 0 ∧ α 1 = α' 1 ∧
    T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1 ∧
    T'.carrier ∩ proj ⁻¹' rect a b = α' '' Icc 0 1 ∧
    Disjoint T.crossings (rect a b) ∧
    ∃ c, T'.crossings ∩ rect a b = {c} ∧ (T'.IsPositiveCrossing c ↔ positive = true)

/-- The first Reidemeister move between plane diagrams of tangles: one diagram is obtained from
the other by adding a curl, that is, inside a rectangle of the plane a strand without crossings is
replaced by a strand with the same end points and exactly one crossing with itself, nothing else
of either diagram meeting the rectangle.  The two values of `positive` are the two curl moves of
the source, the left-twisted and the right-twisted one: the new crossing is positive
(`positive = true`) or negative (`positive = false`).

See more: khovanov-functor-valued-tangles p.28
See more: cdm-vassiliev-book p.21
Convention: the two curl moves are told apart by the sign of the new crossing; the disc in which the diagram changes is a coordinate rectangle.
-/
def IsCurlMove (positive : Bool) (T T' : TangleB m n) : Prop :=
  AddsCurl positive T T' ∨ AddsCurl positive T' T

/-- `T'` is obtained from `T` by pushing one strand over another: inside a rectangle two disjoint
strands of `T` without crossings are replaced by two strands with the same end points, and the
diagram of `T'` has exactly two crossings in the rectangle, at both of which the first of its
strands passes over the second. -/
def AddsBigon (T T' : TangleB m n) : Prop :=
  ∃ a b : ℝ × ℝ, AgreeOutside a b T T' ∧ ∃ α β α' β' : ℝ → ℝ × ℝ × ℝ,
    IsStrandIn a b α ∧ IsStrandIn a b β ∧ IsStrandIn a b α' ∧ IsStrandIn a b β' ∧
    α 0 = α' 0 ∧ α 1 = α' 1 ∧ β 0 = β' 0 ∧ β 1 = β' 1 ∧
    T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1 ∪ β '' Icc 0 1 ∧
    T'.carrier ∩ proj ⁻¹' rect a b = α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∧
    Disjoint (α '' Icc 0 1) (β '' Icc 0 1) ∧ Disjoint (α' '' Icc 0 1) (β' '' Icc 0 1) ∧
    Disjoint T.crossings (rect a b) ∧
    ∃ c₁ c₂ : ℝ × ℝ, c₁ ≠ c₂ ∧ T'.crossings ∩ rect a b = {c₁, c₂} ∧
      ∀ c ∈ T'.crossings ∩ rect a b, ∃ p ∈ α' '' Icc 0 1, ∃ q ∈ β' '' Icc 0 1,
        proj p = c ∧ InFront p q

/-- The second Reidemeister move between plane diagrams of tangles, the tangency move: one diagram
is obtained from the other by sliding a strand over a neighbouring one, so that a pair of
crossings appears.  Inside a rectangle of the plane, two disjoint strands without crossings are
replaced by two strands with the same end points that cross exactly twice, one of them passing
over the other at both crossings; nothing else of either diagram meets the rectangle.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21
Convention: the disc in which the diagram changes is a coordinate rectangle.
-/
def IsTangencyMove (T T' : TangleB m n) : Prop :=
  AddsBigon T T' ∨ AddsBigon T' T

/-- The third Reidemeister move between plane diagrams of tangles, the triple point move: a strand
is pushed across the crossing of two other strands.  Inside a rectangle of the plane each diagram
consists of three strands without self-crossings, every two of which cross exactly once; the
strands of the two diagrams have the same end points; in both diagrams the first strand passes
over the other two and the second over the third; and the two crossings on the first strand are
met in opposite orders in the two diagrams.  Nothing else of either diagram meets the rectangle.

See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21
Convention: the disc in which the diagram changes is a coordinate rectangle.
-/
def IsTriplePointMove (T T' : TangleB m n) : Prop :=
  ∃ a b : ℝ × ℝ, AgreeOutside a b T T' ∧ ∃ α β γ α' β' γ' : ℝ → ℝ × ℝ × ℝ,
    IsStrandIn a b α ∧ IsStrandIn a b β ∧ IsStrandIn a b γ ∧
    IsStrandIn a b α' ∧ IsStrandIn a b β' ∧ IsStrandIn a b γ' ∧
    α 0 = α' 0 ∧ α 1 = α' 1 ∧ β 0 = β' 0 ∧ β 1 = β' 1 ∧ γ 0 = γ' 0 ∧ γ 1 = γ' 1 ∧
    T.carrier ∩ proj ⁻¹' rect a b = α '' Icc 0 1 ∪ β '' Icc 0 1 ∪ γ '' Icc 0 1 ∧
    T'.carrier ∩ proj ⁻¹' rect a b = α' '' Icc 0 1 ∪ β' '' Icc 0 1 ∪ γ' '' Icc 0 1 ∧
    InjOn (proj ∘ α) (Icc 0 1) ∧ InjOn (proj ∘ β) (Icc 0 1) ∧ InjOn (proj ∘ γ) (Icc 0 1) ∧
    InjOn (proj ∘ α') (Icc 0 1) ∧ InjOn (proj ∘ β') (Icc 0 1) ∧ InjOn (proj ∘ γ') (Icc 0 1) ∧
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1,
    ∃ q₁ q₂ q₃ r₃ q₁' q₂' q₃' r₃' : ℝ × ℝ × ℝ,
      CrossOnceAt (α '' Icc 0 1) (β '' Icc 0 1) (α s) q₁ ∧
      CrossOnceAt (α '' Icc 0 1) (γ '' Icc 0 1) (α u) q₂ ∧
      CrossOnceAt (β '' Icc 0 1) (γ '' Icc 0 1) q₃ r₃ ∧
      CrossOnceAt (α' '' Icc 0 1) (β' '' Icc 0 1) (α' s') q₁' ∧
      CrossOnceAt (α' '' Icc 0 1) (γ' '' Icc 0 1) (α' u') q₂' ∧
      CrossOnceAt (β' '' Icc 0 1) (γ' '' Icc 0 1) q₃' r₃' ∧
      (s < u ↔ u' < s')

end TangleB
