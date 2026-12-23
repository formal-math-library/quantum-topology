/-
Sliced presentations of knots.
-/
import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sliced presentations of knots

For the combinatorial Kontsevich integral a knot is drawn by plane diagrams that depend on a small
parameter and are cut horizontally into elementary pieces. The diagrams live in the plane of the
coordinates `x₀` (to the right) and `x₂` (upwards); of two strings over the same point the one
with the smaller `x₁` is the nearer one, so that the frame of `ParametrizedKnot.horizontal` and
`ParametrizedKnot.height` is the standard one.

Strings meeting a level are numbered from the left, starting with `0`.

## Main definitions

* `ParametrizedKnot.SlicedPresentation`: sliced presentations of a knot.
-/

noncomputable section

open Set Filter Asymptotics
open scoped Topology

namespace ParametrizedKnot

namespace SlicedPresentation

/-- The strings `[u, v)` with horizontal coordinates `X` stay, at the heights in `[a, b]`, in the
strip spanned by their ends, `R` being the top positions. -/
def InStrip (u v : ℕ) (a b : ℝ) (X : ℕ → ℝ → ℝ) (R : ℕ → ℝ) : Prop :=
  ∀ j ∈ Ico u v, ∀ t ∈ Icc a b,
    X j t ∈ Icc (min (X u a) (R u)) (max (X (v - 1) a) (R (v - 1)))

/-- The `w` strings with horizontal coordinates `X` and depths `Y`, over heights in `[a, b]`, form
a braiding with top positions `R`: the bunch `[l, l + p)` moves to the right past the bunch
`[l + p, l + p + q)`, two strings of different bunches crossing once and transversally; strings
of one bunch stay parallel, both bunches stay in the strip of their ends and all others are
vertical; for `s = 1` the bunch moving to the right is in front. -/
def IsBraiding (s : ℤˣ) (l p q w : ℕ) (a b : ℝ) (X Y : ℕ → ℝ → ℝ) (R : ℕ → ℝ) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ l + p + q ≤ w ∧ InStrip l (l + p + q) a b X R ∧
  (∀ j ∈ Ico l (l + p), X j b = R (j + q)) ∧
  (∀ j ∈ Ico (l + p) (l + p + q), X j b = R (j - p)) ∧
  (∀ j < w, j ∉ Ico l (l + p + q) → X j b = R j ∧ ∀ t ∈ Icc a b, X j t = X j a) ∧
  (∀ j k, (j ∈ Ico l (l + p) ∧ k ∈ Ico l (l + p)) ∨
      (j ∈ Ico (l + p) (l + p + q) ∧ k ∈ Ico (l + p) (l + p + q)) →
    ∀ t ∈ Icc a b, X k t - X j t = X k a - X j a) ∧
  (∀ j k, j < k → k < w → ∀ t ∈ Icc a b, X j t = X k t →
    j ∈ Ico l (l + p) ∧ k ∈ Ico (l + p) (l + p + q)) ∧
  ∀ j ∈ Ico l (l + p), ∀ k ∈ Ico (l + p) (l + p + q), ∃ t ∈ Ioo a b, X j t = X k t ∧
    (∀ t' ∈ Icc a b, X j t' = X k t' → t' = t) ∧
    (∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun u => X j u - X k u) d t) ∧
    0 < ((s : ℤ) : ℝ) * (Y k t - Y j t)

/-- The `w` strings with horizontal coordinates `X`, over heights in `[a, b]`, form a
reassociation with top positions `R` of the three neighbouring bunches of `p`, `q`, `r` strings
that begin at `l`: no two strings meet, strings of one bunch stay parallel, the bunches stay in
the strip of their ends and all others are vertical. -/
def IsReassociation (l p q r w : ℕ) (a b : ℝ) (X : ℕ → ℝ → ℝ) (R : ℕ → ℝ) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ l + p + q + r ≤ w ∧ InStrip l (l + p + q + r) a b X R ∧
  (∀ j < w, X j b = R j) ∧
  (∀ j < w, j ∉ Ico l (l + p + q + r) → ∀ t ∈ Icc a b, X j t = X j a) ∧
  (∀ j k, j < k → k < w → ∀ t ∈ Icc a b, X j t < X k t) ∧
  ∀ j k, (j ∈ Ico l (l + p) ∧ k ∈ Ico l (l + p)) ∨
      (j ∈ Ico (l + p) (l + p + q) ∧ k ∈ Ico (l + p) (l + p + q)) ∨
      (j ∈ Ico (l + p + q) (l + p + q + r) ∧ k ∈ Ico (l + p + q) (l + p + q + r)) →
    ∀ t ∈ Icc a b, X k t - X j t = X k a - X j a

/-- `γ` lifts the heights in `A` to the knot, the height being nowhere critical on it. -/
def IsString (K : ParametrizedKnot) (A : Set ℝ) (γ : ℝ → Circle) : Prop :=
  ContinuousOn γ A ∧ ∀ t ∈ A, K (γ t) 2 = t ∧ ∀ θ, Circle.exp θ = γ t → deriv K.height θ ≠ 0

/-- The part of the knot `K` at heights between `a` and `b` consists of `w` vertical strings at
the positions `L` and one further strand with a single non-degenerate critical point of the
height, at `t₀`, where the second derivative has the sign `s`; its two legs end at the height `e`
in the positions `x` and `y`, the left one first, it stays in the strip between them and it meets
no other string. -/
def IsExtremum (s : ℤˣ) (K : ParametrizedKnot) (a b e : ℝ) (w : ℕ) (L : ℕ → ℝ) (x y : ℝ) : Prop :=
  ∃ t₀ ∈ Ioo a b, ∃ (θ₀ : ℝ) (γ : ℕ → ℝ → Circle) (γl γr : ℝ → Circle),
    (deriv K.height θ₀ = 0 ∧ 0 < ((s : ℤ) : ℝ) * deriv (deriv K.height) θ₀ ∧
      γl t₀ = Circle.exp θ₀ ∧ γr t₀ = Circle.exp θ₀ ∧
      ContinuousOn γl (uIcc t₀ e) ∧ ContinuousOn γr (uIcc t₀ e) ∧
      K (γl t₀) 2 = t₀ ∧ K (γl e) 0 = x ∧ K (γr e) 0 = y) ∧
    IsString K (uIcc t₀ e \ {t₀}) γl ∧ IsString K (uIcc t₀ e \ {t₀}) γr ∧
    (∀ t ∈ uIcc t₀ e \ {t₀}, x ≤ K (γl t) 0 ∧ K (γl t) 0 < K (γr t) 0 ∧ K (γr t) 0 ≤ y) ∧
    (∀ j < w, IsString K (Icc a b) (γ j) ∧ ∀ t ∈ Icc a b, K (γ j t) 0 = L j) ∧
    (∀ j < w, ∀ t ∈ uIcc t₀ e, K (γl t) 0 ≠ L j ∧ K (γr t) 0 ≠ L j) ∧
    ∀ z : Circle, K z 2 ∈ Icc a b →
      (∃ j < w, ∃ t ∈ Icc a b, γ j t = z) ∨ ∃ t ∈ uIcc t₀ e, γl t = z ∨ γr t = z

/-- The part of the knot `K` at heights between `a` and `b` consists of the `w` strings `γ j`,
which start at the positions `L`. -/
def HasStrings (K : ParametrizedKnot) (a b : ℝ) (w : ℕ) (L : ℕ → ℝ) (γ : ℕ → ℝ → Circle) : Prop :=
  (∀ j < w, IsString K (Icc a b) (γ j) ∧ K (γ j a) 0 = L j) ∧
    ∀ z : Circle, K z 2 ∈ Icc a b → ∃ j < w, ∃ t ∈ Icc a b, γ j t = z

/-- The slice of the knot `K` between the heights `a` and `b`, with the bottom positions `L` of
`w` strings and the top positions `R` of `w'` strings, is a minimum `m` between the new strings
`l` and `l + 1` and otherwise vertical strings. -/
def IsMinimum (l : ℕ) (K : ParametrizedKnot) (a b : ℝ) (w w' : ℕ) (L R : ℕ → ℝ) : Prop :=
  l ≤ w ∧ w' = w + 2 ∧ IsExtremum 1 K a b b w L (R l) (R (l + 1)) ∧
    ∀ j < w, R (if j < l then j else j + 2) = L j

/-- The slice is a maximum `M` ending the strings `l` and `l + 1` and otherwise vertical
strings. -/
def IsMaximum (l : ℕ) (K : ParametrizedKnot) (a b : ℝ) (w w' : ℕ) (L R : ℕ → ℝ) : Prop :=
  l ≤ w' ∧ w = w' + 2 ∧ IsExtremum (-1) K a b a w' R (L l) (L (l + 1)) ∧
    ∀ j < w', L (if j < l then j else j + 2) = R j

/-- The slice is a braiding `B₊` (`s = 1`) or `B₋` (`s = -1`) of the bunch of `p` strings that
begins at `l` with the bunch of `q` strings to its right, and otherwise vertical strings. -/
def IsBraidingSlice (s : ℤˣ) (l p q : ℕ) (K : ParametrizedKnot) (a b : ℝ) (w w' : ℕ)
    (L R : ℕ → ℝ) : Prop :=
  w' = w ∧ ∃ γ : ℕ → ℝ → Circle,
    HasStrings K a b w L γ ∧
    IsBraiding s l p q w a b (fun j t => K (γ j t) 0) (fun j t => K (γ j t) 1) R

/-- The slice is a reassociation of three bunches of `p`, `q`, `r` strings that begin at `l`, and
otherwise vertical strings. -/
def IsReassociationSlice (l p q r : ℕ) (K : ParametrizedKnot) (a b : ℝ) (w w' : ℕ)
    (L R : ℕ → ℝ) : Prop :=
  w' = w ∧ ∃ γ : ℕ → ℝ → Circle,
    HasStrings K a b w L γ ∧
    IsReassociation l p q r w a b (fun j t => K (γ j t) 0) R

/-- At a level with `w` strings at the positions `P ε`, the strings `[u, v)` are far from the
other ones: their span is negligible, as `ε → 0`, against every distance to another string. -/
def IsFar (P : ℝ → ℕ → ℝ) (w u v : ℕ) : Prop :=
  ∀ j < w, j ∉ Ico u v → ∀ k ∈ Ico u v,
    (fun ε => P ε (v - 1) - P ε u) =o[𝓝[>] (0 : ℝ)] fun ε => P ε j - P ε k

/-- The strings `[u, v)` at the positions `P ε` form a bunch at the scale `d`. -/
def IsBunch (P : ℝ → ℕ → ℝ) (u v : ℕ) (d : ℝ → ℝ) : Prop :=
  (fun ε => P ε (v - 1) - P ε u) =o[𝓝[>] (0 : ℝ)] d

/-- The gap between the string `m` and the one to its left. -/
def gap (P : ℝ → ℕ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  P ε m - P ε (m - 1)

/-- The scale of a minimum or maximum with legs `l` and `l + 1` on a level of `w` strings: the
other strings are farther from it than its width. -/
def IsExtremumScale (P : ℝ → ℕ → ℝ) (w l : ℕ) : Prop :=
  IsFar P w l (l + 2)

/-- The scales of a braiding: the strings outside are farther from it than its width, and the
strings of a bunch are closer than the bunches are to each other. -/
def IsBraidingScale (l p q w w' : ℕ) (L R : ℝ → ℕ → ℝ) : Prop :=
  IsFar L w l (l + p + q) ∧ IsFar R w' l (l + p + q) ∧
    IsBunch L l (l + p) (gap L (l + p)) ∧ IsBunch L (l + p) (l + p + q) (gap L (l + p)) ∧
    IsBunch R l (l + q) (gap R (l + q)) ∧ IsBunch R (l + q) (l + p + q) (gap R (l + q))

/-- The scales of `A₊` (`s = 1`) and `A₋` (`s = -1`): the strings outside are farther from the
event than its width, bunches are small against the gaps between them, and the middle bunch of
`A₊` is much nearer to the left one at the bottom and to the right one at the top. -/
def IsReassociationScale (s : ℤˣ) (l p q r w w' : ℕ) (L R : ℝ → ℕ → ℝ) : Prop :=
  IsFar L w l (l + p + q + r) ∧ IsFar R w' l (l + p + q + r) ∧
    (∀ P ∈ [L, R], ∀ d ∈ [gap P (l + p), gap P (l + p + q)], IsBunch P l (l + p) d ∧
      IsBunch P (l + p) (l + p + q) d ∧ IsBunch P (l + p + q) (l + p + q + r) d) ∧
    (if s = 1 then gap L (l + p) =o[𝓝[>] (0 : ℝ)] gap L (l + p + q) ∧
        gap R (l + p + q) =o[𝓝[>] (0 : ℝ)] gap R (l + p)
      else gap L (l + p + q) =o[𝓝[>] (0 : ℝ)] gap L (l + p) ∧
        gap R (l + p) =o[𝓝[>] (0 : ℝ)] gap R (l + p + q))

/-- The slices between the moving lines `a` and `b` of the diagrams of `knot ε`, `0 < ε < ε₀`,
with `w` and `w'` strings at the positions `L` and `R`, contain one and the same event, `m`, `M`,
`B±` or `A±`, and otherwise vertical strings, with its scales. -/
def HasEvent (ε₀ : ℝ) (knot : ℝ → ParametrizedKnot) (a b : ℝ → ℝ) (w w' : ℕ)
    (L R : ℝ → ℕ → ℝ) : Prop :=
  (∃ l, (∀ ε ∈ Ioo 0 ε₀, IsMinimum l (knot ε) (a ε) (b ε) w w' (L ε) (R ε)) ∧
      IsExtremumScale R w' l) ∨
  (∃ l, (∀ ε ∈ Ioo 0 ε₀, IsMaximum l (knot ε) (a ε) (b ε) w w' (L ε) (R ε)) ∧
      IsExtremumScale L w l) ∨
  (∃ s l p q, (∀ ε ∈ Ioo 0 ε₀, IsBraidingSlice s l p q (knot ε) (a ε) (b ε) w w' (L ε) (R ε)) ∧
      IsBraidingScale l p q w w' L R) ∨
  ∃ s l p q r,
    (∀ ε ∈ Ioo 0 ε₀, IsReassociationSlice l p q r (knot ε) (a ε) (b ε) w w' (L ε) (R ε)) ∧
      IsReassociationScale s l p q r w w' L R

end SlicedPresentation

open SlicedPresentation in
/-- A **sliced presentation** of the knot `K` with parameter in `(0, ε₀)`: a continuous family
`knot ε` of representatives of `K`, each read as its diagram in the plane of `x₀` and `x₂`, with
horizontal lines at the heights `cut 0 ε < ⋯ < cut numSlices ε` around it. On the `i`-th line
the strings are at the positions `pos i ε 0 < pos i ε 1 < ⋯`, `numStrings i` of them, each gap
being asymptotic to a positive multiple of a whole power of `ε`; the slice above this line
contains one event, of one of the kinds m, M, B± or A± and of the same kind for all `ε`, apart
from vertical strings, which are farther from the event than its width.

See more: chmutov-duzhin-kontsevich-integral p.7
See more: chmutov-duzhin-kontsevich-integral p.8
See more: chmutov-duzhin-kontsevich-integral p.8
Convention: horizontal `x₀`, up `x₂`, viewed from negative `x₁`; B₊: the bunch rising to the right is in front (a positive crossing for upward strands); A₊: from (ab)c at the bottom to a(bc) at the top; parallel: at constant horizontal offsets; an event stays in the strip spanned by its ends, so distances and widths are taken on the bounding lines; a bunch is small against the gaps between bunches. -/
structure SlicedPresentation (K : ParametrizedKnot) (ε₀ : ℝ) where
  /-- The bound of the parameter is positive. -/
  ε₀_pos : 0 < ε₀
  /-- The representative whose diagram is drawn at the parameter `ε`. -/
  knot : ℝ → ParametrizedKnot
  /-- The family depends continuously on the parameter. -/
  continuousOn_knot :
    ContinuousOn (fun p : ℝ × Circle => knot p.1 p.2) (Ioo 0 ε₀ ×ˢ univ)
  /-- Every member represents `K`. -/
  isotopic : ∀ ε ∈ Ioo 0 ε₀, (knot ε).Isotopic K
  /-- The number of slices. -/
  numSlices : ℕ
  /-- The heights of the lines. -/
  cut : ℕ → ℝ → ℝ
  /-- The lines move continuously. -/
  continuousOn_cut : ∀ i ≤ numSlices, ContinuousOn (cut i) (Ioo 0 ε₀)
  /-- The lines are ordered. -/
  cut_lt : ∀ ε ∈ Ioo 0 ε₀, ∀ i < numSlices, cut i ε < cut (i + 1) ε
  /-- The diagram lies strictly between the lowest and the highest line. -/
  mem_Ioo : ∀ ε ∈ Ioo 0 ε₀, ∀ z, knot ε z 2 ∈ Ioo (cut 0 ε) (cut numSlices ε)
  /-- The number of strings meeting a line. -/
  numStrings : ℕ → ℕ
  /-- The positions of the strings on the lines. -/
  pos : ℕ → ℝ → ℕ → ℝ
  /-- The positions are listed from left to right. -/
  pos_lt : ∀ ε ∈ Ioo 0 ε₀, ∀ i ≤ numSlices, ∀ j k, j < k → k < numStrings i →
    pos i ε j < pos i ε k
  /-- The points of the diagram on a line are at the positions. -/
  mem_pos : ∀ ε ∈ Ioo 0 ε₀, ∀ i ≤ numSlices, ∀ x, (∃ z, knot ε z 2 = cut i ε ∧ knot ε z 0 = x) ↔
    ∃ j < numStrings i, pos i ε j = x
  /-- No two strings meet on a line. -/
  eq_of_pos : ∀ ε ∈ Ioo 0 ε₀, ∀ i ≤ numSlices, ∀ z z', knot ε z 2 = cut i ε →
    knot ε z' 2 = cut i ε → knot ε z 0 = knot ε z' 0 → z = z'
  /-- The gaps are asymptotic to positive multiples of whole powers of the parameter. -/
  gap_asymptotic : ∀ i ≤ numSlices, ∀ j, j + 1 < numStrings i → ∃ (k : ℕ) (c : ℝ), 0 < c ∧
    Tendsto (fun ε => (pos i ε (j + 1) - pos i ε j) / ε ^ k) (𝓝[>] 0) (𝓝 c)
  /-- Each slice contains exactly one event, with vertical strings beside it. -/
  hasEvent : ∀ i < numSlices, HasEvent ε₀ knot (cut i) (cut (i + 1)) (numStrings i)
    (numStrings (i + 1)) (pos i) (pos (i + 1))

end ParametrizedKnot
