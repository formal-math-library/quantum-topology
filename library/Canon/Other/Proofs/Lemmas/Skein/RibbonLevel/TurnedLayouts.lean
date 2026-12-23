import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabCongr
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TransportSlab
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TransportWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedLevels

/-!
# Layouts with turned legs

A layout arises from another by turning the legs round coupons when both have their nodes at the
same heights, they differ only at vertices near the coupons and not next to them, and near each
coupon the first follows the turned legs as the angle runs from nought at the coupon to whole
turns further away, while the second follows the legs at whole turns. Both then have one word.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsOpenBy`: the strip at a coupon is free of the other strands.
* `Canon.Skein.RibbonLevel.Layout.IsTurned`: layouts differing by turns round coupons.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

/-- The other strands at the height of a coupon keep out of the strip of half width `W` round it,
apart from each other in `x` and framed as in a drawing. -/
structure IsOpenBy (L : Layout S) (c : Fin S.numCoupons) (W : ℝ) : Prop where
  pos : 0 < W
  injective : Function.Injective fun k => (L.levelAt (L.height (.inr c)) k).1.1
  isLeft : IsLeft (L.crossingEnd (L.height (.inr c))) (L.levelAt (L.height (.inr c)))
  lt_abs : ∀ k, W < |(L.levelAt (L.height (.inr c)) k).1.1 - L.coupon c 0|

variable {L L' : Layout S} {c : Fin S.numCoupons} {W : ℝ}

/-- Spread legs turned round a coupon among the other strands, as a reference family. -/
def IsOpenBy.reference (h : L.IsOpenBy c W) {n : ℕ} (f : Fin n → TangleEnd κ) :
    Reference (L.Crossing (L.height (.inr c)) ⊕ Fin n) :=
  turnReference (L.crossingEnd (L.height (.inr c))) f (L.levelAt (L.height (.inr c)))
    (planeCoords (L.coupon c)) W h.pos.le (spreadLegs f W) h.injective
    (spreadLegs_mem_turnedSet h.pos h.isLeft h.lt_abs)

variable (L L') in
/-- On the side of a coupon with the legs `leg` both layouts follow the turned legs over the free
intervals of `I`: the first along the angle `φ`, the second at `m` turns. -/
def FollowsTurns {n : ℕ} (h : L'.IsOpenBy c W) (f : Fin n → TangleEnd κ)
    (leg : Fin n → Fin S.numSegments) (I : Set ℝ) (φ : ℝ → ℝ) (m : ℤ) : Prop :=
  ∃ strand : Fin S.numSegments → Option (L'.Crossing (L'.height (.inr c)) ⊕ Fin n),
    (∀ k, strand k.1 = some (.inl k)) ∧ (∀ j, strand (leg j) = some (.inr j)) ∧
    ∀ lo hi, Icc lo hi ⊆ I →
      L.IsFollowing (h.reference f) (Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) strand φ
          lo hi ∧
        L'.IsFollowing (h.reference f) (Sum.elim (L'.crossingEnd (L'.height (.inr c))) f) strand
          (fun _ => (m : ℝ)) lo hi

variable (L L') in
/-- The layout `L` is `L'` with the legs turned `turns c` times round the coupon `c`, the angle
being `angle c`: all changes are within `radius c` of the height of a coupon, at least `3g` away
from that and from the limits, on sides with legs, where the vertices are `g` close in height. -/
structure IsTurned (turns : Fin S.numCoupons → ℤ) (g : ℝ) (radius width : Fin S.numCoupons → ℝ)
    (angle : Fin S.numCoupons → ℝ → ℝ) : Prop where
  pos_one : ∀ n, L.pos n 1 = L'.pos n 1
  bottom_eq : L.bottom = L'.bottom
  top_eq : L.top = L'.top
  coupon_eq : L.coupon = L'.coupon
  gap_pos : 0 < g
  gap_lt : ∀ c, 6 * g < radius c
  radius_lt : ∀ c, radius c < 1 - |L'.height (.inr c)|
  apart : ∀ c c', c ≠ c' → radius c + radius c' < |L'.height (.inr c) - L'.height (.inr c')|
  short : ∀ k, |L'.dir k 1| < g
  isOpenBy : ∀ c, L'.IsOpenBy c (width c)
  vertex_eq : ∀ v, L.vertex v ≠ L'.vertex v → ∃ c,
    |L'.height (.inl v) - L'.height (.inr c)| ∈ Ioo (3 * g) (radius c - 3 * g) ∧
      if L'.height (.inl v) < L'.height (.inr c) then (S.label c).bottom ≠ []
      else (S.label c).top ≠ []
  pass : ∀ v c, |L'.height (.inl v) - L'.height (.inr c)| < radius c →
    ∃ x k₀ k₁, L'.eventAt (.inl v) = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩
  dense_below : ∀ c, (S.label c).bottom ≠ [] →
    ∀ y ∈ Icc (L'.height (.inr c) - radius c) (L'.height (.inr c) - g),
      ∃ a, L'.height a ∈ Ioo y (y + g)
  dense_above : ∀ c, (S.label c).top ≠ [] →
    ∀ y ∈ Icc (L'.height (.inr c)) (L'.height (.inr c) + radius c - g),
      ∃ a, L'.height a ∈ Ioo y (y + g)
  angle_continuous : ∀ c, Continuous (angle c)
  angle_zero : ∀ c s, |s - L'.height (.inr c)| ≤ 3 * g → angle c s = 0
  angle_turns : ∀ c s, radius c - 3 * g ≤ |s - L'.height (.inr c)| → angle c s = turns c
  follows_below : ∀ c, L.FollowsTurns L' (isOpenBy c) (S.label c).bottom.get
    (L'.eventAt (.inr c)).below (Ioo (L'.height (.inr c) - radius c) (L'.height (.inr c)))
    (angle c) (turns c)
  follows_above : ∀ c, L.FollowsTurns L' (isOpenBy c) (S.label c).top.get
    (L'.eventAt (.inr c)).above (Ioo (L'.height (.inr c)) (L'.height (.inr c) + radius c))
    (angle c) (turns c)
  mem_below : ∀ c s t, L'.height (.inr c) - 3 * g < t → t ≤ s → s ≤ L'.height (.inr c) →
    t < L'.height (.inr c) → (∀ j, L'.Reaches ((L'.eventAt (.inr c)).below j) t) →
    (∀ k : L'.Crossing (L'.height (.inr c)), L'.Reaches k.1 s) →
    Sum.elim (fun k : L'.Crossing (L'.height (.inr c)) => L'.levelPoint k.1 s s)
        (fun j => L'.levelPoint ((L'.eventAt (.inr c)).below j) t s) ∈
      ((isOpenBy c).reference (S.label c).bottom.get).near 0
  mem_above : ∀ c s t, L'.height (.inr c) ≤ s → s ≤ t → t < L'.height (.inr c) + 3 * g →
    L'.height (.inr c) < t → (∀ j, L'.Reaches ((L'.eventAt (.inr c)).above j) t) →
    (∀ k : L'.Crossing (L'.height (.inr c)), L'.Reaches k.1 s) →
    Sum.elim (fun k : L'.Crossing (L'.height (.inr c)) => L'.levelPoint k.1 s s)
        (fun j => L'.levelPoint ((L'.eventAt (.inr c)).above j) t s) ∈
      ((isOpenBy c).reference (S.label c).top.get).near 0

end Layout

end Canon.Skein.RibbonLevel

end
