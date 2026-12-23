import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventLegs

/-!
# Strips at flat coupons

At the heights near a flat coupon a system of curves that shows a drawing consists of strands
beside the coupon and of legs to its places, which lie in the plane of the coupon. A layout
tracks such a strip when each of its segments there lies near one of these strands or legs and
goes on along it at every vertex.

## Main definitions

* `Canon.Skein.RibbonLevel.CouponStrip`: the strands and legs near a coupon.
* `Canon.Skein.RibbonLevel.CouponStrip.Strand`: their names.
* `Canon.Skein.RibbonLevel.Strands.Family.IsStrip`: the curves near a coupon are those of a strip.
* `Canon.Skein.RibbonLevel.Layout.IsTracked`: layouts that track a strip.
* `Canon.Skein.RibbonLevel.CouponStrip.IsScale`: sizes small against the margins of a strip.
* `Canon.Skein.RibbonLevel.CouponStrip.IsSlow`, `Canon.Skein.RibbonLevel.CouponStrip.IsAngle`:
  angles of turns slow on a mesh.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The strands beside a flat coupon and the shape of its legs, over a band of heights inside the
coupon's. -/
structure CouponStrip (l : CouponLabel κ Coupon) where
  /-- The middle of the coupon. -/
  centre : Point
  /-- The width of the coupon. -/
  boxWidth : ℝ
  /-- The height of the coupon. -/
  boxHeight : ℝ
  /-- The half height of the band. -/
  radius : ℝ
  /-- A half width that holds the legs in the band and leaves out the other strands. -/
  halfWidth : ℝ
  /-- The number of the strands beside the coupon. -/
  num : ℕ
  /-- The strands beside the coupon, from left to right. -/
  other : Fin num → ℝ → Point
  boxWidth_pos : 0 < boxWidth
  boxHeight_pos : 0 < boxHeight
  radius_pos : 0 < radius
  radius_lt : radius < boxHeight / 2
  halfWidth_pos : 0 < halfWidth
  continuousOn_other : ∀ i, ContinuousOn (other i) (Icc (centre 1 - radius) (centre 1 + radius))
  other_one : ∀ i, ∀ y ∈ Icc (centre 1 - radius) (centre 1 + radius), other i y 1 = y
  strictMono_other : ∀ y ∈ Icc (centre 1 - radius) (centre 1 + radius),
    StrictMono fun i => other i y 0
  lt_abs_other : ∀ i, ∀ y ∈ Icc (centre 1 - radius) (centre 1 + radius),
    halfWidth < |other i y 0 - centre 0|
  abs_leg_lt : ∀ p, ∀ σ ∈ Icc (0 : ℝ) (2 * radius / boxHeight),
    boxWidth * |(centredPlace l p).1| * (σ * (2 - σ)) < halfWidth

namespace CouponStrip

variable {l : CouponLabel κ Coupon} (Z : CouponStrip l)

/-- The names of the strands: those beside the coupon and the legs to the places. -/
abbrev Strand : Type := Fin Z.num ⊕ l.Port

/-- The offset in `x` of a leg at a height parameter. -/
def legOffset (p : l.Port) (σ : ℝ) : ℝ := Z.boxWidth * (centredPlace l p).1 * (σ * (2 - σ))

/-- The height of a leg above the middle at a height parameter. -/
def legRise (p : l.Port) (σ : ℝ) : ℝ := Z.boxHeight * (σ * (centredPlace l p).2)

/-- A point of a strip on the strand with a name. -/
def OnStrand (z : Point) : Z.Strand → Prop
  | .inl i => z = Z.other i (z 1)
  | .inr p => ∃ σ ∈ Icc (0 : ℝ) 1, z = Z.centre + !₂[Z.legOffset p σ, Z.legRise p σ, 0]

/-- The half band `r`, the mesh `g` and the errors `ρ` beside the coupon and `μ` on the legs are
small against the margins of the strip. -/
structure IsScale (r g ρ μ : ℝ) : Prop where
  gap_pos : 0 < g
  gap_lt : 6 * g < r
  add_lt : r + 3 * g + 2 * ρ < Z.radius
  error_pos : 0 < ρ
  legError_pos : 0 < μ
  other_apart : ∀ i j, i < j → ∀ y ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius),
    8 * ρ < Z.other j y 0 - Z.other i y 0
  other_beside : ∀ i, ∀ y ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius),
    Z.halfWidth + 8 * ρ < |Z.other i y 0 - Z.centre 0|
  other_slow : ∀ i, ∀ y ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius),
    ∀ y' ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius),
      |y' - y| ≤ g → |Z.other i y' 0 - Z.other i y 0| < ρ
  leg_inside : ∀ p, ∀ σ ∈ Icc (0 : ℝ) (2 * Z.radius / Z.boxHeight),
    |Z.legOffset p σ| + 8 * μ < Z.halfWidth
  leg_apart : ∀ p q : l.Port, (centredPlace l p).2 = (centredPlace l q).2 →
    (centredPlace l p).1 < (centredPlace l q).1 →
      8 * (μ + 2 * g * Z.boxWidth / Z.boxHeight) <
        Z.boxWidth * ((centredPlace l q).1 - (centredPlace l p).1)

/-- Over one mesh the angle turns little, and so little near the middle `y₀` that turned legs stay
near their places. -/
def IsSlow (g μ y₀ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ s s', |s' - s| ≤ g → |φ s' - φ s| ≤ 1 / 16 ∧
    16 * Real.pi * Z.halfWidth * |φ s' - φ s| ≤ μ * (2 * |s - y₀| / Z.boxHeight)

/-- An angle of turns round the middle that is so slow on the mesh `g` that turned legs keep
their order: it is nought near the middle and whole turns near the ends of the band. -/
structure IsAngle (r g μ : ℝ) (m : ℤ) (y₀ : ℝ) (φ : ℝ → ℝ) : Prop where
  continuous_angle : Continuous φ
  eq_zero : ∀ s, |s - y₀| ≤ 3 * g → φ s = 0
  eq_turns : ∀ s, r - 3 * g ≤ |s - y₀| → φ s = m
  slow : Z.IsSlow g μ y₀ φ

end CouponStrip

namespace Strands.Family

variable {K : Strands κ Coupon} (F : K.Family) (s : ℝ) (c : Fin K.numCoupons)

/-- In the band of the strip round the coupon the curves are its strands and legs, nowhere
horizontal, the legs framed along the coupon, and there is no other coupon. -/
structure IsStrip (Z : CouponStrip (K.label c)) : Prop where
  centre_eq : F.coupon c s = Z.centre
  band_subset : Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) ⊆ Ioo (-1 : ℝ) 1
  coupon_notMem : ∀ c', c' ≠ c →
    F.coupon c' s 1 ∉ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius)
  velocity_ne_zero : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    (F.curve e s t).1 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) →
      F.velocity e s t 1 ≠ 0
  exists_strand : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    (F.curve e s t).1 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) →
      ∃ ℓ, Z.OnStrand (F.curve e s t).1 ℓ ∧ ∀ p, ℓ = .inr p →
        (F.curve e s t).2 1 = 0 ∧ (F.curve e s t).2 2 = 0 ∧
          0 < (F.curve e s t).2 0 * frameSign ((K.label c).portEnd p)

end Strands.Family

namespace Layout

variable {S : Shape κ Coupon} (L : Layout S) (c : Fin S.numCoupons)

/-- The segments in the band of half height `r` at the coupon carry names of strands of the strip,
their nodes are within `ρ` resp. `μ` of these, framed to the left, segments of one name do not
share heights, the names go on at the vertices and the legs at the coupon have their names. -/
structure IsTracked (Z : CouponStrip (S.label c)) (r ρ μ : ℝ)
    (name : Fin S.numSegments → Option Z.Strand) : Prop where
  dist_centre : dist (L.coupon c) Z.centre < ρ
  radius_lt : r < 1 - |L.height (.inr c)|
  pass : ∀ a, a ≠ .inr c → |L.height a - L.height (.inr c)| < r →
    ∃ x k₀ k₁, L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ ∧ name k₀ = name k₁
  unique : ∀ h, |h - L.height (.inr c)| < r → h ≠ L.height (.inr c) → ∀ k k' : L.Crossing h,
    name k.1 = name k'.1 → k = k'
  name_below : ∀ j, name ((L.eventAt (.inr c)).below j) = some (.inr (.inl j))
  name_above : ∀ j, name ((L.eventAt (.inr c)).above j) = some (.inr (.inr j))
  isSome_name : ∀ k h, |h - L.height (.inr c)| < r → L.Reaches k h → (name k).isSome
  left : ∀ k h, |h - L.height (.inr c)| < r → L.Reaches k h → ∀ b,
    0 < L.dir k 0 * L.frame k b 1 - L.dir k 1 * L.frame k b 0
  near_other : ∀ k h, |h - L.height (.inr c)| < r → L.Reaches k h → ∀ i, name k = some (.inl i) →
    ∀ b, L.pos (S.node k b) 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) ∧
      |L.pos (S.node k b) 0 - Z.other i (L.pos (S.node k b) 1) 0| < ρ
  near_leg : ∀ k h, |h - L.height (.inr c)| < r → L.Reaches k h → ∀ p, name k = some (.inr p) →
    ∀ b, ∃ σ ∈ Icc (0 : ℝ) (2 * Z.radius / Z.boxHeight),
      L.pos (S.node k b) 1 - L.height (.inr c) = Z.legRise p σ ∧
      |L.pos (S.node k b) 0 - L.coupon c 0 - Z.legOffset p σ| ≤ μ * σ ∧
      |L.pos (S.node k b) 2 - L.coupon c 2| ≤ μ * σ ∧
      16 * |L.frame k b 1| * (|L.dir k 0| + |L.dir k 2| + Z.halfWidth + 1) * (Z.halfWidth + 1) <
        |L.dir k 1| * (L.frame k b 0 * frameSign ((S.label c).portEnd p)) ∧
      8 * |L.frame k b 2| < L.frame k b 0 * frameSign ((S.label c).portEnd p)

end Layout

end Canon.Skein.RibbonLevel

end
