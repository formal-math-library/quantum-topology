import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace

/-!
# Coupons with a clear surrounding

Two intermediate forms on the way to a generic projection: general position of the strands
away from the coupons, and coupons that sit in small rectangles of the plane over which nothing
but their own planar, rising or falling ends passes.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The middle of a coupon. -/
def couponCentre (G : Tangle κ Coupon) (c : Fin G.numCoupons) : Space :=
  G.coupon c (1 / 2, 1 / 2)

/-- The height of the middle of a coupon is none of those of the middle and of the two sides of
another coupon. -/
def HasSeparatedCentres (G : Tangle κ Coupon) : Prop :=
  Pairwise fun c c' => couponCentre G c 1 ≠ couponCentre G c' 1 ∧
    couponCentre G c 1 ≠ G.coupon c' (0, 0) 1 ∧ couponCentre G c 1 ≠ G.coupon c' (0, 1) 1

/-- Around every coupon a rectangle with half sides `ρ c` and `τ c`, the bands of height of
different ones disjoint, contains the projection of the coupon in its interior, and a strand over
it has the depth of the coupon, is not level and stays in the middle half of the width. -/
structure IsClear (G : Tangle κ Coupon) (ρ τ : Fin G.numCoupons → ℝ) : Prop where
  pos : ∀ c, 0 < ρ c ∧ 0 < τ c
  coupon_mem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    |G.coupon c p 0 - couponCentre G c 0| < ρ c / 2 ∧
      |G.coupon c p 1 - couponCentre G c 1| < τ c
  separated : ∀ c c', c ≠ c' → τ c + τ c' < |couponCentre G c 1 - couponCentre G c' 1|
  over : ∀ c e, ∀ t ∈ G.domain e, |G.curve e t 0 - couponCentre G c 0| ≤ ρ c →
    |G.curve e t 1 - couponCentre G c 1| ≤ τ c →
      G.curve e t 2 = couponCentre G c 2 ∧ speed G e t 1 ≠ 0 ∧
        |G.curve e t 0 - couponCentre G c 0| < ρ c / 2

/-- General position of the projection of the strands: finitely many strict extrema and
transversal double points, at distinct heights that are not those of middles of coupons. -/
structure IsGenericStrands (G : Tangle κ Coupon) : Prop where
  regular : IsRegularProjection G
  finite_critical : {a | IsCriticalPoint G a}.Finite
  finite_double : {p : (G.Strand × ℝ) × (G.Strand × ℝ) | IsDoublePoint G p.1 p.2}.Finite
  extremum : ∀ a, IsCriticalPoint G a → ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε,
    speed G a.1 (a.2 - u) 1 * speed G a.1 (a.2 + u) 1 < 0
  transversal : ∀ a b, IsDoublePoint G a b →
    speed G a.1 a.2 0 * speed G b.1 b.2 1 - speed G a.1 a.2 1 * speed G b.1 b.2 0 ≠ 0
  critical_ne : ∀ a a', IsCriticalPoint G a → IsCriticalPoint G a' → a ≠ a' →
    G.curve a.1 a.2 1 ≠ G.curve a'.1 a'.2 1
  double_ne : ∀ a b a' b', IsDoublePoint G a b → IsDoublePoint G a' b' →
    G.curve a.1 a.2 1 = G.curve a'.1 a'.2 1 → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')
  critical_ne_double : ∀ a a' b', IsCriticalPoint G a → IsDoublePoint G a' b' →
    G.curve a.1 a.2 1 ≠ G.curve a'.1 a'.2 1
  critical_ne_centre : ∀ a c, IsCriticalPoint G a → G.curve a.1 a.2 1 ≠ couponCentre G c 1
  double_ne_centre : ∀ a b c, IsDoublePoint G a b → G.curve a.1 a.2 1 ≠ couponCentre G c 1

end Canon.Skein.RibbonTangle
