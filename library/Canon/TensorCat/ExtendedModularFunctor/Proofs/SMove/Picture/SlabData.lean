/-
What the five slabs of the picture ask of its ribbons and coupons.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentArc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Sheared

/-!
# The data of the slabs

Three kinds of data in the coordinates of the slab, before the shear: the three ribbons from a
coupon at an end of the slab to the next but one cut, a ribbon turning at a coupon in the
quarter between them, and the five ribbons of the middle as graphs over the height.

## Main definitions

* `BordismPresentation.ModularFunctor.lowCut`, `highCut`: the cuts bounding the slab of the cup
  and that of the cap.
* `BordismPresentation.ModularFunctor.IsHalfData`: three ribbons from a coupon.
* `BordismPresentation.ModularFunctor.IsArcPiece`: a cup or a cap with a coupon.
* `BordismPresentation.ModularFunctor.IsMiddleData`: the middle.
-/

open RibbonGraphB Set
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The lower cut of the slab of the cup (`top`), resp. of the cap. -/
def lowCut (top : Bool) : ℝ :=
  if top then 1 / 8 else 1 / 2

/-- The upper cut of the slab of the cup (`top`), resp. of the cap. -/
def highCut (top : Bool) : ℝ :=
  if top then 1 / 4 else 3 / 4

/-- Three ribbons of the plane `x = 1 / 2` from a coupon with level bases to a cut: below the
middle up from the lowest slab (`top`), or above it down from the highest.  They keep their order,
the first two in the left half and the last in the right quarter between the cuts, and are framed
to the front at the cuts. -/
structure IsHalfData (top : Bool) (a b : Fin 3 → ℝ) (γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ)
    (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x : Fin 3 → ℝ) : Prop where
  interval : ∀ k, a k < b k
  smooth_ribbon : ∀ k, ∃ U, IsOpen U ∧ Icc (a k) (b k) ⊆ U ∧
    ContDiffOn ℝ ∞ (γ k) U ∧ ContDiffOn ℝ ∞ (ν k) U
  smooth_square : ∀ q ∈ unitSquare, ContDiffAt ℝ ∞ κ q
  centred : ∀ k, ∀ s ∈ Icc (a k) (b k), (γ k s).1 = 1 / 2
  rises : ∀ k, ∀ s ∈ Icc (a k) (b k), 0 < (deriv (γ k) s).2.2
  framed : ∀ k, ∀ s ∈ Icc (a k) (b k), 0 < (ν k s).1
  place : ∀ k, ∀ s ∈ Icc (a k) (b k), (γ k s).2.1 ∈ Ioo (0 : ℝ) 1
  order : ∀ i j, i < j → ∀ s ∈ Icc (a i) (b i), ∀ t ∈ Icc (a j) (b j),
    (γ i s).2.2 = (γ j t).2.2 → (γ i s).2.1 < (γ j t).2.1
  left : ∀ s ∈ Icc (a 1) (b 1), (γ 1 s).2.2 ∈ Icc (lowCut top) (highCut top) →
    (γ 1 s).2.1 < 1 / 2
  right : ∀ s ∈ Icc (a 2) (b 2), (γ 2 s).2.2 ∈ Icc (lowCut top) (highCut top) →
    3 / 4 < (γ 2 s).2.1
  square_centred : ∀ q ∈ unitSquare, (κ q).1 = 1 / 2
  square_level : ∀ q ∈ unitSquare, (κ q).2.2 = (κ (0, q.2)).2.2
  square_rises : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2
  square_across : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (1, 0)).2.1
  square_place : ∀ q ∈ unitSquare, (κ q).2.1 ∈ Ioo (0 : ℝ) 1
  square_outside : ∀ q ∈ unitSquare, (κ q).2.2 ∈ Ioo (0 : ℝ) 1 ∧
    0 < outward top * (arcParam (lowCut top) (highCut top) (!top) - (κ q).2.2)
  strictMono : StrictMono x
  mem : ∀ k, x k ∈ Ioo (0 : ℝ) 1
  attached : ∀ k, γ k (arcParam (a k) (b k) (!top)) = κ (x k, level top)
  face : ∀ k, (γ k (arcParam (a k) (b k) top)).2.2 = arcParam (lowCut top) (highCut top) top
  front : ∀ k, ∀ c ∈ Icc (a k) (b k), ((γ k c).2.2 = lowCut top ∨ (γ k c).2.2 = highCut top) →
    ∀ᶠ s in 𝓝[Icc (a k) (b k)] c, HasFrontFraming (γ k) (ν k) s

/-- A ribbon turning in the quarter `1/2 < y < 3/4` between the cuts and, beside the turn, a
coupon with a ribbon to the same cut. -/
structure IsArcPiece (top : Bool) (a b : Fin 2 → ℝ) (γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ)
    (Q : ℝ × ℝ → ℝ × ℝ × ℝ) (m : ℝ) : Prop extends IsBentArc top a b γ Q m where
  interval : ∀ i, a i < b i
  smooth_ribbon : ∀ i, ∃ U, IsOpen U ∧ Icc (a i) (b i) ⊆ U ∧
    ContDiffOn ℝ ∞ (γ i) U ∧ ContDiffOn ℝ ∞ (ν i) U
  smooth_square : ∃ V, IsOpen V ∧ unitSquare ⊆ V ∧ ContDiffOn ℝ ∞ Q V
  centred : ∀ i, ∀ t ∈ Icc (a i) (b i), (γ i t).1 = 1 / 2
  moving : ∀ i, ∀ t ∈ Icc (a i) (b i), deriv (γ i) t ≠ 0
  framed : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < (ν i t).1
  injective : ∀ i j, ∀ t ∈ Icc (a i) (b i), ∀ t' ∈ Icc (a j) (b j),
    γ i t = γ j t' → i = j ∧ t = t'
  meets : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ q ∈ unitSquare, γ i t = Q q →
    t = arcParam (a i) (b i) (!top) ∧ q.2 = level (arcBase (if top then 0 else 1) i)
  square_injective : InjOn Q unitSquare
  square_immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ Q q)
  square_upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ Q q (0, 1)).2.2
  square_mem : ∀ q ∈ unitSquare, (Q q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
    (Q q).2.2 ∈ Ioo (lowCut top) (highCut top)
  place : ∀ i, ∀ t ∈ Icc (a i) (b i), (γ i t).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
  inside : ∀ i, ∀ t ∈ Icc (a i) (b i), t ≠ arcParam (a i) (b i) top →
    (γ i t).2.2 ∈ Ioo (lowCut top) (highCut top)
  face : ∀ i, (γ i (arcParam (a i) (b i) top)).2.2 = arcParam (lowCut top) (highCut top) top
  upright : ∀ i, (deriv (γ i) (arcParam (a i) (b i) top)).2.2 ≠ 0 ∧
    ∀ᶠ t in 𝓝 (arcParam (a i) (b i) top), (γ i t).1 = 1 / 2 ∧ HasFrontFraming (γ i) (ν i) t
  after_end : (γ 1 (arcParam (a 1) (b 1) (!top))).2.1 < (γ 1 (arcParam (a 1) (b 1) top)).2.1
  attached : ∀ i, ∃ x ∈ Ioo (0 : ℝ) 1,
    Q (x, level (arcBase (if top then 0 else 1) i)) = γ i (arcParam (a i) (b i) (!top)) ∧
      (∃ α : ℝ, ∃ β > 0, -outward (!top) • deriv (γ i) (arcParam (a i) (b i) (!top)) =
        α • fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (1, 0) +
          (β * outward (arcBase (if top then 0 else 1) i)) •
            fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (0, 1)) ∧
      0 < det3 (fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (1, 0))
        (fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (0, 1))
        (ν i (arcParam (a i) (b i) (!top)))

/-- The five ribbons `V`, `X`, `Y`, `Y'`, `X'` of the middle as graphs `p` over the height with
the framings `(1, w, 0)`: layered, in the plane and ordered near the two cuts. -/
structure IsMiddleData (η : ℝ) (p : Fin 5 → ℝ → ℝ × ℝ) (w : Fin 5 → ℝ → ℝ) : Prop where
  margin : 0 < η ∧ η < 1 / 8
  smooth : ∀ i, ContDiffOn ℝ ∞ (p i) (Ioo (1 / 4 - η) (1 / 2 + η)) ∧
    ContDiffOn ℝ ∞ (w i) (Ioo (1 / 4 - η) (1 / 2 + η))
  mem : ∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), p i t ∈ openSquare
  layered : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ i j, i < j → (p i t).2 = (p j t).2 →
    (p j t).1 < (p i t).1
  flat : ∀ i, ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η) ∪ Ioo (1 / 2 - η) (1 / 2 + η),
    (p i t).1 = 1 / 2 ∧ w i t = 0
  order_low : ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η), StrictMono fun i => (p i t).2
  order_high : ∀ t ∈ Ioo (1 / 2 - η) (1 / 2 + η),
    StrictMono fun i => (p (![0, 2, 1, 4, 3] i) t).2

end BordismPresentation.ModularFunctor

end
