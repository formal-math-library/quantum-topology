/-
Stages of disc blocks and their tip regions.
-/
import Canon.TopologicalFour.Tower.FramedPiece
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Disc stages and tip regions

A disc block is a thickened disc plumbed to itself, with as many positive as negative plumbings.
Every plumbing of a stage of disc blocks has a tip circle: it runs on one sheet from the double
point back to it on the other sheet and is pushed to the boundary of the stage, where the corner
at the plumbed square is rounded.  The next storey of a tower is attached along solid tori round
these circles, framed as by the embedded disc that closes the double point loop in the standard
immersed disc.

## Main definitions

* `TopologicalFour.Plumbing.IsDiscStage P`: the plumbed family is a stage of disc blocks.
* `TopologicalFour.Plumbing.thickening P`: the union of the blocks with rounded corners.
* `TopologicalFour.FramedPiece.IsAttachedAtTip C P k`: the piece `C` is attached along the tip
  region of the plumbing `k`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace TopologicalFour

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} {D : ι → FramedPiece M}

namespace Plumbing

variable (P : Plumbing fun i => (D i).tube)

/-- The plumbed disc `b` of the plumbing `k` is orientation preserving, for a fixed orientation
of the plane and the orientation of its surface. -/
def PreservesOrientation (k : Fin P.count) (b : Bool) : Prop :=
  (Manifold.Orientation.ofModel (𝓡 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation).PreservesAt
    (D (P.sheet k b)).surface.orientation (P.chart k b) 0

/-- A **stage of disc blocks**: the pieces are discs, each plumbed to itself at least once and to
no other one, and each with as many positive as negative plumbings.  The tubes of radius `2` have
the same plumbings and no other coincidences, which leaves room to round the corners of the
blocks at the plumbed squares.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3
See more: standard textbooks
Convention: a disc without plumbings is not a disc block here; the sign of a plumbing is read from the plane orientations of its two discs, which agree, so the double point loops preserve orientation; the tubes of radius `2` are part of the data. -/
structure IsDiscStage : Prop where
  /-- The pieces are discs. -/
  genus_zero : ∀ i, (D i).genus = 0
  /-- There are self-plumbings only. -/
  sheet_eq : ∀ k, P.sheet k false = P.sheet k true
  /-- Every disc is plumbed. -/
  exists_plumbing : ∀ i, ∃ k, P.sheet k false = i
  /-- The two discs of a plumbing are oriented alike. -/
  preservesOrientation_iff : ∀ k, P.PreservesOrientation k false ↔ P.PreservesOrientation k true
  /-- Each disc has as many positive as negative plumbings. -/
  card_eq : ∀ i, Nat.card {k // P.sheet k false = i ∧ P.PreservesOrientation k false} =
    Nat.card {k // P.sheet k false = i ∧ ¬ P.PreservesOrientation k false}
  /-- The plumbed discs of radius `2` are pairwise disjoint. -/
  disjoint_chart_two : Pairwise fun p q : Fin P.count × Bool =>
    Disjoint
      ((fun a => (⟨P.sheet p.1 p.2, P.chart p.1 p.2 a⟩ : Σ i, (D i).carrier)) '' closedBall 0 2)
      ((fun a => (⟨P.sheet q.1 q.2, P.chart q.1 q.2 a⟩ : Σ i, (D i).carrier)) '' closedBall 0 2)
  /-- Over a pair of discs of radius `2` base and fibre are exchanged. -/
  tube_eq_two : ∀ k, ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
    ∀ b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (D (P.sheet k false)).tube (P.chart k false a, b) =
        (D (P.sheet k true)).tube (P.chart k true b, a)
  /-- The tubes of radius `2` have no other coincidences. -/
  eq_or_plumbed_two : ∀ x y : Σ i, (D i).carrier × EuclideanSpace ℝ (Fin 2),
    ‖x.2.2‖ ≤ 2 → ‖y.2.2‖ ≤ 2 → (D x.1).tube x.2 = (D y.1).tube y.2 → x = y ∨ ∃ k b,
      ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ∃ a' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          x = ⟨P.sheet k b, P.chart k b a, a'⟩ ∧ y = ⟨P.sheet k (!b), P.chart k (!b) a', a⟩

/-- The points `(r, s)` of `[1, 2]²` on the inner side of the curve that rounds the corner at
`(1, 1)`: the curve leaves each of the two sides of the corner with all derivatives zero. -/
def cornerProfile : Set (ℝ × ℝ) :=
  {p ∈ Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2 |
    expNegInvGlue 1 ≤ expNegInvGlue (2 - p.1) + expNegInvGlue (2 - p.2)}

/-- The filling of the corner of the blocks at a plumbed square, in the coordinates of the square
of radius `2`. -/
def corner (k : Fin P.count) : Set M :=
  (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    (D (P.sheet k false)).tube (P.chart k false p.1, p.2)) ''
      {p | (‖p.1‖, ‖p.2‖) ∈ cornerProfile}

/-- The thickening of a plumbed family with rounded corners: its blocks and the fillings. -/
def thickening : Set M := (⋃ i, (D i).block) ∪ ⋃ k, P.corner k

end Plumbing

namespace FramedPiece

/-- The point of the unit circle of the plane at the angle `t`. -/
def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- The piece `C` is **attached along the tip region** of the plumbing `k` of a disc: the
boundary circle of `C` runs for `t ∈ [0, 1]` along a strip in the disc that joins the two plumbed
discs of radius `2` and avoids the others, at the angle `0` on the boundary of the fibre, and for
`t ∈ [1, 2]` along the rounded corner at the same angles.  The fibre coordinates turn on the strip
by a quarter turn, in the sense that closes up across the corner; this is the framing of the
double point loop by the disc that it bounds in the standard immersed disc.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Cha, Powell, Casson towers and slice links, arXiv:1411.1621
See more: standard textbooks
Convention: the circle is pushed off in the direction `(1, 0)` of the framing and crosses the corner at angles `0`, and its parametrisation and tube are normalised; any two systems of disjoint strips differ by a diffeomorphism of the block fixing the attaching region. -/
def IsAttachedAtTip (C : FramedPiece M) (P : Plumbing fun i => (D i).tube) (k : Fin P.count) : Prop :=
  ∃ (i : ι) (strip : ℝ × ℝ → (D i).carrier) (σ : ℝ) (φ r s : ℝ → ℝ),
    (σ = 1 ∨ σ = -1) ∧
    -- the strip
    ContinuousOn strip (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn strip (Icc 0 1 ×ˢ Icc (-1) 1) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, strip p ∈ (𝓡∂ 2).interior (D i).carrier) ∧
    (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l b, ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
      (⟨i, strip p⟩ : Σ j, (D j).carrier) ≠ ⟨P.sheet l b, P.chart l b a⟩) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, (⟨i, strip (0, x)⟩ : Σ j, (D j).carrier) =
      ⟨P.sheet k false, P.chart k false ((2 : ℝ) • circlePoint (σ * x))⟩) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, (⟨i, strip (1, x)⟩ : Σ j, (D j).carrier) =
      ⟨P.sheet k true, P.chart k true ((2 : ℝ) • circlePoint (-σ * x))⟩) ∧
    -- the quarter turn
    ContinuousOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = σ * (Real.pi / 2) ∧
    -- the rounded corner
    ContinuousOn r (Icc 1 2) ∧ ContinuousOn s (Icc 1 2) ∧
    r 1 = 1 ∧ s 1 = 2 ∧ r 2 = 2 ∧ s 2 = 1 ∧
    (∀ t ∈ Icc (1 : ℝ) 2, r t ∈ Icc (1 : ℝ) 2 ∧ s t ∈ Icc (1 : ℝ) 2 ∧
      expNegInvGlue (2 - r t) + expNegInvGlue (2 - s t) = expNegInvGlue 1) ∧
    -- the tube of the piece over its boundary circle
    ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, C.tube (C.bound (Circle.exp (Real.pi * t)), w) =
        (D i).tube (strip (t, Real.cos (φ t) * w 0 - Real.sin (φ t) * w 1),
          circlePoint (Real.sin (φ t) * w 0 + Real.cos (φ t) * w 1))) ∧
      ∀ t ∈ Icc (1 : ℝ) 2, C.tube (C.bound (Circle.exp (Real.pi * t)), w) =
        (D (P.sheet k false)).tube
          (P.chart k false (r t • circlePoint (σ * w 0)), s t • circlePoint (w 1))

end FramedPiece

end TopologicalFour
