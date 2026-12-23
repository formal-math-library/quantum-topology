/-
Whitney rectangles in a symmetric product, their classes, index and multiplicities, and the
holomorphic rectangles of a family of almost complex structures.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Topology.Connected.PathConnected

/-!
# Holomorphic rectangles

A rectangle is the closed unit disk of the complex plane with four marked points on its boundary.
Three of them are the vertices `-i`, `-1` and `i` of the triangle, and the fourth is the point of
the arc between `-1` and `i` with the strip coordinates `(0, h)`, `h > 0`.  Every conformal
structure of the rectangle occurs for exactly one `h`: the rectangle is conformally the strip
`[0, 1] × ℝ` with the points `(0, 0)` and `(0, h)` marked on one edge.  As `h` goes to infinity it
breaks up into two triangles that meet in the vertex between the first and the third edge, and as
`h` goes to zero into two that meet in the vertex between the second and the fourth.

## Main definitions

* `Published5.IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u`, `Published5.RectangleClass`: Whitney
  rectangles and the set `π₂(x, y, v, w)` of their homotopy classes.
* `Published5.IsRectangleMultiplicity`, `Published5.IsWFreeRectangle`,
  `Published5.IsRectangleIndex`: the multiplicity of a class at a point of the surface, the classes
  that avoid the basepoints, and the index of a class.
* `Published5.rectangleModuli`: the holomorphic rectangles in a class, of all conformal structures.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace Published5

/-- The fourth vertex of the rectangle of height `h`: the point of the unit circle with the strip
coordinates `(0, h)`. -/
def fourthVertex (h : ℝ) : ℂ :=
  stripPoint (0, h)

/-- The automorphism of the disk that moves the strip down by `h`: it carries the point with the
strip coordinates `(s, t)` to the one with the strip coordinates `(s, t - h)`. -/
def moveDown (h : ℝ) (z : ℂ) : ℂ :=
  (z - Complex.I * Real.tanh (Real.pi * h / 2)) / (1 + Complex.I * Real.tanh (Real.pi * h / 2) * z)

/-- The automorphism `moveDown h` of the disk followed by the rotation `z ↦ i z`.  It carries the
point with the strip coordinates `(0, h)` to `-i`, the edge before this point to the arc of
non-negative real part and the edge after it to the arc of non-positive real part: so the vertices
`-1`, for `h = 0`, and `fourthVertex h` become incoming ends of the strip. -/
def vertexTurn (h : ℝ) (z : ℂ) : ℂ :=
  Complex.I * moveDown h z

section Classes

variable {X : Type*} [TopologicalSpace X]

/-- The continuous map `u` of the closed unit disk into `X` is a *Whitney rectangle* of height
`h > 0` connecting `x`, `y`, `v` and `w` for the subsets `Tα`, `Tβ`, `Tγ`, `Tδ`: it sends the
vertices `-i`, `-1`, `fourthVertex h` and `i`, which follow one another clockwise, to `x`, `y`, `v`
and `w`, and the edges between them into `Tβ`, `Tγ`, `Tδ` and `Tα`, the last one going from `i`
through `1` to `-i`.  Thus `x`, `y`, `v`, `w` lie where `Tα` and `Tβ`, `Tβ` and `Tγ`, `Tγ` and `Tδ`,
`Tα` and `Tδ` meet.

See more: ozsvath-szabo-holomorphic-disks p.73 ; ozsvath-szabo-holomorphic-disks p.65
Convention: the conformal structure of the rectangle is given by `h > 0`, the vertices being `-i`, `-1`, `i` of the triangle and the point of strip coordinates `(0, h)`; `X` is any space and `Tα`, `Tβ`, `Tγ`, `Tδ` any subsets. -/
def IsWhitneyRectangle (h : ℝ) (Tα Tβ Tγ Tδ : Set X) (x y v w : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  0 < h ∧ ((∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = x) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -1 → u z = y) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = fourthVertex h → u z = v) ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = w) ∧
  (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → u z ∈ Tα) ∧
  ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
    ((z : ℂ).im ≤ 0 → u z ∈ Tβ) ∧
    (0 ≤ (z : ℂ).im → (z : ℂ).im ≤ (fourthVertex h).im → u z ∈ Tγ) ∧
    ((fourthVertex h).im ≤ (z : ℂ).im → u z ∈ Tδ)

/-- The Whitney rectangles of all heights: the pairs of a height and a Whitney rectangle. -/
abbrev WhitneyRectangle (Tα Tβ Tγ Tδ : Set X) (x y v w : X) : Type _ :=
  {p : ℝ × C(Metric.closedBall (0 : ℂ) 1, X) // IsWhitneyRectangle p.1 Tα Tβ Tγ Tδ x y v w p.2}

/-- The set `π₂(x, y, v, w)` of *homotopy classes of Whitney rectangles* connecting `x`, `y`, `v`,
`w` for the subsets `Tα`, `Tβ`, `Tγ`, `Tδ`: two rectangles have one class when a path of Whitney
rectangles connecting these points joins them.

See more: ozsvath-szabo-holomorphic-disks p.65
Convention: the height may vary along the path, so that rectangles of any two conformal structures are compared; plain homotopy classes in every genus, as for triangles. -/
def RectangleClass (Tα Tβ Tγ Tδ : Set X) (x y v w : X) : Type _ :=
  ZerothHomotopy (WhitneyRectangle Tα Tβ Tγ Tδ x y v w)

end Classes

section Symmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The integer `n` is the *multiplicity* `n_p(φ)` of the class `φ` of Whitney rectangles in
`Sym^d(S)` at the point `p` of the surface: some representative of the class is transverse to the
divisor `{p} × Sym^{d-1}(S)`, meets it only over the open disk, and has intersection number `n`
with it.

See more: ozsvath-szabo-holomorphic-disks p.77 ; ozsvath-szabo-holomorphic-disks p.61
Convention: a relation between a class and an integer, as for triangles; for a point off the four families of curves of a quadruple diagram the number does not depend on the representative, which is not part of the definition. -/
def IsRectangleMultiplicity {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)}
    {x y v w : SymmetricProductSpace S d} (p : S) (φ : RectangleClass Tα Tβ Tγ Tδ x y v w) (n : ℤ) :
    Prop :=
  ∃ u : WhitneyRectangle Tα Tβ Tγ Tδ x y v w,
    Quotient.mk _ u = φ ∧ HasMultiplicity SymmetricProductSpace.mk p u.1.2 n

/-- The class `φ` of Whitney rectangles is *`b`-free*: at every basepoint `b i` its multiplicity is
zero, and it has no other multiplicity there.

See more: ozsvath-szabo-holomorphic-disks p.77 ; ozsvath-szabo-holomorphic-disks p.68
Convention: asked at each of the basepoints, where the source has one; that zero is the only multiplicity holds by itself for basepoints off the curves. -/
def IsWFreeRectangle {k : ℕ} {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)}
    {x y v w : SymmetricProductSpace S d} (b : Fin k → S)
    (φ : RectangleClass Tα Tβ Tγ Tδ x y v w) : Prop :=
  ∀ i n, IsRectangleMultiplicity (b i) φ n ↔ n = 0

/-- The integer `μ` is the index of the Whitney rectangle `u` of height `h` in a model `X` of the
symmetric product, with quotient map `q`, for the families `a`, `b`, `c`, `e` of curves.  In a
trivialisation along `u` let `ϑa`, `ϑb`, `ϑc`, `ϑe` be twice the argument of the determinant of a
real basis of the tangent spaces of the tori along the four edges, taken counterclockwise, and `Θx`,
`Θy`, `Θv`, `Θw` the sums of the counterclockwise angles in `(0, π)` from the lines of `a` to those
of `b` at `x`, of `b` to `c` at `y`, of `c` to `e` at `v` and of `a` to `e` at `w`.  Then
`2π (μ - 1) = Δϑa + Δϑe + Δϑc + Δϑb + 2 (Θw - Θx - Θy - Θv)`. -/
def HasRectangleIndex {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (q : (Fin d → S) → X) (a b c e : Fin d → Set S) (h : ℝ) (x y v w : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) : Prop :=
  ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (ϑa ϑb ϑc ϑe : ℝ → ℝ) (Θx Θy Θv Θw : ℝ),
    IsTrivialization u Ψ ∧
    IsBoundaryAngle q a u Ψ (-(Real.pi / 2)) (Real.pi / 2) ϑa ∧
    IsBoundaryAngle q e u Ψ (Real.pi / 2) (fourthVertex h).arg ϑe ∧
    IsBoundaryAngle q c u Ψ (fourthVertex h).arg Real.pi ϑc ∧
    IsBoundaryAngle q b u Ψ Real.pi (3 * Real.pi / 2) ϑb ∧
    IsCornerAngle q a b x Θx ∧ IsCornerAngle q b c y Θy ∧ IsCornerAngle q c e v Θv ∧
    IsCornerAngle q a e w Θw ∧
    2 * Real.pi * (μ - 1) = (ϑa (Real.pi / 2) - ϑa (-(Real.pi / 2))) +
      (ϑe (fourthVertex h).arg - ϑe (Real.pi / 2)) + (ϑc Real.pi - ϑc (fourthVertex h).arg) +
      (ϑb (3 * Real.pi / 2) - ϑb Real.pi) + 2 * (Θw - Θx - Θy - Θv)

/-- The integer `μ` is the *Maslov index* `μ(φ)` of the class `φ` of Whitney rectangles in
`Sym^d(S)` for the families `a`, `b`, `c`, `e` of curves: the expected dimension of the space of the
holomorphic rectangles in the class, of all conformal structures.  It is one more than the index of
the Cauchy-Riemann operator of a fixed rectangle, which is read from a representative as for
triangles.

See more: ozsvath-szabo-holomorphic-disks p.73 ; ozsvath-szabo-holomorphic-disks p.77
Convention: the formal dimension counts the conformal structure, so that the rectangles of index zero are those counted on p.77; a convex plane rectangle has index zero; a relation, as for disks. -/
def IsRectangleIndex (a b c e : Fin d → Set S) {x y v w : SymmetricProductSpace S d}
    (φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) (μ : ℤ) : Prop :=
  ∃ u : WhitneyRectangle (torus a) (torus b) (torus c) (torus e) x y v w,
    Quotient.mk _ u = φ ∧
      HasRectangleIndex SymmetricProductSpace.mk a b c e u.1.1 x y v w u.1.2 μ

end Symmetric

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The *moduli space* `M_J(φ)` of holomorphic rectangles in the class `φ`, for a family `J` of
almost complex structures over the rectangles of all heights: the pairs of a height `h > 0` and a
Whitney rectangle `u` of this height in the class that is smooth inside the disk and satisfies
`du (i) = J_{h,z} (du (1))` at every point `z` there, which for `J_{h,z}` of square `-1` is the
Cauchy-Riemann equation in every direction.  The four vertices leave no automorphism, so that no
quotient is taken.

See more: ozsvath-szabo-holomorphic-disks p.73 ; ozsvath-szabo-holomorphic-disks p.75
Convention: stated for any family of endomorphisms on a manifold and any four subsets; the rectangles are continuous on the closed disk, which at the vertices is the asymptotic condition, and smooth in its interior. -/
def rectangleModuli (J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x)
    {Tα Tβ Tγ Tδ : Set X} {x y v w : X} (φ : RectangleClass Tα Tβ Tγ Tδ x y v w) :
    Set (ℝ × C(Metric.closedBall (0 : ℂ) 1, X)) :=
  {p | ∃ h : IsWhitneyRectangle p.1 Tα Tβ Tγ Tδ x y v w p.2, Quotient.mk _ ⟨p, h⟩ = φ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension p.2) (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) I (diskExtension p.2) z Complex.I =
        J p.1 z (diskExtension p.2 z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension p.2) z (1 : ℂ))}

end Moduli

end Published5

end
