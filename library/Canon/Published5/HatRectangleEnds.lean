/-
The ends of the spaces of holomorphic rectangles that the hat theory counts.
-/
import Canon.Published5.RectangleEnds

/-!
# Ends of rectangles in the hat theory

The triangle maps of the hat theory are associative up to a homotopy that counts the holomorphic
rectangles that avoid the basepoints.  To see this one counts the ends of the one-dimensional spaces
of such rectangles.

## Main definition

* `Published5.IsHatRectangleEnd p b γ`: the curve `γ` is one of these ends.
-/

open scoped Manifold
open HeegaardFloer FloerAnalysis

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Fin 4 → Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K : Fin 4 → Fin 4 → Fin 4 → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {a : Fin 4 → Fin d → Set S} {x y v w : SymmetricProductSpace S d}

/-- The curve `γ` is an **end of a space of rectangles that the hat theory counts**, modelled on the
broken rectangle `b`: the rectangles in the class `φ` avoid the basepoints, the formal dimension of
their space is one, and `γ` is an end of it modelled on `b`.

See more: ozsvath-szabo-holomorphic-disks p.73
See more: ozsvath-szabo-holomorphic-disks p.77
Convention: any curves, endomorphisms and number of basepoints, the source's being those of a Heegaard quadruple with one basepoint and generic complex structures; the index of a class of rectangles is the formal dimension of its space, with the conformal structure of the rectangle; no orientations. -/
def IsHatRectangleEnd {k : ℕ} (p : Fin k → S)
    {φ : RectangleClass (torus (a 0)) (torus (a 1)) (torus (a 2)) (torus (a 3)) x y v w}
    (b : BrokenRectangle 𝓘(ℝ, Fin d → ℂ) P K J (fun i => torus (a i)) x y v w)
    (γ : ℝ → ↥(rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ)) : Prop :=
  IsWFreeRectangle p φ ∧ IsRectangleIndex (a 0) (a 1) (a 2) (a 3) φ 1 ∧ IsRectangleEnd b γ

end Published5
