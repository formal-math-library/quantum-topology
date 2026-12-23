/-
Piecewise linear compatibility of complexes in a manifold.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Piecewise linearly compatible complexes

Whitehead proved that any two smooth triangulations of a manifold have a common subdivision, up to a
small change.  For this he changes one of the two complexes piece by piece, until the transition map
between them is piecewise affine everywhere.

## Main definition

* `Published2.SmoothComplex.IsPLCompatibleOn K f L g A`: over the subset `A` of the manifold the
  complexes `K` and `L`, embedded by `f` and `g`, are piecewise linearly compatible.
-/

namespace Published2.SmoothComplex

open Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The simplicial complexes `K` and `L`, embedded in `M` by `f` and `g`, are **piecewise linearly
compatible over** the subset `A` of `M`: the transition maps `g⁻¹ ∘ f` and `f⁻¹ ∘ g` between the
parts of `K` and `L` that lie over `A` are piecewise affine.

The graph of the transition map consists of the pairs `(x, y)` with `f x = g y` in `A`.  Near each
of its points `y` is the value at `x` of one of finitely many affine maps, and so is `x` at `y`.

Original citation: Whitehead, On C¹-complexes.
See more: standard notion (Lurie, Existence of Triangulations (18.937 lecture notes, Lecture 4), Definition 4
(after Whitehead, 1940))
Convention: piecewise affine means locally a selection among finitely many affine maps, as for piecewise linear manifolds (`PL.plGroupoid`); the points of `A` outside one of the complexes do not matter. -/
def IsPLCompatibleOn (K : SimplicialComplex ℝ E) (f : E → M) (L : SimplicialComplex ℝ F)
    (g : F → M) (A : Set M) : Prop :=
  ∀ p : {p : K.space × L.space // f p.1 = g p.2 ∧ f p.1 ∈ A},
    PL.IsAffineSelectionAt (fun q => q.1.1.1) (fun q => q.1.2.1) p ∧
      PL.IsAffineSelectionAt (fun q => q.1.2.1) (fun q => q.1.1.1) p

end Published2.SmoothComplex
