/-
Collars of the boundary tori of a hyperbolic 3-manifold at its cusps.
-/
import Canon.Hyperbolic.Cusp
import Canon.Published3.Topology.Collar

/-!
# Collars at the cusps

Let the interior of a compact 3-manifold `M` with torus boundary be a complete hyperbolic manifold.
Each boundary torus of `M` is then at a cusp of the interior.  A collar of the torus shows this when
it is lifted to hyperbolic space: towards the torus, the lift goes up to the point at infinity of
the cusp.

## Main definition

* `Published3.CuspCollar hg B`: the collars of the boundary torus `B` at a cusp, with coordinates
  and with a lift to hyperbolic space.
-/

open Hyperbolic

open scoped Manifold MatrixGroups

namespace Published3

/-- A **collar of a boundary torus at a cusp**.  The interior of the 3-manifold `M` has the complete
hyperbolic structure `S`, and `g` is a coordinate of hyperbolic 3-space in which the closed horoball
of height one about the point `∞` covers a cusp.  The data are a collar of the boundary torus `B`,
that is a neighbourhood of `B` which is a product of `B` and an interval, with

* coordinates `x` and `y` of the torus, which are real numbers modulo `1`;
* a lift of the collar, without `B` itself, to hyperbolic space: the point with the coordinates `x`
  and `y` at the distance `s` from `B` in the collar has the lift `lift (x, y, s)`, in the
  coordinate `g`.

The heights of the lifts tend to infinity, uniformly, as `s` tends to zero.  So the end of the
interior at the torus `B` is the cusp, and the horoballs about `∞` cover its neighbourhoods.

See more: purcell-hyperbolic-knot-theory p.86 ; purcell-hyperbolic-knot-theory p.106
See more: thurston-gt3m-notes p.114
Convention: the parameter `s` of the collar lies in `[0, 1)`, and the tori on which it is constant need not be horospherical; `M` need not be compact, and its other boundary components are arbitrary. -/
structure CuspCollar {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {S : CompleteStructure ((𝓡∂ 3).interior M)} {g : SL(2, ℂ)} (_hg : S.IsCuspHoroball g)
    (B : Set M) extends Collar B 1 where
  /-- The coordinates of the boundary torus. -/
  torus : Circle × Circle ≃ₜ B
  /-- The lift of the collar, without the boundary torus, to hyperbolic space. -/
  lift : C(ℝ × ℝ × Set.Ioo (0 : ℝ) 1, UpperHalfSpace)
  /-- The lift is over the collar. -/
  proj_lift : ∀ (x y : ℝ) (s : Set.Ioo (0 : ℝ) 1), (S.proj (g • lift (x, y, s)) : M) =
    toFun (torus (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), ⟨s, s.2.1.le, s.2.2⟩)
  /-- The heights tend to infinity towards the boundary torus. -/
  exists_forall_lt : ∀ h : ℝ, ∃ ε > (0 : ℝ), ∀ (x y : ℝ) (s : Set.Ioo (0 : ℝ) 1), s < ε →
    h < (lift (x, y, s)).t

end Published3
