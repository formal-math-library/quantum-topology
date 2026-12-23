/-
The homology classes of the dual knots of surgeries on doubly primitive knots.
-/
import Canon.Knot.Framing
import Canon.FurtherTheorems.BergeKnots

/-!
# Dual knots of lens space surgeries

If an integral surgery on a knot of the 3-sphere gives a lens space, the core of the new solid torus
is a knot in this lens space, the dual knot.  If the old knot is doubly primitive and lies on a
surface of the slope of the surgery, the dual knot is known once its homology class in the lens
space is.

## Main definitions

* `Published2.DualKnot.HasDualClass K n k`: the `n`-surgery on `K` is a lens space in which the dual
  knot represents `k`.
* `Published2.DualKnot.IsDoublyPrimitiveClass p k`: this holds for some doubly primitive knot and
  `n = p`.
-/

open Metric
open scoped Manifold ContDiff

namespace Published2.DualKnot

/-- The `n`-surgery on the knot `K` of the 3-sphere is a lens space `L(|n|, q)` in which the dual
knot `K'` of `K` has **homology class** `k`: it is homologous to `k` times the core of one of the
two solid tori of the lens space.

See more: greene-lens-space-realization p.3
Convention: `k` counts modulo `n`, for some direction of the dual knot and either of the two solid tori of the lens space; so with `k` also `-k` is such a class. -/
def HasDualClass (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n k : ℤ) :
    Prop :=
  ∃ (T : Knot.Tube K) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (K' : Knot.Link (𝓡 3) M 1) (q : ℤ) (h : M ≃ₜ Manifold3.LensSpace n.natAbs q),
    T.HasFraming 0 n ∧ FurtherTheorems.BergeKnots.IsDualKnot T K' ∧ IsCoprime n q ∧
      FurtherTheorems.BergeKnots.HasCoreClass (fun t => h (K' 0 t)) k

/-- The integer `k` is the class of the **dual of a doubly primitive knot** in a lens space of order
`p`: some doubly primitive knot of the 3-sphere has a lens space as its `p`-surgery, and its dual
knot, a Berge knot of this lens space, has homology class `k`.

See more: greene-lens-space-realization p.3 ; greene-lens-space-realization p.2
Convention: as on p.2, `p` is any positive integer for which the surgery is a lens space, also where it is not the framing of a Heegaard surface through the knot; all doubly primitive knots are admitted, not only those of Berge's list. -/
def IsDoublyPrimitiveClass (p : ℕ) (k : ℤ) : Prop :=
  ∃ B : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    Knot.IsDoublyPrimitive B ∧ HasDualClass B p k

end Published2.DualKnot
