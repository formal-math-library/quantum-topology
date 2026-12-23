/-
The unified invariant of Witten, Reshetikhin and Turaev, with values in the Habiro ring.
-/
import Canon.HabiroRing.Basic
import Canon.Manifold3.HomologySphere
import Canon.WRT.Invariant

/-!
# The unified invariant of Witten, Reshetikhin and Turaev

Habiro attaches to an integral homology sphere `M` an element `J_M` of the Habiro ring whose
evaluation at each root of unity `ζ` is the `sl₂` invariant `τ_ζ(M)` of Witten, Reshetikhin and
Turaev.  This file names that interpolation property: an element of the Habiro ring is a unified
invariant of an oriented integral homology sphere when its evaluations are values of `τ` in this
way.  An element of the Habiro ring is determined by its evaluations at the roots of unity, so a
homology sphere for which `τ` has only one value at each root has at most one unified invariant.

## Main definitions

* `WRT.IsUnifiedInvariant.Interpolates V J`: the element `J` of the Habiro ring interpolates a
  family of values at roots of unity given by a relation `V`.
* `WRT.IsUnifiedInvariant M o J`: the element `J` of the Habiro ring is a unified invariant of
  the oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The element `J` of the Habiro ring interpolates the values `V`: for every root of unity `ζ`,
of order `r`, and every primitive `4r`-th root of unity `A` with `A⁴ = ζ`, the evaluation
`ev_ζ(J)` is a value of `V` at the level `r` and the root `A`.  Here `V r A t` says that the
complex number `t` is a value at `(r, A)`. -/
def IsUnifiedInvariant.Interpolates (V : ℕ → ℂˣ → ℂ → Prop) (J : HabiroRingB) : Prop :=
  ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
    IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) → V (orderOf ζ) A (HabiroRingB.eval ζ hζ J)

/-- The element `J` of the Habiro ring is a unified invariant of Witten, Reshetikhin and Turaev
of the oriented integral homology sphere `(M, o)`: the manifold `M` is an integral homology
sphere, and the evaluation of `J` at every root of unity `ζ` is the invariant `τ_ζ(M)`, that is
`ev_ζ(J) = τ_ζ(M)`.  In terms of `WRT.IsValue`: for every root of unity `ζ`, of order `r`, and
every primitive `4r`-th root of unity `A` with `A⁴ = ζ`, the number `ev_ζ(J)` is a value of `τ` of
level `r` of `(M, o)` for the Kauffman variable `A`.

See more: habiro-unified-wrt p.3
Convention: a relation between the oriented homology sphere and the element, since existence is a theorem; `τ_ζ(M) = t` is read as `WRT.IsValue r A M o t`, asked for each primitive `4r`-th root of unity `A` with `A⁴ = ζ`, the Kauffman variable, which is minus the source's fourth root of `ζ`. -/
def IsUnifiedInvariant (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (J : HabiroRingB) : Prop :=
  Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
    IsUnifiedInvariant.Interpolates (fun r A t => IsValue r A M o t) J

end WRT
