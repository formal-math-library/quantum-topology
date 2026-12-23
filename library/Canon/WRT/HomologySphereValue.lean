/-
The invariant of Witten, Reshetikhin and Turaev of an integral homology sphere at a root of unity.
-/
import Canon.WRT.Invariant
import Canon.Manifold3.HomologySphere

/-!
# The invariant of Witten, Reshetikhin and Turaev of an integral homology sphere

For an integral homology sphere `M` the `sl₂` invariant of Witten, Reshetikhin and Turaev at a
root of unity `ζ` is a number `τ_ζ(M)` that depends on `ζ` alone: the invariant of a closed
oriented 3-manifold at a root of unity of order `r ≥ 2` is formed with a fourth root of `ζ` that
is a primitive `4r`-th root of unity, and on integral homology spheres all these fourth roots
give the same number.  At `ζ = 1` the number is `1` by convention.

The invariant of a closed oriented 3-manifold is the relation `WRT.IsValue`, so the notion here
is a relation as well: a number is a value of `τ_ζ(M)` when it is a value of the invariant of `M`
at the level given by the order of `ζ`, formed with such a fourth root of `ζ`.

## Main definitions

* `WRT.IsHomologySphereValue ζ M o τ`: the number `τ` is a value of the invariant `τ_ζ(M)` of the
  integral homology sphere `M`, oriented by `o`, at the root of unity `ζ`.
-/

open scoped Manifold ContDiff

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `τ` is a value of the invariant `τ_ζ(M)` of Witten, Reshetikhin and Turaev of the
integral homology sphere `M`, with the orientation `o`, at the complex root of unity `ζ`.

In full: `M` is an integral homology 3-sphere.  If `ζ = 1`, the only value is `1`.  The other
values are those of the invariant of a level `r ≥ 2` of the oriented manifold `(M, o)`, the
relation `WRT.IsValue r A M o`, formed with a primitive `4r`-th root of unity `A` whose fourth
power is `ζ`; then `ζ` is a root of unity of order `r`.  The invariant `τ_r(M)` of the sources is
the case `ζ = exp(2πi/r)`.

See more: habiro-unified-wrt p.1
See more: habiro-unified-wrt p.1
See more: habiro-unified-wrt p.36
Convention: a relation, as the existence of a surgery link, the independence of the link and the independence of the fourth root of `ζ` are theorems; the fourth root is the variable `A` of the Kauffman bracket, the source's `ζ^{1/4}` being `-A`, which is a primitive `4r`-th root of unity with the same fourth power; for `ζ = 1` the value `1` is given outright, with no surgery link; a number `ζ` that is no root of unity, and a manifold that is no integral homology sphere, have no value. -/
def IsHomologySphereValue (ζ : ℂ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (τ : ℂ) : Prop :=
  Manifold3.IsIntegralHomologySphere I M ∧
    ((ζ = 1 ∧ τ = 1) ∨
      ∃ (r : ℕ) (A : ℂˣ), 2 ≤ r ∧ IsPrimitiveRoot (A : ℂ) (4 * r) ∧ (A : ℂ) ^ 4 = ζ ∧
        IsValue r A M o τ)

end WRT
