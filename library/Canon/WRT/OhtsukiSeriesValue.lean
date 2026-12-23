/-
The Ohtsuki series of an integral homology sphere, as a power series.
-/
import Canon.WRT.OhtsukiSeries

/-!
# The Ohtsuki series of an integral homology sphere

`WRT.IsOhtsukiSeries M o x` relates a power series `x` to an oriented integral homology sphere
`(M, o)`: at the roots of unity of odd prime power order the series converges to a value of the
invariant of Witten, Reshetikhin and Turaev.  This file names the series itself:
`WRT.ohtsukiSeries M o` is the Ohtsuki series
`τ^O(M) = 1 + ∑_{n ≥ 1} λₙ(M) (q - 1)ⁿ` of `(M, o)`, a power series with integer coefficients
whose variable stands for `q - 1`.  It is the series that converges at each of these roots of
unity to the value of the invariant, where the invariant is asked to have one value only.

## Main definitions

* `WRT.ohtsukiSeries.ofValues V`: the power series determined by a family of values `V` at the
  roots of unity of odd prime power order, and `0` if there is none.
* `WRT.ohtsukiSeries M o`: the Ohtsuki series of the oriented integral homology sphere
  `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The power series in `q - 1` with integer coefficients determined by the family of values `V`
at the roots of unity of odd prime power order.  Here `V r A t` says that `t` is a value at the
level `r` for the unit `A`, which stands for a fourth root of the root of unity `ζ = A ^ 4`.
The series is the power series `x` such that for every odd prime `p`, every `e ≠ 0` and every
primitive `4 p ^ e`-th root of unity `A`, the family has exactly one value `t` at the level
`p ^ e` for `A`, and `t` is the value of `x` at `q = A ^ 4`, in the form
`WRT.IsOhtsukiSeries.HasAdicValue x (A ^ 4) t`.  There is at most one such series; when there is
none, the result is the series `0`. -/
noncomputable def ohtsukiSeries.ofValues (V : ℕ → ℂˣ → ℂ → Prop) : PowerSeries ℤ :=
  open Classical in
  if h : ∃ x : PowerSeries ℤ, ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ IsOhtsukiSeries.HasAdicValue x ((A : ℂ) ^ 4) t
  then h.choose else 0

/-- The Ohtsuki series `τ^O(M)` of the oriented integral homology sphere `(M, o)`: the one
power series in `ℤ[[q - 1]]`, its variable standing for `q - 1`, whose value at `q = ζ` in the
completion `ℤ_p[ζ]` of `ℤ[ζ]` is the invariant `τ_ζ(M)` of Witten, Reshetikhin and Turaev, for
every root of unity `ζ` whose order `p ^ e` is a positive power of an odd prime `p`.  In terms
of `WRT.IsValue`: for every primitive `4 p ^ e`-th root of unity `A`, the Kauffman variable, the
invariant of level `p ^ e` of `(M, o)` has exactly one value `t`, and `t` is the limit of the
partial sums of the series at `q = A ^ 4` modulo the powers of `A ^ 4 - 1` in `ℤ[A ^ 4]`.  The
coefficient of the `n`-th power of the variable is the integer `λₙ(M)`.

It is the series `0` when `M` is not an integral homology sphere, and when no power series has
this property.

See more: habiro-unified-wrt p.41
See more: habiro-unified-wrt p.2
See more: habiro-unified-wrt p.45
Convention: the variable of the power series stands for `q - 1`; `ζ = A ^ 4` for the Kauffman variable `A` of `WRT.IsValue`; `ev_ζ(x) = τ_ζ(M)` is read as: `τ_ζ(M)` has one value only and `x` converges to it; `0` off integral homology spheres and when no series has the property; `M` is smooth, `o` an argument. -/
noncomputable def ohtsukiSeries (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) : PowerSeries ℤ :=
  open Classical in
  if Manifold3.IsIntegralHomologySphere (𝓡 3) M then
    ohtsukiSeries.ofValues fun r A t => IsValue r A M o t
  else 0

end WRT
