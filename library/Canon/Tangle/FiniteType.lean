/-
Vassiliev (finite type) invariants of string links, after Chmutov–Duzhin–Mostovoy, Introduction
to Vassiliev knot invariants, §3.1.3 and §3.8.

Main declaration: `TangleB.IsVassilievStringLinkInvariant`.
-/
import Canon.Tangle.SingularStringLink
import Canon.Tangle.Isotopy
import Mathlib.Algebra.BigOperators.Pi

namespace TangleB

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The function `v` on tangles with `n` arcs, with values in an abelian group, is a Vassiliev
invariant of order at most `d` of the string links over the points `p` in the box of height `h`:
it takes the same value on any two such string links that are isotopic with fixed end points, and
for every singular string link over `p` of height `h` with more than `d` double points and every
complete resolution `T` of it, the alternating sum of the values `v (T ε)`, with the sign
`(-1) ^ m` for a sequence `ε` with `m` entries false, vanishes. This sum is the value on the
singular string link of the extension of `v` by the Vassiliev skein relation, in which a double
point stands for the positive crossing minus the negative crossing. If there are no string links
over `p` of height `h`, as when `h ≤ 0` or the `p i` are not distinct points of the open unit
interval, every function satisfies the condition.

See more: cdm-vassiliev-book p.73
See more: cdm-vassiliev-book p.93
Convention: an invariant of string links is a function on all tangles with `n` arcs and no closed components, of which only the values on the string links over `p` of height `h` matter (if there are none, as for `h ≤ 0`, every function qualifies); equivalence of string links is isotopy with fixed end points.
-/
def IsVassilievStringLinkInvariant (p : Fin n → ℝ) (h : ℝ) (d : ℕ) (v : TangleB n 0 → A) : Prop :=
  (∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.height = h →
    L.FixedEndIsotopic L' → v L = v L') ∧
  ∀ (k : ℕ) (K : SingularStringLink p k) (T : (Fin k → Bool) → TangleB n 0),
    d < k → K.height = h → K.IsResolution T →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0

end TangleB
