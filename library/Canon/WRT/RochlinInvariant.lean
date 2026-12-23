/-
The Rochlin invariant of an integral homology sphere, through its Casson invariant.
-/
import Canon.WRT.CassonInvariant
import Mathlib.Data.ZMod.Defs

/-!
# The Rochlin invariant through the Casson invariant

The Casson invariant `λ(M)` of an integral homology sphere `M` is an integer, and its class
modulo `2` is the Rochlin invariant `χ(M)` of `M`.  The Casson invariant is given by the
relation `WRT.IsCassonValue`, and so the Rochlin invariant is given by a relation as well.

## Main definitions

* `WRT.IsRochlinValue.IsReduction l c`: the rational number `l` is an integer, and `c` is its
  class modulo `2`.
* `WRT.IsRochlinValue M o c`: the element `c` of `ℤ/2ℤ` is a value of the Rochlin invariant
  `χ(M) = λ(M) mod 2` of the oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The rational number `l` is an integer `n`, and `c` is the class of `n` modulo `2`. -/
def IsRochlinValue.IsReduction (l : ℚ) (c : ZMod 2) : Prop :=
  ∃ n : ℤ, l = n ∧ c = n

/-- The element `c` of `ℤ/2ℤ` is a value of the Rochlin invariant `χ(M)` of the oriented
integral homology sphere `(M, o)`: `M` is an integral homology sphere, closed and connected,
there is a value `l` of the Casson invariant `λ(M)` of `(M, o)`, in the sense of
`WRT.IsCassonValue`, that is an integer, and `c` is the class of this integer modulo `2`; that is,
`c = λ(M) mod 2`.

That the Casson invariant is an integer, and that it depends on the manifold alone, are
theorems; the definition does not use them, and is a relation.

See more: habiro-unified-wrt p.44
Convention: a relation, as `WRT.IsCassonValue` is, which gives the Casson invariant `λ(M)` as a rational number: `c` is the class modulo `2` of a value of `λ(M)` that is an integer; a value that is not an integer gives none; `M` is smooth, `o` an argument. -/
def IsRochlinValue (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (c : ZMod 2) : Prop :=
  Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
    ∃ l : ℚ, IsCassonValue M o l ∧ IsRochlinValue.IsReduction l c

end WRT
