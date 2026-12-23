/-
A knot invariant as an invariant of pure braids.
-/
import Canon.Lemmas.Links3.Braid.ShortCircuitMap
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Knot invariants as invariants of pure braids

The short-circuit closure turns a pure braid whose number of strands is odd into a knot.  It is one
map `S` on the union `P_∞` of the groups of these braids, and a knot invariant `v` is pulled back
along it to the invariant `v ∘ S` of pure braids.  A singular pure braid is an element of the group
ring of `P_∞`, the alternating sum of its resolutions, and `v ∘ S` is extended to singular braids by
linearity.

## Main definition

* `Published3.Braid.closureExtension v`: the invariant `v ∘ S` on the group ring `ℤ[P_∞]`.
-/

open scoped Manifold

noncomputable section

namespace Published3.Braid

open _root_.Braid

/-- The short-circuit map `S` from `P_∞` to the set of knot types: its value at `x` is the one knot
type such that the short-circuit closures of `x` are exactly the knots of this type. -/
def shortCircuitMap (x : InfinitePureBraidGroup) : KnotType :=
  have h : ∃ T : KnotType,
      ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsShortCircuitClosure x K ↔ K.knotType = T := (existsUnique_knotType x).exists
  h.choose

variable {A : Type*} [AddCommGroup A]

/-- The knot invariant `v`, with values in an abelian group, as an *invariant of pure braids*: the
pull-back `v ∘ S` along the short-circuit map `S`, on formal sums of pure braids.  It is the additive
map on the group ring of `P_∞`, the union of the groups of pure braids on an odd number of strands,
whose value at a braid `x` is the value of `v` at the knot `S(x)`.

See more: cdm-vassiliev-book p.369
See more: cdm-vassiliev-book p.373
Convention: the case of knots, one component; `v ∘ S` is a function on `P_∞`, and its extension to the group ring by linearity, by which it is evaluated on singular braids, belongs to the definition. -/
def closureExtension (v : KnotType → A) : MonoidAlgebra ℤ InfinitePureBraidGroup →+ A :=
  (Finsupp.linearCombination ℤ (v ∘ shortCircuitMap)).toAddMonoidHom.comp
    (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := InfinitePureBraidGroup)).toAddMonoidHom

end Published3.Braid
