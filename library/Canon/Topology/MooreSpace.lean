/-
Moore spaces: CW complexes whose reduced homology is concentrated in one degree.
-/
import Canon.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Moore spaces

For an abelian group `G` and a natural number `n`, a Moore space `M(G, n)` is a CW complex whose
reduced homology with integer coefficients is `G` in degree `n` and zero in all other degrees,
and which is simply connected when `n > 1`.  The spheres are the Moore spaces `M(ℤ, n)`, and the
cofibre of a map of degree `m` of the `n`-sphere is a Moore space `M(ℤ / m, n)`.  Where spaces are
taken up to suspension, the condition on the fundamental group can be left out: a CW complex whose
reduced homology is `G` in degree `n` and zero in all other degrees becomes a Moore space
`M(G, n + 2)` after two suspensions.

A CW complex is a Hausdorff space with a CW structure on the whole space, in the sense of
Mathlib's `Topology.CWComplex`, and reduced homology is the reduced singular homology
`TopCat.reducedSingularHomology`.

## Main definitions

* `Topology.IsMooreSpace G n X`: the space `X` is a Moore space `M(G, n)`.
-/

namespace Topology

/-- The space `X` is a *Moore space* `M(G, n)`, for an abelian group `G` and a natural number
`n`: `X` is a nonempty CW complex, that is, a Hausdorff space with a CW structure on the whole
space; its reduced singular homology with integer coefficients is isomorphic to `G` in degree
`n` and is zero in every other degree; and `X` is simply connected when `n > 1`.

See more: Friedl, Algebraic Topology I–VI, §47.4, Definition
Convention: the degree n = 0 is allowed, where the group is free, as the two-point space is M(ℤ, 0); the space is asked to be nonempty, since the augmented chain complex of the empty space has no homology in degrees at least 0; for n > 1 the space is simply connected. -/
def IsMooreSpace (G : Type*) [AddCommGroup G] (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ T2Space X ∧ Nonempty (CWComplex (Set.univ : Set X)) ∧
    Nonempty (TopCat.reducedSingularHomology ℤ (TopCat.of X) n ≃+ G) ∧
    (∀ k, k ≠ n → Subsingleton (TopCat.reducedSingularHomology ℤ (TopCat.of X) k)) ∧
    (1 < n → SimplyConnectedSpace X)

end Topology
