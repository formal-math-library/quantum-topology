/-
The SO(3) Reshetikhin–Turaev invariant of closed oriented 3-manifolds with several components.
-/
import Canon.WRT.SO3
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The SO(3) Reshetikhin–Turaev invariant of manifolds with several components

The surgery formula gives the invariant `RT_r` of a closed oriented 3-manifold that is presented
by surgery on a framed link in the 3-sphere; such a manifold is connected.  A closed oriented
3-manifold with several connected components has the product of the invariants of its
components.  This is the form in which `RT_r` is evaluated on the double of a manifold, which is
not connected when the manifold is closed or is itself not connected.

## Main definitions

* `WRT.IsSO3ValueOfComponents r M oM z`: the complex number `z` is the product, over the
  connected components of the oriented manifold `(M, oM)`, of values at level `r` of the SO(3)
  invariant of the components.
-/

open scoped Manifold ContDiff

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The complex number `z` is a value of the SO(3) Reshetikhin–Turaev invariant `RT_r` of the
closed oriented 3-manifold `(M, oM)`, which may have any finite number of connected components,
for an odd integer `r ≥ 3`.

The manifold `M` is the union of pairwise disjoint connected open subsets `U_1, …, U_k`, with
`k ≥ 0`: these are its connected components.  Each component `U_i`, with the orientation
restricted from `M`, has a value `w_i` of the invariant in the sense of `WRT.IsSO3Value`: it is
the result of surgery on a framed link in the 3-sphere, and `w_i` is the number that the surgery
formula attaches to a diagram of such a link at the root of unity `A = exp(π i / r)`, that is at
`q = A² = exp(2π i / r)`.  And `z = w_1 ⋯ w_k`.

So a connected manifold has the values of `WRT.IsSO3Value`, the empty manifold has the value `1`,
and a manifold that is not compact has no value.  For even `r` and for `r < 3` there is no
value.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: a relation, as `WRT.IsSO3Value`, which is the source's invariant of a manifold presented by surgery on a framed link; a manifold with several connected components has the product of the values of its components, and the empty manifold has the value `1`. -/
def IsSO3ValueOfComponents (r : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (z : ℂ) : Prop :=
  Odd r ∧ 3 ≤ r ∧ ∃ (k : ℕ) (U : Fin k → TopologicalSpace.Opens M) (w : Fin k → ℂ),
    (∀ i, IsConnected (U i : Set M)) ∧ (∀ x : M, ∃! i, x ∈ U i) ∧
      (∀ i, IsSO3Value r (U i) (oM.restrictOpens (U i)) (w i)) ∧ z = ∏ i, w i

end WRT
