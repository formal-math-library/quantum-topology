/-
Braids with a given permutation as unoriented tangles in a box of unit width, after
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.3.

Main declaration: `TangleB.IsBraidSet`.
-/
import Canon.Tangle.Basic

open Set

namespace TangleB

/-- `IsBraidSet w₀ w₁ h₀ h₁ x σ K` says that the subset `K` of `ℝ³` is a braid on `n` strands
with permutation `σ` in the box `B = [w₀, w₁] × [-1, 1] × [h₀, h₁]` of unit width, over the
points `pᵢ = (x i, 0, h₁)` of the upper face of `B`.

That is: `K` is an unoriented tangle in `B`, the image of a parametrised tangle whose box, moved
by the translation by `(w₀, 0, h₀)`, is `B`; the tangle is made of `n` intervals and has no closed
component; the end points of its `i`-th interval are `pᵢ` and the point `(x (σ i), 0, h₀)` of the
lower face, which lies vertically below `p` with index `σ i`, in either order; and the velocity
has a non-zero vertical component at every point of every interval, the end points included.
The points `pᵢ` are then pairwise different and lie on the open upper edge of `B` in the plane
`y = 0`, and `σ` is determined by `K` and `x`. For `σ = 1` these are the pure braids.

See more: cdm-vassiliev-book p.29
Convention: the points `pᵢ` on the upper face in the plane `y = 0` are given by their first coordinates `x i`; a tangle in `B` is a parametrised tangle of `TangleB`, whose box has a corner at the origin, moved by the translation by `(w₀, 0, h₀)`; the tangent vectors are the velocities of such a parametrisation; no set is a braid unless `w₁ - w₀ = 1`; `n = 0` is allowed; a braid is a subset of `B`, and the equivalence of braids is the equivalence of the tangles that parametrise them, which this predicate does not contain.
-/
def IsBraidSet {n : ℕ} (w₀ w₁ h₀ h₁ : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  w₁ - w₀ = 1 ∧ ∃ T : TangleB n 0, T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
    K = (fun q => q + (w₀, 0, h₀)) '' T.carrier ∧
    (∀ i : Fin n, ({T.arc i 0 + (w₀, 0, h₀), T.arc i 1 + (w₀, 0, h₀)} : Set (ℝ × ℝ × ℝ)) =
      {(x i, 0, h₁), (x (σ i), 0, h₀)}) ∧
    ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0

end TangleB
