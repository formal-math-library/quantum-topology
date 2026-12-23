/-
Pure braids as string links whose tangent vector is nowhere horizontal, after
Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.3.

Main declaration: `TangleB.IsPureBraidSet`.
-/
import Canon.Tangle.StringLinkSet

open Set

namespace TangleB

/-- `IsPureBraidSet w₀ w₁ h₀ h₁ x K` says that the subset `K` of `ℝ³` is a pure braid on `n`
strands in the box `B = [w₀, w₁] × [-1, 1] × [h₀, h₁]` of unit width, over the points
`pᵢ = (x i, 0, h₁)` of the upper face of `B`: a string link on `n` strings in `B` over these
points at no point of which the tangent vector is horizontal.

The tangent vectors are those of a parametrisation: `K` is the image of a parametrised tangle in
`B` made of `n` intervals whose velocity has a non-zero vertical component at every point of
every interval, the end points included. Every strand then crosses each horizontal plane
transversally.

See more: cdm-vassiliev-book p.29
Convention: the tangent vectors of the strands are the velocities of a parametrisation of `K` by a tangle of `TangleB` in the box `B`, moved by the translation by `(w₀, 0, h₀)`; every such parametrisation has the same tangent lines.
-/
def IsPureBraidSet {n : ℕ} (w₀ w₁ h₀ h₁ : ℝ) (x : Fin n → ℝ) (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsStringLinkSet w₀ w₁ h₀ h₁ x K ∧ ∃ T : TangleB n 0, T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
    K = (fun q => q + (w₀, 0, h₀)) '' T.carrier ∧
    ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0

end TangleB
