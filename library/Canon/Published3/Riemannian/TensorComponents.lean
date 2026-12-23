/-
The components of covariant tensor fields in local coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Components of covariant tensor fields

A chart of a manifold of dimension `n` turns a covariant `m`-tensor field into its components,
functions on `ℝⁿ` with `m` indices.

* `Published3.Riemannian.CovariantTensor n m`: the components of a covariant `m`-tensor field.
-/

namespace Published3.Riemannian

/-- The components of a covariant `m`-tensor field in local coordinates on `ℝⁿ`: the function
`S_I` on `ℝⁿ` for every family `I = (i₁, …, iₘ)` of `m` indices. They are the components of the
field `S = ∑ S_I dx^{i₁} ⊗ ⋯ ⊗ dx^{iₘ}`, so that `S_I` is the value of `S` on the coordinate fields
`∂_{i₁}, …, ∂_{iₘ}`.

See more: standard textbooks
Convention: the components are functions on all of ℝⁿ, of which only the values on the domain of the coordinates matter; no smoothness is asked. -/
abbrev CovariantTensor (n m : ℕ) : Type :=
  (Fin m → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ

end Published3.Riemannian
