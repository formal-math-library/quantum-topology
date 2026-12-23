/-
The eigenvalues of the meridian map.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The eigenvalues of the meridian map

The meridian map of the Homfly skein of the annulus adds a meridian around every link. Its
eigenvectors `Q_(λ,μ)` are labelled by pairs of partitions; `Published2.MeridianMap.eigenvalue` is
the eigenvalue at `Q_(λ,μ)`, a sum over the contents of the cells.
-/

namespace Published2.MeridianMap

/-- The element `s_(λ,μ)` of a field that belongs to a pair of Young diagrams: with the content
`c(x) = j - i` of the cell `x` in row `i` and column `j`,
`(s - s⁻¹) (v⁻¹ ∑_(x ∈ λ) s^(2 c(x)) - v ∑_(x ∈ μ) s^(-2 c(x))) + (v⁻¹ - v) / (s - s⁻¹)`.
By a theorem of Morton and Hadji it is the eigenvalue of the meridian map of the Homfly skein of the
annulus at the basis element `Q_(λ,μ)`.

See more: morton-samuelson-homflypt-skein-algebra p.17
Convention: `v` and `s` are nonzero elements of any field, the source's with `s² ≠ 1`; for `s² = 1` the last term is 0. -/
noncomputable def eigenvalue {K : Type*} [Field K] (v s : Kˣ) (lam mu : YoungDiagram) : K :=
  ((s : K) - (s : K)⁻¹) *
      ((v : K)⁻¹ * ∑ x ∈ lam.cells, (s : K) ^ (2 * ((x.2 : ℤ) - x.1)) -
        v * ∑ x ∈ mu.cells, (s : K) ^ (-2 * ((x.2 : ℤ) - x.1))) +
    ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)

end Published2.MeridianMap
