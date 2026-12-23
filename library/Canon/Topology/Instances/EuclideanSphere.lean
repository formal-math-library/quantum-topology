import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-- The `n`-sphere `Sⁿ` as a based space: the one-point compactification of the Euclidean space
`ℝⁿ`, paired with its basepoint, the added point at infinity `∞`.
See more: schwede-symmetric-spectra p.6
Convention: the sphere is given in the form of the source's lines, the one-point compactification of `ℝⁿ` based at `∞`; stereographic projection identifies it with the set of the unit vectors of `ℝⁿ⁺¹`, the basepoint going to a pole. -/
abbrev EuclideanSpace.onePointSphere (n : ℕ) : (X : TopCat.{0}) × X :=
  ⟨TopCat.of (OnePoint (EuclideanSpace ℝ (Fin n))), OnePoint.infty⟩
