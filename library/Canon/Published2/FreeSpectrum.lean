/-
Simplicial spheres and the free spectra on pointed simplicial sets.
-/
import Canon.AlgebraicTopology.Quasicategory.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric

/-!
# Free spectra of simplicial sets

A spectrum of simplicial sets is a sequence of pointed simplicial sets with structure maps from the
suspension of each one to the next. The free spectrum on a pointed simplicial set `K` at the level
`n` has `K` at that level and its suspensions above it.

## Main definitions

* `Published2.FreeSpectrum.sphere n`: the simplicial sphere of dimension `n`.
* `Published2.FreeSpectrum.free n`: the free spectra at the level `n`.
-/

universe u

namespace Published2.FreeSpectrum

open CategoryTheory

/-- The **simplicial sphere** `Sⁿ`: the `n`-th smash power of the simplicial circle `Δ[1]/∂Δ[1]`. So
`S⁰` consists of two points, and `Sⁿ` is the cube `Δ[1]ⁿ` with its boundary collapsed to the base
point.

See more: hss-symmetric-spectra p.6 ; schwede-symmetric-spectra p.35 -/
noncomputable def sphere (n : ℕ) : PointedSSet.{u} :=
  PointedSSet.sphere n

/-- The **free spectrum** at the level `n` on a pointed simplicial set `K`, as a functor of `K`: the
spectrum whose level `q` is `S^{q-n} ∧ K` for `q ≥ n` and a point for `q < n`, with the evident
structure maps. A map from it to a spectrum is the same as a pointed map from `K` to the level `n`.

See more: hss-symmetric-spectra p.43 -/
noncomputable def free (n : ℕ) : PointedSSet.{u} ⥤ SSet.Spectrum.{u} :=
  SSet.Spectrum.shiftedFree n

end Published2.FreeSpectrum
