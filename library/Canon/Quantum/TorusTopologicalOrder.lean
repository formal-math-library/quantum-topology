import Canon.Quantum.CommutingProjectors
import Canon.Quantum.LatticeDist
import Canon.Quantum.PartialTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Real.Basic

/-!
# Topological order of commuting projector models on a discrete torus

On the torus `(ℤ/Lℤ)^D` with a qudit at each site, a frustration-free family of commuting
projectors, one in a region given for each site, has topological order up to a length when every
cube below that length hides the state within the ground space from operators on the cube (TQO-1)
and sees in the terms near it all that the ground space forbids on it (TQO-2).

## Main definitions

* `Quantum.torusBall`: the closed balls of the cyclic `ℓ∞` distance.
* `Quantum.torusCube`: the cubes of a given side.
* `Quantum.IsTopologicallyOrdered`: TQO-1 and TQO-2 up to a length.
-/

namespace Quantum

variable {D L d : ℕ} [NeZero L]

/-- The ball of radius `s` about the site `u` of the torus `(ℤ/Lℤ)^D`: the sites at cyclic `ℓ∞`
distance at most `s` from `u`.

See more: standard textbooks -/
def torusBall (u : Fin D → ZMod L) (s : ℕ) : Finset (Fin D → ZMod L) :=
  {v | torusDist u v ≤ s}

/-- The cube of side `ℓ` with corner `u`: the sites `u + k` with every coordinate of `k` among
`0, …, ℓ - 1`, read modulo `L`. For `ℓ ≥ L` it is the whole torus. -/
def torusCube (u : Fin D → ZMod L) (ℓ : ℕ) : Finset (Fin D → ZMod L) :=
  Finset.univ.image fun (k : Fin D → Fin ℓ) i => u i + ((k i : ℕ) : ZMod L)

/-- Topological order of a model on one torus with a term `Q v` for every site `v`, acting on the
region `R v`. The terms are commuting projectors with a common zero vector (zero ground energy,
frustration-free), and satisfy the conditions TQO-1 and TQO-2 at every scale up to `Lstar`. Let `P`
be the projection onto the common kernel of all terms, which is then the ground space of `∑ Q v`,
and for a set `B` of sites let `P_B` be that of the terms whose region lies in `B`, an operator on
`B`. For every cube `A` of side at least one and at most `Lstar`, with `B` the set of sites at
distance at most `r` from `A`: TQO-1, `P O P` is a multiple of `P` for every operator `O` acting
only on `A`; TQO-2, the partial traces of `P` and of `P_B` over the sites outside `A` have the same
kernel, that is, `O P = 0` implies `O P_B = 0` for these operators `O`.

The sources have a term on every square of side two, and `r = 1`. How `Lstar` must grow with the
size of the torus is a condition on a family of tori, put on `Lstar` where such a family is
considered.

See more: bhm-topological-quantum-order p.7
See more: bravyi-hastings-short-proof-stability p.4
Convention: one torus; L* is a parameter, as on p.9, its growth with L being asked where a family is meant. Any D, qudit dimension, regions R (there squares of side 2) and r (there 1), B being the r-neighbourhood of A. Cubes have side ≥ 1, one of side ≥ L is the torus. TQO-2 as on p.7: equal kernels. -/
def IsTopologicallyOrdered (r : ℕ)
    (Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
    (Lstar : ℝ) (R : (Fin D → ZMod L) → Finset (Fin D → ZMod L)) : Prop :=
  IsCommutingLocalProjectors R Q ∧
  localGroundSpace R Q Finset.univ ≠ ⊥ ∧
  ∀ (u : Fin D → ZMod L) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ Lstar →
    let P := (localGroundSpace R Q Finset.univ).starProjection
    let B := (torusCube u ℓ).biUnion (torusBall · r)
    let PB := (localGroundSpace R Q B).starProjection
    (∀ O, support O ⊆ (torusCube u ℓ : Set (Fin D → ZMod L)) → ∃ c : ℂ, P * O * P = c • P) ∧
      LinearMap.ker (Matrix.toLin' (partialTraceOut (torusCube u ℓ) P)) =
        LinearMap.ker (Matrix.toLin' (partialTraceOut (torusCube u ℓ) PB))

end Quantum
