/-
The weight system of a Vassiliev invariant of knots.
-/
import Canon.Vassiliev.ChordResolutionMap
import Canon.Lemmas.Vassiliev.InducedFunctional
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The weight system of a Vassiliev invariant

Let `RK` be the free module on the isotopy classes of knots over a commutative ring `R`, with its
Vassiliev filtration `RK = F_0 ⊇ F_1 ⊇ F_2 ⊇ ⋯`, where `F_d` is spanned by the singular knots
with `d` double points, each read as the alternating sum of its resolutions. The canonical map
`φ_d` sends the class of a chord diagram `D` with `d` chords to the class in `F_d / F_{d + 1}` of
a singular knot with chord diagram `D`. A Vassiliev invariant `v` of degree at most `d` vanishes
on `F_{d + 1}`, so it induces a linear map `v̄` on `F_d / F_{d + 1}`, and the weight system of `v`
is the composite `v̄ ∘ φ_d`.

## Main definitions

* `Vassiliev.weightSystemOf R d v`: the weight system `W_v = v̄ ∘ φ_d` of a Vassiliev invariant
  `v` of degree at most `d` with values in `R`, a linear functional on the space of unframed
  chord diagrams of order `d`; `Vassiliev.gradedFunctional R d v` is the map `v̄`.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

variable (R : Type*) [CommRing R] (d : ℕ)

/-- The linear map `v̄` that a Vassiliev invariant `v` of knots of degree at most `d` induces on
the quotient `F_d / F_{d + 1}` of the Vassiliev filtration. The invariant is extended linearly to
the free module `RK` on the isotopy classes of knots and restricted to `F_d`; there it vanishes
on `F_{d + 1}`, so it passes to the quotient. -/
def gradedFunctional (v : invariantsOfOrderLE R 1 d) : GradedPiece R d →ₗ[R] R :=
  Submodule.liftQ _ ((Finsupp.linearCombination R (Quot.lift v.1 v.2.1)).domRestrict
      (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d))
    (submoduleOf_le_ker_domRestrict R v)

/-- The weight system `W_v` of a Vassiliev invariant `v` of knots of degree at most `d` with
values in a commutative ring `R`: the composite `W_v = v̄ ∘ φ_d` of the canonical map
`φ_d : A_d → F_d / F_{d + 1}` (`Vassiliev.chordResolutionMap`) with the linear map
`v̄ : F_d / F_{d + 1} → R` that `v` induces (`Vassiliev.gradedFunctional`). Here `F_d` is the
`d`-th term of the Vassiliev filtration of the free `R`-module `RK` on the isotopy classes of
knots, spanned by the singular knots with `d` double points, and `A_d` is the space of unframed
chord diagrams of order `d`. So `W_v` is a linear functional on `A_d`, and its value at the class
of a chord diagram `D` with `d` chords is the value of `v`, extended to singular knots by the
Vassiliev skein relation, at a singular knot with chord diagram `D`.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
Convention: knots in `ℝ³`, with the same isotopy classes as in `S³`; `v` is given by its values on knots and extended linearly to `RK`; the space `A(S¹;R)^(d)/FI` is presented by chord diagrams with four-term and one-term relations, as in `Vassiliev.chordResolutionMap`. -/
def weightSystemOf (v : invariantsOfOrderLE R 1 d) : Module.Dual R (ReducedSpace.degree R 1 d) :=
  gradedFunctional R d v ∘ₗ chordResolutionMap R d

end Vassiliev

end
