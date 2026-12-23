/-
The coloured Jones polynomials of a knot, read from its skein module.
-/
import Canon.Skein.PeripheralAction
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coloured Jones polynomials from the peripheral action

The longitude of a knot acts on the skein module of the complement. Chebyshev polynomials of it,
applied to the empty link and carried into the 3-sphere, give the coloured Jones polynomials. They
are the invariants of Reshetikhin and Turaev for quantum `sl₂`, up to the sign of the unknot:
`FurtherNotions.ColouredJones.isColouredJones_iff_isLinkValue`.

## Main definitions

* `Skein.IsColouredJones K A n J`: `J` is the `n`-th coloured Jones polynomial of `K` at `A`.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Skein

/-- The `n`-th **coloured Jones polynomial** of a knot `K` at the Kauffman variable `A` is `J`
when, for the action of the boundary torus (there is exactly one), `S_{n-1}` of the longitude
applied to the empty link of the complement is carried by the inclusion to `J` times the empty
link of the 3-sphere, where `S_0 = 1`, `S_1 = x` and `S_{m+1} = x S_m - S_{m-1}`.  That this is the
invariant of Reshetikhin and Turaev, up to the sign of the unknot, is proved in a file of its own:
`FurtherNotions.ColouredJones.isColouredJones_iff_isLinkValue`.

See more: berest-samuelson-double-affine-hecke p.6
Convention: J_n is defined here by the formula of p.6; it is the Reshetikhin–Turaev U_q(sl₂) invariant by Kirby–Melvin, not proved here. This normalisation has no sign (-1)^(n-1): the unknot has (-1)^(n-1) (A^(2n) - A^(-2n))/(A² - A⁻²); n is the dimension, and n = 0 gives 0. -/
def IsColouredJones (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {R : Type*} [CommRing R] (A : Rˣ) (n : ℕ) (J : R) : Prop :=
  ∃ ρ, IsKnotPeripheralAction (R := R) K A ρ ∧
    inclusionToSphere K R A
        (ρ (Polynomial.aeval (QuantumTorus.threaded A detForm (0, 1))
            (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) (KnotSkeinModule.empty K R A)) =
      J • SphereSkeinModule.empty R A

end Skein

end
