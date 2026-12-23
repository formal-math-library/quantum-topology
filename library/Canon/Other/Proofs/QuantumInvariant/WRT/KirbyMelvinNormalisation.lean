import Canon.Other.Proofs.QuantumInvariant.WRT.Basic
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The Kirby–Melvin normalisation of the SU(2) invariants

Kirby and Melvin weight the sum over the colourings of a framed link by `b ^ n * c ^ σ`, where `n`
is the number of components, `σ` the signature of the linking matrix, `b = √(2/r) sin (π/r)` and
`c = exp (-3πi (r-2) / 4r)`. This is the sum times `x ^ (-n) * y ^ (-σ)` for the numbers `x` and
`y` that Crane, Kauffman and Yetter take from the two unknots with framings `±1`. For rational
homology spheres it is the normalisation by these two unknots; in general it is not, and it is the
one in which the invariant at `r = 4` is a sum over spin structures.
-/

noncomputable section

namespace Canon

/-- The value `τ_r` of a diagram in the normalisation of Kirby and Melvin: `b ^ n * c ^ σ` times
the value with every component coloured by `∑_{i ≤ r-2} [i+1] V_i` at
`q^(1/4) = exp (πi / 2r)`, where `n` is the number of components and `σ` the signature of the
linking matrix.

-/
def LinkDiagram.kirbyMelvinValue (D : LinkDiagram) (r : ℕ) : ℂ :=
  ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) ^ D.numComponents *
    Complex.exp (-(3 * Real.pi * Complex.I * ((r : ℂ) - 2) / (4 * r))) ^
      ((D.positiveIndex : ℤ) - D.negativeIndex) *
    bracketEval (Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r))) (Complex.exp_ne_zero _))
      (D.kirbyJones r)

/-- `x` is the value `τ_r` of a framed link in the normalisation of Kirby and Melvin, computed
from some diagram of it.

-/
def SpatialFramedLink.IsKirbyMelvinValue (L : SpatialFramedLink) (r : ℕ) (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ D : LinkDiagram, D.RepresentsFramed L ∧ x = D.kirbyMelvinValue r

/-- `x` is a value `τ_r` of the oriented manifold in the normalisation of Kirby and Melvin: the
value of some framed link whose surgery is homeomorphic to it, orientations preserved.

-/
def ClosedOrientedManifold.IsKirbyMelvinInvariant (M : ClosedOrientedManifold 3) (r : ℕ)
    (x : ℂ) : Prop :=
  ∃ L : SpatialFramedLink, M.IsPresentedBy L ∧ L.IsKirbyMelvinValue r x

end Canon
