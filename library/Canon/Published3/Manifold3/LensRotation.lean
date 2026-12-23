/-
The rotations of `ℂ²` whose quotient of the sphere is a lens space.
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The action of a cyclic group on the 3-sphere

The lens space `L(p, q)` is the quotient of the unit sphere of `ℂ²` by a group of rotations of order
`p`.

## Main definition

* `Published3.lensRotation p q`: the action of `ℤ/p` on `ℂ²` by these rotations.
-/

noncomputable section

namespace Published3

/-- The action of the cyclic group `ℤ/p` on `ℂ²` whose quotient of the unit sphere is the lens space
`L(p, q)`: the generator acts by the **rotation** `(z, w) ↦ (ζ z, ζ ^ q w)`, where
`ζ = exp (2πi/p)`, and so `h` acts by `(z, w) ↦ (ζ ^ h z, ζ ^ (q h) w)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI, §16.2, Example (F); Mnev, Lecture notes on torsions,
arXiv:1406.3705, Definition 1.1; Nicolaescu, Notes on the Reidemeister Torsion
Convention: the rotations are isometries of `ℂ²`, of which one usually takes the restrictions to the sphere; `p` and `q` need not be coprime. -/
def lensRotation (p : ℕ) [NeZero p] (q : ℤ) :
    Multiplicative (ZMod p) →* EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun h := LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    rotation (ZMod.toCircle (![1, (q : ZMod p)] i * h.toAdd))
  map_one' := by
    ext x i
    simp
  map_mul' h k := by
    ext x i
    simp [mul_add, AddChar.map_add_eq_mul]

end Published3
