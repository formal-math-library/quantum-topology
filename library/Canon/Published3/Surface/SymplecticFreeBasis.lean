/-
Free generators of the group of a bordered surface that give a symplectic basis of its homology.
-/
import Canon.HomologyCylinder.Surface
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Free bases that correspond to symplectic bases

The fundamental group `π` of a surface of genus `g` with one boundary circle is free of rank `2g`,
and its free generators are often chosen so that their homology classes form a symplectic basis for
the intersection form.

## Main definition

* `Published3.IsSymplecticFreeBasis S b`: the homology classes of the free basis `b` of `π` are a
  symplectic basis.
-/

namespace Published3

variable {g : ℕ} (S : Surface.OneBoundary g)

/-- The free basis `x_1, …, x_g, y_1, …, y_g` of the group `π = π₁(Σ, *)` of a surface with one
boundary circle **corresponds to a symplectic basis** of `H = H₁(Σ; ℤ)`: the intersection form takes
the value `1` at the classes of `(x_i, y_i)`, the value `-1` at those of `(y_i, x_i)`, and the value
`0` at the classes of every other pair of generators.

See more: garoufalidis-levine-tree-level-invariants p.24
See more: putman-johnson-homomorphism-its p.6
Convention: the index `inl i` stands for `x_i` and `inr i` for `y_i`. -/
def IsSymplecticFreeBasis
    (b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint)) : Prop :=
  ∃ ω, S.IsIntersectionForm ω ∧
    ∀ i j, ω (S.homologyClass (b i)) (S.homologyClass (b j)) = -Matrix.J (Fin g) ℤ i j

end Published3
