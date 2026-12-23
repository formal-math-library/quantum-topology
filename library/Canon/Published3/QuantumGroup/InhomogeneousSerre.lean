/-
The inhomogeneous quantum Serre relation of two elements of an algebra.
-/
import Mathlib.Algebra.Algebra.Basic

/-!
# The inhomogeneous quantum Serre relation

Two generators `x = F_i` and `y = F_j` of a quantum group with `a_ij = -1` satisfy the quantum Serre
relation `x² y - (q + q⁻¹) x y x + y x² = 0`. For the generators of a quantum symmetric pair the
right side is a multiple of `y`. The Kauffman bracket skein algebra of a surface has the same
relation for two simple closed curves that meet once.

## Main definitions

* `Published3.InhomogeneousSerre q c x y`: the relation, with the multiple `c y`.
-/

namespace Published3

/-- The elements `x` and `y` of an algebra satisfy the *inhomogeneous quantum Serre relation*
`x² y - (q + q⁻¹) x y x + y x² = c y` with the unit `q` and the scalar `c`.

See more: kolb-quantum-symmetric-kac p.31
See more: kolb-quantum-symmetric-kac p.32
Convention: `x`, `y`, `q` and `c` stand for `B_i`, `B_j`, `q_i` and `q_i c_i Z_i` in the source's relation for `a_ij = -1` and `τ(i) = i`; `Z_i` is taken to be a scalar, as it is for `X = ∅`, where it is `-1`. -/
def InhomogeneousSerre {k B : Type*} [CommRing k] [Ring B] [Algebra k B] (q : kˣ) (c : k)
    (x y : B) : Prop :=
  x ^ 2 * y - ((q : k) + ((q⁻¹ : kˣ) : k)) • (x * y * x) + y * x ^ 2 = c • y

end Published3
