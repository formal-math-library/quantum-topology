import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Canon.Lie.RootLength
import Canon.QuantumGroup.CartanDatum

/-!
# The invariant form that defines the quantum group of a Lie algebra

The quantum group `U_q(𝔤)` of a simple Lie algebra `𝔤` is written from the Cartan matrix
`a i j` of `𝔤` and from the symmetrizers `d i`, through `q_i = q ^ d i`: a Cartan datum. Both
come from the inner products of the simple roots `α_i`: the symmetrizers are the half square
lengths `d i = (α_i, α_i) / 2`, and `(α_i, α_j) = d i * a i j`, in the form on the dual of the
Cartan subalgebra in which the short roots have square length `2`. That form is induced by an
invariant form on `𝔤`, the one whose Casimir tensor enters the Knizhnik–Zamolodchikov equations
in the Drinfeld–Kohno theorem.

## Main definition

* `QuantumGroup.IsDefiningForm b C B`: `C` is the Cartan datum of the simple Lie algebra with
  Chevalley generators `b`, and `B` is the nondegenerate invariant form in which the simple roots
  have `d i = (α_i, α_i) / 2` and `a i j = 2 (α_i, α_j) / (α_i, α_i)`, with `d i = 1` for a short
  simple root.
-/

namespace QuantumGroup

variable {ι K g : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  {H : LieSubalgebra K g}

/-- The bilinear form `B` is **the invariant form that defines the quantum group** `U_q(𝔤)` of
the Cartan datum `C`, for a simple Lie algebra `𝔤` of finite dimension with Chevalley
generators `h i`, `e i`, `f i`
(a `LieAlgebra.Basis` `b` of Mathlib), where the `h i` span the subalgebra `H` and the `e i` have
the weights `α_i = b.baseSupp i`, linear forms on `H`:

* `C` has the Cartan matrix of the generators, `a i j = α_j (h i)`;
* `H` is a Cartan subalgebra of `𝔤` and the `α_i` are a base of its roots, the simple roots;
* the form `B` on `𝔤` is symmetric, invariant, `B ⁅x, y⁆ z = -B y ⁅x, z⁆`, and nondegenerate;
* in the form `(·, ·)` that `B` induces on the dual of `H` the simple roots have the square
  lengths `(α_i, α_i) = 2 * d i`, with the symmetrizers `d i` of `C`, so `d i = (α_i, α_i) / 2`,
  with which `q_i = q ^ d i`; and the Cartan matrix of `C` is the Cartan matrix of the simple
  roots, `a i j = 2 (α_i, α_j) / (α_i, α_i)`, the value of `α_j` on the coroot of `α_i`
  (the divisor `2 * d i` is not zero), so that `(α_i, α_j) = d i * a i j`;
* some symmetrizer `d i` is `1`: as the symmetrizers are positive integers, the least square
  length of a simple root is `2`, the square length of the short roots.

The number `(α_i, α_j)` is the exponent in the relation `K_i E_j = q ^ (α_i, α_j) E_j K_i` of
the quantum group.

See more: egno-tensor-categories p.120
See more: sawin-roots-of-unity p.6
Convention: EGNO's index order `a i j = α_j(h i) = 2(α_i,α_j)/(α_i,α_i)`, forced by `d i * a i j = d j * a j i` and by the `q_i`-Serre relations at q = 1; the transpose of Sawin p.5 fits neither; short roots: some `d i = 1`; base: of Chevalley generators, which make `H` split; any char 0 field for ℂ. -/
def IsDefiningForm [FiniteDimensional K g] [LieAlgebra.IsSimple K g] (b : LieAlgebra.Basis ι H)
    (C : CartanDatum ι) (B : LinearMap.BilinForm K g) : Prop :=
  (∀ i j, C.cartan i j = b.A j i) ∧ H.IsRootBase b.baseSupp ∧ B.IsSymm ∧ B.lieInvariant g ∧
    B.Nondegenerate ∧
    (∀ i j, H.dualForm B (b.baseSupp i) (b.baseSupp i) = 2 * C.d i ∧
      (C.cartan i j : K) = 2 * H.dualForm B (b.baseSupp i) (b.baseSupp j) /
        H.dualForm B (b.baseSupp i) (b.baseSupp i)) ∧
    ∃ i, C.d i = 1

end QuantumGroup
