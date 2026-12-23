import Mathlib.LinearAlgebra.TensorProduct.Defs
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm

/-!
# The terms of the braiding along a simple root

The universal R-matrix of a quantum group is a product of series, one for each positive root, and of
the factor `R₀` that multiplies `v ⊗ w` by `q ^ (x, y)` for `v` of weight `x` and `w` of weight `y`.
The series of a simple root `α_i` is that of quantum `sl₂` at `q_i = q ^ (d i)`. Its `n`-th term,
together with `R₀` and the flip of the two factors, is written here for two weight vectors.

As for `QuantumGroup.IsRMatrixBraiding`, the parameter is `q = s ^ D` for the determinant `D` of the
Cartan matrix, and `q ^ (x, y)` is the power `s ^ (D (x, y))`.

## Main definitions

* `Published3.rMatrixTerm C s i v w n`: the `n`-th term at the weight vectors `v` and `w`.
-/

namespace Published3

open scoped TensorProduct
open _root_.QuantumGroup

/-- The `n`-th term of the series by which the braiding of two modules of the quantum group
`U_q(𝔤)`, given by the universal R-matrix, acts along the simple root `α_i`. For a vector `v` of
weight `x` in `V` and a vector `w` of weight `y` in `W` it is the tensor

`q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}!`
`q ^ (x + n α_i, y - n α_i) F_i ^ n w ⊗ E_i ^ n v`

of `W ⊗ V`, where `q_i = q ^ (d i)`: the term `E_i ^ n ⊗ F_i ^ n` of the R-matrix of quantum `sl₂`
applied to `v ⊗ w`, then the factor `R₀`, which multiplies the tensor of vectors of the weights
`x + n α_i` and `y - n α_i` by `q` to the value of the invariant form, and then the flip.

See more: egno-tensor-categories p.217
Convention: `q = s ^ D` with `D` the determinant of the Cartan matrix, so that `q ^ (x, y)` is an integral power of `s`; the source treats quantum `sl₂`, where `R₀` multiplies vectors of the weights `i`, `j` by `q ^ (i j / 2)`; where `[n]_{q_i}!` is zero, so is the term. -/
noncomputable def rMatrixTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)
    {k : Type*} [Field k] (s : kˣ) {V W : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V] [AddCommGroup W]
    [Module k W] [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] (i : ι) {x y : ι → ℤ}
    (v : weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y)) (n : ℕ) : W ⊗[k] V :=
  let q : kˣ := s ^ C.index
  let qi : kˣ := q ^ C.d i
  ((qi : k) ^ (n * (n - 1) / 2) * ((qi : k) - (qi⁻¹ : kˣ)) ^ n / qFactorial qi n *
      ((s ^ C.scaledWeightForm (x + (n : ℤ) • C.simpleRoot i) (y - (n : ℤ) • C.simpleRoot i) : kˣ) :
        k)) •
    (Uq.F k q (RootDatum.rootLattice C) i ^ n • (w : W)) ⊗ₜ[k]
      (Uq.E k q (RootDatum.rootLattice C) i ^ n • (v : V))

end Published3
