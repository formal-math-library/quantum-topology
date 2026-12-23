/-
The companion skew derivation of the negative part of a quantum group.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigAlgebra

/-!
# The second skew derivation of the negative part of a quantum group

The negative part of the quantum group of a Cartan datum over `ℚ(q)` is taken as Lusztig's
algebra `f`, with `θ_i` for `F_i`.

## Main definition

* `Published3.LusztigAlgebra.companionDer C i`: Kashiwara's skew derivation `e''_i`, the companion
  of `e'_i`.
-/

namespace Published3

namespace LusztigAlgebra

open QuantumGroup QuantumGroup.LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Kashiwara's skew derivation `e''_i` of the negative part `f` of the quantum group, the
companion of `e'_i`: the conjugate `P ↦ bar (e'_i (bar P))` of `e'_i` by the bar involution of
`f`.  It is `ℚ(q)`-linear, with `e''_i (1) = 0` and
`e''_i (θ_j P) = δ_ij P + q^(i·j) θ_j e''_i (P)`.  In the quantum group the two maps give the
commutators with `E_i`:
`E_i P - P E_i = (q_i - q_i⁻¹)⁻¹ (K_i e''_i (P) - K_i⁻¹ e'_i (P))`.

See more: balagovic-kolb-universal-k-matrix p.13
See more: kamnitzer-tingley-crystal-commutor-r-matrix p.8
Convention: `U⁻` is Lusztig's algebra `f`, with `θ_j` for `F_j`; `e'_i` is `LusztigAlgebraB.der C i`; the second source characterises the pair `(e'_i, e''_i)` by the commutator formula, here `e''_i` is given by `e'_i` and the bar involution. -/
noncomputable def companionDer (i : I) : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C where
  toFun P := bar C (der C i (bar C P))
  map_add' P P' := by rw [map_add, map_add, map_add]
  map_smul' a P := by
    rw [LusztigAlgebraB.bar_smul, map_smul, LusztigAlgebraB.bar_smul, ratFuncBar_ratFuncBar,
      RingHom.id_apply]

end LusztigAlgebra

end Published3
