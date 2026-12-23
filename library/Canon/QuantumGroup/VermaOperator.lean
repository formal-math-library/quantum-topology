/-
The action of the generators `E_i` and `K_i` on the negative part, seen as a Verma module.
-/
import Canon.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.BarField

/-!
# The Verma module structure on the negative part

Let `C` be a Cartan datum on `I`, let `f = QuantumGroup.LusztigAlgebraB C` be the negative part of
its quantum group over `ℚ(q)`, and let `λ` be a weight with `⟨h_i, λ⟩ = n i`.  The Verma module
of highest weight `λ` is free of rank one over `f`; identified with `f`, it carries the operators

* `F_i`: left multiplication by `θ_i`;
* `K_i`: the element `x` of weight `λ - ν` is multiplied by `q_i ^ ⟨h_i, λ - ν⟩`, `q_i = q ^ d i`;
* `E_i`: the operator with `E_i 1 = 0` and `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`.

In terms of Lusztig's map `r_i` and of the bar involution of `f`,
`E_i x = (q_i ^ n_i • r_i x - bar (q_i ^ n_i • r_i (bar x))) / (q_i - q_i⁻¹)`.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.vermaTorus C n i`: the operator `K_i`.
* `QuantumGroup.LusztigAlgebraB.vermaRaise C n i`: the operator `E_i`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The operator `K_i` on the negative part `f`, seen as the Verma module of highest weight `λ`
with `⟨h_i, λ⟩ = n i`: it multiplies an element of `f` of weight `ν` by
`q_i ^ (n i) * q ^ (-i·ν) = q_i ^ ⟨h_i, λ - ν⟩`, where `q_i = q ^ d i`. -/
noncomputable def vermaTorus (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • (twist C i).toLinearMap

/-- The operator `E_i` on the negative part `f`, seen as the Verma module of highest weight `λ`
with `⟨h_i, λ⟩ = n i`: with `q_i = q ^ d i`, Lusztig's map `r_i` and the bar involution of `f`,
`E_i x = (q_i ^ n_i • r_i x - q_i ^ (-n_i) • bar (r_i (bar x))) / (q_i - q_i⁻¹)`.
It kills `1` and satisfies `E_i (θ_j x) - θ_j E_i x = δ_ij (K_i x - K_i⁻¹ x) / (q_i - q_i⁻¹)`. -/
noncomputable def vermaRaise (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) where
  toFun x := ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
    (((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • derRight C i x -
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹ • bar C (derRight C i (bar C x)))
  map_add' x y := by
    simp only [map_add, smul_add, smul_sub]
    abel
  map_smul' a x := by
    simp only [bar_smul, map_smul, ratFuncBar_ratFuncBar, RingHom.id_apply, smul_sub,
      smul_comm a]

end LusztigAlgebraB

end QuantumGroup
