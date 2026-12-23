/-
The projection of the negative part of a quantum group onto an integrable highest weight module.
-/
import Canon.QuantumGroup.IntegrableModule

/-!
# The projection `U⁻ → V(λ)`

Let `V(λ)` be the integrable highest weight module of a dominant weight `λ`, with highest weight
vector `v_λ`.  The negative part `U⁻` of the quantum group, Lusztig's algebra `f` in which `θ_i`
stands for `F_i`, acts on it, and `V(λ) = U⁻ v_λ`.

## Main definition

* `Published3.highestWeightProjection W lam hlam`: the surjection `P ↦ P v_λ` of `U⁻` onto `V(λ)`.
-/

namespace Published3

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]

/-- The projection `π_λ : U⁻ → V(λ)`, `P ↦ P v_λ`, of the negative part of the quantum group over
`ℚ(q)` onto the integrable highest weight module of a dominant weight `λ = lam` of a weight lattice
`W`, where `v_λ` is the highest weight vector.  The negative part is Lusztig's algebra `f`, whose
generator `θ_i` acts on `V(λ)` as `F_i`, and the map is linear over it.

See more: standard notion (Jeong, Kang and Kashiwara, Crystal bases for quantum generalized Kac-Moody algebras,
arXiv:math/0305390, §7 (after Kashiwara, 1991)) -/
noncomputable def highestWeightProjection (W : WeightLattice C P) (lam : P)
    (hlam : W.IsDominant lam) :
    LusztigAlgebraB C →ₗ[LusztigAlgebraB C] IntegrableModule W lam hlam :=
  LinearMap.toSpanSingleton (LusztigAlgebraB C) (IntegrableModule W lam hlam)
    (IntegrableModule.vector W lam hlam)

end Published3
