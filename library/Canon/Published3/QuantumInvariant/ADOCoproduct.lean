/-
The generator `F` on a tensor product of highest weight modules, as a matrix.
-/
import Canon.Agreement.Hopf.Integral
import Canon.QuantumGroup.UnrolledHopf
import Canon.QuantumGroup.UnrolledSimple
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The generator `F` on tensor products of the modules `V_α`

The coloured link invariants of Akutsu, Deguchi and Ohtsuki are computed on tensor products
`V_(α_0) ⊗ ⋯ ⊗ V_(α_(m-1))` of highest weight modules of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)`.  A state `s`, which gives an index `s j < r` to each factor, stands for the
basis vector `v_(s 0) ⊗ ⋯ ⊗ v_(s (m-1))`.

## Main definitions

* `Published3.ADO.coproductF r α`: the matrix of `F` in the basis of the states.
-/

noncomputable section

namespace Published3.ADO

open QuantumGroup QuantumGroup.UnrolledSl2

/-- The matrix of the generator `F` on the tensor product `V_(α_0) ⊗ ⋯ ⊗ V_(α_(m-1))` of highest
weight modules of the unrolled quantum group at level `r`, on which an element of the algebra acts
through its iterated coproduct.  The rows and the columns are indexed by the states: the state `s`
is the basis vector `v_(s 0) ⊗ ⋯ ⊗ v_(s (m-1))`, where `v_0, …, v_(r-1)` is the basis of `V_α` with
`F v_j = v_(j+1)`.  As `Δ(F) = K⁻¹ ⊗ F + F ⊗ 1`, the generator acts by the sum over the factors of
`K⁻¹ ⊗ ⋯ ⊗ K⁻¹ ⊗ F ⊗ 1 ⊗ ⋯ ⊗ 1`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the colours `α_j` are any complex numbers, the modules of the source being those with `α_j` outside `ℤ ∖ r ℤ`; on the empty tensor product, which is `ℂ`, the algebra acts through the counit. -/
def coproductF (r : ℕ) {m : ℕ} (α : Fin m → ℂ) : Matrix (Fin m → Fin r) (Fin m → Fin r) ℂ :=
  LinearMap.toMatrix (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin r))
    (Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin r))
    (PiTensorProduct.lift
      ((PiTensorProduct.mapMultilinear ℂ (fun _ : Fin m => Fin r → ℂ)
        fun _ => Fin r → ℂ).compLinearMap fun j => (typicalModule r (α j)).obj.ρ.toLinearMap)
      (RefAgreement.iterComul ℂ (UnrolledSl2 ℂ (rootQ r)) m F))

end Published3.ADO
