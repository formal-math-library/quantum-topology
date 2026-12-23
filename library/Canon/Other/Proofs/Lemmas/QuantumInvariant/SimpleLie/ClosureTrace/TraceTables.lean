import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedTwistValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.IntegralFormTrace

/-!
# The tables of quantum traces on the completed core

The quantum trace of the representation of a dominant weight gives a table of values at the
rescaled monomials. It is integral on the even monomials and Laurent on the even part of the mixed
form, so it can stand in a slot of the mixed completion.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 8.14 and Proposition 8.15.

## Main results

* `Canon.FormalQuantumGroup.IsSimpleLattice.isIntegralTable_rootTrace`: the even monomials.
* `Canon.FormalQuantumGroup.IsSimpleLattice.isLaurentTable_rootTrace`: the mixed form.
-/

noncomputable section

namespace Canon.FormalQuantumGroup.IsSimpleLattice

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {n : ℕ}
  {Λ : LatticeRep D (1 : ℂ) d n} {l : I → ℕ} {top : Fin n}
  (hΛ : IsSimpleLattice Λ (fun i => (l i : ℤ)) top) {w : List I} (h : IsStandardData D d w)

include hΛ in
/-- The table of a quantum trace is integral on the even monomials. -/
theorem isIntegralTable_rootTrace :
    IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D)
      fun K => Λ.toMatrixRep.rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 => K) :=
  isIntegralTable_of_linearMap (Λ.toMatrixRep.rootTrace w)
    h.pbwScaleRoot_smul_rootLeg_evenMonomial_mem (pbwScaleRoot_mem D)
    (hΛ.rootTrace_evenMonomial_mem_range h)

include hΛ in
/-- The table of a quantum trace is Laurent on the even part of the mixed form. -/
theorem isLaurentTable_rootTrace :
    IsLaurentTable h (evenMixedMonomial D d w)
      fun K => Λ.toMatrixRep.rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 => K) :=
  isLaurentTable_of_linearMap (Λ.toMatrixRep.rootTrace w) h.exists_X_pow_smul_evenMixedMonomial_mem
    fun _ => hΛ.rootTrace_mem_range h
      (h.mem_integralForm_of_mem_mixedLattice (mixedMonomial_mem _))

end Canon.FormalQuantumGroup.IsSimpleLattice

end
