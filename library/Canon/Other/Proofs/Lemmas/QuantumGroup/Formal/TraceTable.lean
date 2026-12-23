import Canon.Other.Proofs.Lemmas.Algebra.Adic.Sum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.SlotPairing
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra

/-!
# The tables of quantum traces on the rescaled monomials

The table of a representation lists its quantum traces on the rescaled monomials of the core
subalgebra. The trace of an element is the pairing of its coefficients with the table, and a
functional that multiplies the traces over the legs takes on an element of a tensor power of the
core subalgebra the pairing of its coefficients with the tables of the legs.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep.traceTable`: the table.

## Main results

* `Canon.FormalQuantumGroup.MatrixRep.hasAdicSum_rootTrace`: the trace of an element.
* `Canon.FormalQuantumGroup.MatrixRep.legFunctional_eq_tensorPairing`: the functional on the legs.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup.MatrixRep

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {N : ℕ}

/-- The quantum traces of a representation on the rescaled monomials. -/
def traceTable (φ : MatrixRep D.a d N) (K : PBWIndex w) : PowerSeries k :=
  φ.rootTrace w (coreTensorBasis D d w h fun _ : Fin 1 ↦ K)

/-- The table on a rescaled monomial, from the trace on `U_ℏ`. -/
theorem traceTable_eq (φ : MatrixRep D.a d N) (K : PBWIndex w) :
    φ.traceTable h K = X ^ K.degree * HAdic.squareParameter (k := k)
      (φ.balancedTrace w (pbwMonomial D d w K.1 K.2.1 K.2.2)) := by
  simp [traceTable, coreTensorBasis, rootTrace_rootLeg, List.ofFn_succ]

/-- The trace of an element is the pairing of its coefficients with the table. -/
theorem hasAdicSum_rootTrace (φ : MatrixRep D.a d N)
    {c : (Fin 1 → PBWIndex w) → PowerSeries k} {y : RootPower D.a d 1}
    (hy : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) y) :
    HasAdicSum (X : PowerSeries k) (fun K ↦ c (fun _ ↦ K) * φ.traceTable h K)
      (φ.rootTrace w y) := by
  have h' := (hy.map (φ.rootTrace w)).comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  have e : ∀ K, (Equiv.funUnique (Fin 1) (PBWIndex w)).symm K = fun _ ↦ K := fun K ↦
    funext fun j ↦ by simp
  simpa only [Function.comp_def, e, map_smul, smul_eq_mul, traceTable] using h'

variable {n : ℕ} {c : (Fin n → PBWIndex w) → PowerSeries k}

/-- A functional that multiplies the traces over the legs is the pairing with the tables. -/
theorem legFunctional_eq_tensorPairing (hc : IsAdicNull (X : PowerSeries k) c) {S : Type*}
    {size : S → ℕ} (φ : ∀ a, MatrixRep D.a d (size a)) (g : Fin n → S)
    (Φ : RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k)
    (hΦ : ∀ u : Fin n → FormalQuantumGroup D.a d,
      Φ (List.ofFn fun i ↦ rootLeg D.a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ (φ (g i)).balancedTrace w (u i)).prod)
    {x : RootPower D.a d n}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x) :
    Φ x = tensorPairing hc fun i ↦ (φ (g i)).traceTable h := by
  refine eq_tensorPairing hc ?_
  convert hx.map Φ using 2 with J
  rw [map_smul, smul_eq_mul, coreTensorBasis, map_smul, smul_eq_mul, hΦ, List.prod_ofFn, map_prod,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [traceTable_eq]

end Canon.FormalQuantumGroup.MatrixRep

end
