import Canon.Other.Proofs.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Embedding
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.WeightForm
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The quasi-R-matrix

For each degree `ν` the component `Θ_ν` in `U⁻ ⊗ U⁺` of the quasi-R-matrix of a symmetrisable
Cartan datum, and the operator `Θ = ∑_ν Θ_ν` on the tensor product of a module with an integrable
highest weight module, where the sum is finite on each vector.

The normalisation is the one with `Θ Δ(u) = Δ̄(u) Θ` for the comultiplication
`E_i ↦ E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ↦ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.

## Main definitions

* `Canon.QuantumGroup.quasiRMatrixComponent`
* `Canon.QuantumGroup.quasiRMatrixAction`
-/

noncomputable section

open TensorProduct

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- The homomorphism `f → U_q` with `θ_i ↦ E_i`. -/
def toPositivePart (D : CartanDatum I) :
    NegativeHalf D →ₐ[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  lift QuantumGroup.E fun _ _ h => QuantumGroup.quantumSerre_E h

/-- The canonical element of the form on `f_ν`: the sum of `b ⊗ b*` over a basis and its dual. -/
def canonicalElement (D : CartanDatum I) (ν : I →₀ ℕ) :
    NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D :=
  TensorProduct.map (weightSpace ν).subtype
    ((weightSpace ν).subtype ∘ₗ
      (LinearEquiv.ofBijective (weightFormDual D ν) (weightFormDual_bijective ν)).symm.toLinearMap)
    (coevaluation (RatFunc ℚ) (weightSpace (D := D) ν) 1)

end NegativeHalf

namespace QuantumGroup

open NegativeHalf (toQuantumGroup toPositivePart canonicalElement)

/-- The degree `ν` component `Θ_ν = ∏_i (-q_i⁻¹)^(ν_i) ∑_b b⁻ ⊗ b*⁺` of the quasi-R-matrix, the
sum over a basis of `f_ν` and its dual basis for Lusztig's form, `x⁻` and `x⁺` the images of `x`
in the negative and the positive part.



-/
def quasiRMatrixComponent (D : CartanDatum I) (ν : I →₀ ℕ) :
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  (ν.prod fun i m => (-(((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ m) •
    TensorProduct.map (toQuantumGroup D.rootLattice).toLinearMap (toPositivePart D).toLinearMap
      (canonicalElement D ν)

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  (ρ : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M) (n : I → ℕ)

/-- The component `Θ_ν` as an operator on `M ⊗ V(λ)`. -/
def quasiRMatrixTerm (ν : I →₀ ℕ) :
    Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] HighestWeightModule D n) :=
  Module.endTensorEndAlgHom (R := RatFunc ℚ) (S := RatFunc ℚ) (A := RatFunc ℚ)
    (Algebra.TensorProduct.map ρ
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (HighestWeightModule D n))
      (quasiRMatrixComponent D ν))

lemma quasiRMatrixTerm_eq_zero {ν μ : I →₀ ℕ} (h : ¬ ν ≤ μ) (x : M)
    {v : HighestWeightModule D n} (hv : v ∈ degreeSpace D n μ) :
    quasiRMatrixTerm ρ n ν (x ⊗ₜ v) = 0 := by
  rw [quasiRMatrixTerm, quasiRMatrixComponent, map_smul, map_smul, LinearMap.smul_apply,
    canonicalElement]
  refine smul_eq_zero_of_right _ ?_
  generalize coevaluation (RatFunc ℚ) (NegativeHalf.weightSpace (D := D) ν) 1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul a φ =>
    set b := (LinearEquiv.ofBijective (NegativeHalf.weightFormDual D ν)
      (NegativeHalf.weightFormDual_bijective ν)).symm φ
    have key : ∀ y ∈ NegativeHalf.weightSpace (D := D) ν, toPositivePart D y • v = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl, rfl⟩ := hy
        rw [map_list_prod, List.map_map]
        rw [show ⇑(toPositivePart D) ∘ NegativeHalf.theta =
            fun i => (E i : QuantumGroup D.rootLattice qVar) from
          funext fun i => NegativeHalf.lift_theta _ _ i]
        exact prod_E_smul_eq_zero w hv h
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, smul_assoc, ha, smul_zero]
    exact (congrArg ((ρ (toQuantumGroup D.rootLattice (a : NegativeHalf D)) x) ⊗ₜ[RatFunc ℚ] ·)
      (key _ b.2)).trans (TensorProduct.tmul_zero _ _)

lemma finite_quasiRMatrixTerm (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    (Function.support fun ν => quasiRMatrixTerm ρ n ν z).Finite := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    exact (ha.union hb).subset (Function.support_add _ _)
  | tmul x v =>
    refine Submodule.iSup_induction _ (motive := fun v : HighestWeightModule D n =>
        (Function.support fun ν => quasiRMatrixTerm ρ n ν (x ⊗ₜ v)).Finite)
      (show v ∈ ⨆ μ, degreeSpace D n μ by rw [iSup_degreeSpace]; trivial) (fun μ w hw => ?_)
      (by simp) fun a b ha hb => by
        simp only [TensorProduct.tmul_add, map_add]
        exact (ha.union hb).subset (Function.support_add _ _)
    classical
    refine (Finset.Iic μ).finite_toSet.subset fun ν hν => ?_
    simp only [Finset.coe_Iic, Set.mem_Iic]
    by_contra h
    exact hν (quasiRMatrixTerm_eq_zero ρ n h x hw)

/-- The quasi-R-matrix `Θ = ∑_ν Θ_ν` acting on `M ⊗ V(λ)`, for a representation `ρ` on `M`; on
each vector all but finitely many terms vanish, as the second factor is a highest weight module.


-/
def quasiRMatrixAction : Module.End (RatFunc ℚ) (M ⊗[RatFunc ℚ] HighestWeightModule D n) where
  toFun z := ∑ᶠ ν, quasiRMatrixTerm ρ n ν z
  map_add' a b := by
    simp only [map_add]
    exact finsum_add_distrib (finite_quasiRMatrixTerm ρ n a) (finite_quasiRMatrixTerm ρ n b)
  map_smul' c z := by
    simp only [map_smul, RingHom.id_apply, smul_finsum]

end QuantumGroup

end Canon

end
