/-
The Verlinde numbers are dimensions.
-/
import Canon.Verlinde.ChernSimons.Proofs.CircleReduction

/-!
# The Verlinde numbers are dimensions

The Verlinde numbers of a level are natural numbers, the dimensions of the state spaces of the
category of the quantum group.

## Main results

* `Verlinde.exists_natCast_eq_number`
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ} {s : ℂˣ}
  [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}

/-- The Verlinde number is the dimension of the state space of the category of the level. -/
theorem exists_natCast_eq_number (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (g : ℕ) : ∃ n : ℕ, (n : ℂ) = number C k g := by
  classical
  let _ := Fintype.ofFinite
    (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))
  have := hmod.1.1
  obtain ⟨e, hd, -⟩ := exists_equiv_sMatrix_eq C hC k hs hθ
  have hsum : TensorCat.premodularDim ℂ θ = ((∑ τ ∈ levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2 : ℝ) : ℂ) := by
    rw [hmod.1.premodularDim_eq_sum, ← e.sum_comp, ← Finset.sum_coe_sort (levelWeights C k)]
    simp only [hd, Complex.ofReal_sum, Complex.ofReal_pow]
  refine ⟨Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ
    (Tilting.quantumGroupCategory C (s ^ C.index)) g), ?_⟩
  rw [number_eq_sum_zpow hC, ← Finset.sum_coe_sort (levelWeights C k)]
  refine (hmod.natCast_finrank_unit_hom_tensorPow ℂ
    (D := ((√(∑ τ ∈ levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2) : ℝ) : ℂ)) ?_ g).trans ?_
  · rw [hsum, ← Complex.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun τ _ => sq_nonneg _)]
  · rw [← e.sum_comp]
    simp only [hd]

end Verlinde
