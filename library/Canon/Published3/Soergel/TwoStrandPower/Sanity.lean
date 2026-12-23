/-
Tests for the minimal complex of a power of the crossing on two strands.
-/
import Canon.Published3.Soergel.TwoStrandPower
import Canon.Lemmas.Links3.Soergel.TwoStrandPower
import Canon.Soergel.Bimodule.Sanity

/-!
# Tests for the minimal complex of a power of the crossing

It is homotopy equivalent to the Rouquier complex of `σ^m`. Its first stages are `R`, `B(-1) → R`
and so on, with the stated maps, and `σ^0` and `σ^1` have different complexes.
-/

namespace Published3.TwoStrandPowerSanity

open scoped TensorProduct
open Soergel Soergel.BimoduleComplex TwoStrandPower

variable (k : Type) [CommRing k]

/-- The complex is homotopy equivalent to the Rouquier complex of the braid `σ^m`, where the
crossing is `B(-1) → R`. -/
theorem homotopyEquivalent_rouquierHM (m : ℕ) :
    (rouquierHM k 2 (List.replicate m (0, true))).HomotopyEquivalent (twoStrandPower k m) :=
  (htpyEquiv_twoStrandPower m).homotopyEquivalent

/-- For `m = 0` the differential is zero. -/
theorem d_zero : (twoStrandPower k 0).d = 0 := by
  refine LinearMap.ext fun v => funext fun l => ?_
  exact (sequenceComplex_d_apply _ _ _ _ 0 v l).trans (dif_neg (Nat.not_lt_zero _))

/-- The maps of the complex of `σ^3`: the multiplication, and the multiplications by
`x_0 ⊗ 1 - 1 ⊗ x_0` and by `x_0 ⊗ 1 - 1 ⊗ x_1`. -/
theorem d_three (v : (twoStrandPower k 3).carrier) :
    (twoStrandPower k 3).d v 0 = mulMap k 2 0 (v 1) ∧
      (twoStrandPower k 3).d v 1 = (soergel k 2 0).xl 0 (v 2) - (soergel k 2 0).xr 0 (v 2) ∧
      (twoStrandPower k 3).d v 2 = (soergel k 2 0).xl 0 (v 3) - (soergel k 2 0).xr 1 (v 3) ∧
      (twoStrandPower k 3).d v 3 = 0 := by
  have h := sequenceComplex_d_apply _ _ (isHom_powerMap k) (powerMap_comp_powerMap k) 3 v
  exact ⟨(h 0).trans (dif_pos (by decide)), (h 1).trans (dif_pos (by decide)),
    (h 2).trans (dif_pos (by decide)), (h 3).trans (dif_neg (by decide))⟩

/-- The generator of the term `B(-3)` has internal degree two and homological degree minus two. -/
theorem mem_piece (v : (twoStrandPower k 3).carrier) (h₀ : v 0 = 0) (h₁ : v 1 = 0)
    (h₂ : v 2 = (1 : MvPolynomial (Fin 2) k) ⊗ₜ[invariants k 2 0] (1 : MvPolynomial (Fin 2) k))
    (h₃ : v 3 = 0) : v ∈ (twoStrandPower k 3).piece 2 (-2) := by
  intro l _
  fin_cases l
  · exact h₀ ▸ zero_mem _
  · exact h₁ ▸ zero_mem _
  · have h := BimoduleTests.one_tmul_one_mem_soergel_piece k 2 0
    rw [← h₂, show (-1 : ℤ) = 2 - (2 * ((1 : ℕ) : ℤ) + 1) by norm_num,
      show (0 : ℤ) = -2 - (-1 - ((1 : ℕ) : ℤ)) by norm_num] at h
    exact h
  · exact h₃ ▸ zero_mem _

/-- The complexes of `σ^0` and `σ^1` are not homotopy equivalent: in the tridegree `Q^2` the triply
graded homology has rank two for the first and one for the second. -/
theorem not_homotopyEquivalent_zero_one [Nontrivial k] :
    ¬ (twoStrandPower k 0).HomotopyEquivalent (twoStrandPower k 1) := by
  intro h
  have h0 := (homotopyEquivalent_rouquierHM k 0).finrank_HHH_eq 2 0 0
  have h1 := (homotopyEquivalent_rouquierHM k 1).finrank_HHH_eq 2 0 0
  rw [← h.finrank_HHH_eq, ← h0] at h1
  change Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) 2 0 0) =
    Module.finrank k (HHH (regular k 2) 2 0 0) at h1
  rw [Crossing.finrank_HHH_rouquierHM_crossing, HHH.finrank_regular_eq] at h1
  norm_num [Nat.multichoose] at h1

end Published3.TwoStrandPowerSanity
