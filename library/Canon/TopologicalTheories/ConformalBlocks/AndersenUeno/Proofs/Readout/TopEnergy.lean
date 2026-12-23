/-
The energies of top vectors and conformal weights.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTop
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Energy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence

/-!
# The energies of top vectors

A vector of an integrable module killed by the loops vanishing at zero has the conformal weight of
the module as its energy.  The conformal weight of a multiple of a fundamental weight
is read off, and dual weights have one conformal weight.

## Main results

* `FarTopology.ConformalBlocks.sugawaraOperator_zero_of_killed`: the energy.
* `FarTopology.ConformalBlocks.conformalWeight_eq_of_single`: a multiple of a fundamental weight.
* `FarTopology.ConformalBlocks.conformalWeight_eq_of_rev`: dual weights.
-/

noncomputable section

open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- **The energy of a top vector** is the conformal weight. -/
theorem sugawaraOperator_zero_of_killed {w : Weight N K} {v : slModule hN w}
    (hv : ∀ f, VanishesBelow 1 f → ∀ x, op (slRep hN w) f x v = 0) :
    sugawaraOperator hN w 0 v = (conformalWeight w : ℂ) • v := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective w
  obtain ⟨Δ, hΔ, hsing, -⟩ := exists_sugawara_zero_eigenvalue
    (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate
    (isIntegrableModule_slRep hN a) (isSmoothModule_slRep hN _)
  have he : Δ = (conformalWeight (labelEquiv n K a) : ℂ) :=
    smul_left_injective ℂ (isIntegrableModule_slRep hN a).ne_zero
      (hΔ.symm.trans (sugawaraOperator_zero_slHighestVector hN _))
  rw [← he]
  refine hsing v ((currents _ _).mem_singularVectors.2 fun m hm x => ?_)
  exact hv _ (fun k hk => by rw [HahnSeries.coeff_single, if_neg (by omega)]) x

/-- A row `min k j + 1 - (k + 1) (j + 1) / (n + 2)` of the inverse Cartan matrix, summed, twice. -/
theorem two_mul_sum_inverseCartan_row {n : ℕ} (k : Fin (n + 1)) :
    2 * ∑ j : Fin (n + 1),
        (((min k.val j.val + 1 : ℕ) : ℝ) - ((k.val + 1) * (j.val + 1) : ℕ) / ((n + 2 : ℕ) : ℝ)) =
      ((k : ℝ) + 1) * ((n : ℝ) + 1 - k) := by
  have h1 : ∀ m : ℕ, (2 : ℝ) * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = m * (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h2 : ∀ m : ℕ, k.val + 1 ≤ m → (2 : ℝ) * ∑ j ∈ Finset.range m, ((min k.val j + 1 : ℕ) : ℝ) =
      ((k : ℝ) + 1) * (2 * m - k) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.sum_congr rfl (g := fun j => ((j + 1 : ℕ) : ℝ)) (fun j hj => by
        rw [Finset.mem_range] at hj
        rw [min_eq_right (by omega : j ≤ k.val)]), h1]
      push_cast
      ring
    | succ m hm ih =>
      rw [Finset.sum_range_succ, mul_add, ih, min_eq_left (by omega : k.val ≤ m)]
      push_cast
      ring
  rw [Fin.sum_univ_eq_sum_range fun j =>
      ((min k.val j + 1 : ℕ) : ℝ) - ((k.val + 1) * (j + 1) : ℕ) / ((n + 2 : ℕ) : ℝ),
    Finset.sum_sub_distrib, mul_sub, h2 _ (by omega)]
  simp only [Nat.cast_mul, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  rw [mul_left_comm, ← mul_div_assoc, h1]
  push_cast
  field_simp
  ring

/-- The conformal weight of `c` times the fundamental weight at `k`. -/
theorem conformalWeight_eq_of_single {n : ℕ} {w : Weight (n + 2) K} {k : Fin (n + 1)} {c : ℤ}
    (hw : ∀ i : Fin (n + 1), w.1 i = if i = k then c else 0) :
    conformalWeight w =
      ((c : ℝ) ^ 2 * (((k : ℝ) + 1) * (1 - ((k : ℝ) + 1) / ((n : ℝ) + 2))) +
        c * (((k : ℝ) + 1) * ((n : ℝ) + 1 - k))) / (2 * ((K : ℝ) + n + 2)) := by
  rw [conformalWeight, show 2 * ((K : ℝ) + ((n + 2 : ℕ) : ℝ)) = 2 * ((K : ℝ) + n + 2) by
    push_cast; ring, ← two_mul_sum_inverseCartan_row k]
  congr 1
  refine (Fintype.sum_eq_single (k : Fin (n + 2 - 1)) fun i hi => ?_).trans ?_
  · exact Finset.sum_eq_zero fun j _ => by
      rw [hw i, if_neg hi]
      simp
  simp only [hw, if_true, mul_add (_ * (c : ℝ)), Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Fintype.sum_eq_single (k : Fin (n + 2 - 1)) fun j hj => ?_).trans ?_
    · rw [if_neg hj]
      simp
    · rw [if_pos rfl]
      push_cast [min_self]
      ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- Weights with reversed coordinates have one conformal weight. -/
theorem conformalWeight_eq_of_rev {n : ℕ} {w w' : Weight (n + 2) K}
    (h : ∀ i : Fin (n + 1), w.1 i.rev = w'.1 i) : conformalWeight w = conformalWeight w' := by
  rw [conformalWeight, conformalWeight]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  have hcoeff : ∀ a b : Fin (n + 1),
      ((min a.rev.val b.rev.val + 1 : ℕ) : ℝ) - ((a.rev.val + 1) * (b.rev.val + 1) : ℕ) /
          ((n + 2 : ℕ) : ℝ) =
        ((min a.val b.val + 1 : ℕ) : ℝ) - ((a.val + 1) * (b.val + 1) : ℕ) /
          ((n + 2 : ℕ) : ℝ) := fun a b => by
    obtain ⟨a', ha⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 a.isLt)
    obtain ⟨b', hb⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 b.isLt)
    rw [show a.rev.val = a' by rw [Fin.val_rev]; omega,
      show b.rev.val = b' by rw [Fin.val_rev]; omega]
    have hab : (a.val : ℝ) + a' = n ∧ (b.val : ℝ) + b' = n := by
      constructor <;> exact_mod_cast (by omega)
    rcases le_total a.val b.val with hle | hle
    · rw [min_eq_left hle, min_eq_right (by omega : b' ≤ a')]
      push_cast
      field_simp
      linear_combination hab.2 * ((a.val : ℝ) + 1) - hab.1 * ((b' : ℝ) + 1)
    · rw [min_eq_right hle, min_eq_left (by omega : a' ≤ b')]
      push_cast
      field_simp
      linear_combination hab.1 * ((b.val : ℝ) + 1) - hab.2 * ((a' : ℝ) + 1)
  rw [Fin.revPerm_apply, Fin.revPerm_apply, ← h, ← h]
  simp only [Fin.rev_rev]
  congr 2
  exact (hcoeff i j).symm

end FarTopology.ConformalBlocks

end
