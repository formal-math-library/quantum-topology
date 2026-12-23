/-
Adding a deep branch acts linearly on the Schur series.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.OrbitLinear
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Rotation
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.ShrinkInverse
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Coefficients
import Canon.Lemmas.Young.Covers
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Count

/-!
# A deep branch acts linearly

The types of the ideals of `W (y ^ N - x)` are counted, colength by colength, by invariant
functions of the pairs of the ideals of `W`.  Rotation expresses the Schur series of the union by
these types, and a series of an invariant function is linear in the Schur series of `W`.  So the
Schur series of the union are linear in those of `W`.

## Main statement

* `SkeinStructure.PlaneCurve.exists_symSeries_mul_deepBranch`.
-/

open Module Polynomial
open SymmetricFunction (schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The two orders of summation over three numbers with a given sum. -/
theorem sum_range_range_shift {A : Type*} [AddCommMonoid A] (l : ℕ) (G : ℕ → ℕ → ℕ → A) :
    ∑ j ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (j + 1), G t (j - t) (l - j) =
      ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l - k + 1), G k i (l - k - i) := by
  rw [Finset.sum_comm' (t' := Finset.range (l + 1)) (s' := fun t => Finset.Ico t (l + 1))
    (by intro j t; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_Ico_eq_sum_range, show l + 1 - k = l - k + 1 by
    have := Finset.mem_range.1 hk; omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]

/-- The functional of the `k`th part in `Q` of the substitution at one Schur function. -/
def shrinkFunctional (ν : YoungDiagram) (k : ℕ) : MvPolynomial ℕ ℤ →+ ℤ :=
  (Finsupp.applyAddHom ν).comp ((schurBasis ℤ).repr.toAddMonoidHom.comp (shrinkCoeff k))

/-- The invariant function whose series are the parts of one Schur series of the union. -/
def deepFunction (ν : YoungDiagram) (N k d : ℕ) (a : End ℂ (Fin d → ℂ))
    (η : Dual ℂ (Fin d → ℂ)) : ℤ :=
  ∑ t ∈ Finset.range (k + 1), shrinkFunctional ν (k - t) (Gluing.nilFibreValue N t d a η)

/-- A Schur series of the union through the series of invariant functions of `W`. -/
theorem coeff_schurSeries_mul_branchEq {W : Polynomial (PowerSeries ℂ)} (hW : W.Monic) {n N : ℕ}
    (h0 : W.map PowerSeries.constantCoeff = Polynomial.X ^ n) (hN : 2 * n < N)
    (ν : YoungDiagram) (l : ℕ) :
    PowerSeries.coeff l (schurSeries ν (symSeries (W * Gluing.branchEq N))) =
      ∑ k ∈ Finset.range (l + 1),
        PowerSeries.coeff (l - k) (orbitSeries (deepFunction ν N k) W) := by
  have hdeg : W.natDegree = n := Gluing.natDegree_eq_of_map hW h0
  choose K m a η _ hsum using fun j => exists_coeff_orbitSeries_eq_sum W hW j
  have hL : ∀ t i j, shrinkFunctional ν i (PowerSeries.coeff j
      (orbitSeries (Gluing.nilFibreValue N t) W)) = ∑ q, m j q *
        shrinkFunctional ν i (Gluing.nilFibreValue N t _ (a j q) (η j q)) := fun t i j => by
    rw [hsum j _ (Gluing.nilFibreValue_conj N t), map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_zsmul, smul_eq_mul]
  have hR : ∀ k j, PowerSeries.coeff j (orbitSeries (deepFunction ν N k) W) =
      ∑ t ∈ Finset.range (k + 1), shrinkFunctional ν (k - t)
        (PowerSeries.coeff j (orbitSeries (Gluing.nilFibreValue N t) W)) := fun k j => by
    rw [hsum j _ fun d e a η => by simp only [deepFunction, Gluing.nilFibreValue_conj]]
    simp only [hL, smul_eq_mul, deepFunction, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [symSeries_eq_shrinkSeries _ (Gluing.monic_union hW (show N ≠ 0 by omega)), schurSeries,
    PowerSeries.coeff_mk, shrinkSeries, PowerSeries.coeff_mk, map_sum, Finsupp.finsetSum_apply]
  trans ∑ j ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (j + 1), shrinkFunctional ν (l - j)
      (PowerSeries.coeff (j - t) (orbitSeries (Gluing.nilFibreValue N t) W))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_sum, ← Gluing.coeff_typeSeries_mul_branchEq hW (hdeg ▸ h0) (hdeg ▸ hN) j]
    rfl
  · rw [sum_range_range_shift l fun t x y => shrinkFunctional ν y
      (PowerSeries.coeff x (orbitSeries (Gluing.nilFibreValue N t) W))]
    simp only [hR]
    rw [sum_range_range_shift l fun t x y => shrinkFunctional ν x
      (PowerSeries.coeff y (orbitSeries (Gluing.nilFibreValue N t) W))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_range_reflect _ (l - k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show l - k + 1 - 1 - i = l - k - i by omega, show l - k - (l - k - i) = i by omega]

/-- **A deep branch acts linearly on the Schur series.** -/
theorem exists_symSeries_mul_deepBranch (n N : ℕ) (hN : 2 * n < N) (ν : YoungDiagram) :
    ∃ c : YoungDiagram →₀ PowerSeries ℤ, ∀ W : Polynomial (PowerSeries ℂ), W.Monic →
      W.map PowerSeries.constantCoeff = Polynomial.X ^ n →
      schurSeries ν (symSeries (W * (Polynomial.X ^ N - Polynomial.C PowerSeries.X))) =
        c.sum fun μ r => r * schurSeries μ (symSeries W) := by
  classical
  choose c hc using fun k => exists_orbitSeries_eq n (deepFunction ν N k) fun d e a η => by
    simp only [deepFunction, Gluing.nilFibreValue_conj]
  let b : YoungDiagram → PowerSeries ℤ := fun μ => PowerSeries.mk fun K =>
    ∑ k ∈ Finset.range (K + 1), PowerSeries.coeff (K - k) (c k μ)
  refine ⟨Finsupp.onFinset (YoungDiagram.ofCard n)
    (fun μ => if μ ∈ YoungDiagram.ofCard n then b μ else 0) (fun μ h => by
      by_contra hμ; exact h (if_neg hμ)), fun W hW h0 => ?_⟩
  have hdeg : W.natDegree = n := Gluing.natDegree_eq_of_map hW h0
  have hsum : ∀ k, orbitSeries (deepFunction ν N k) W =
      ∑ μ ∈ YoungDiagram.ofCard n, c k μ * schurSeries μ (symSeries W) := fun k => by
    rw [hc k W hW h0, Finsupp.sum]
    refine Finset.sum_congr_of_eq_on_inter (fun μ _ hμ => ?_) (fun μ _ hμ => ?_) fun μ _ _ => rfl
    · rw [YoungDiagram.mem_ofCard, ← hdeg] at hμ
      rw [show schurSeries μ (symSeries W) = 0 from PowerSeries.ext fun j =>
        by simpa [schurSeries] using repr_coeff_symSeries_eq_zero W hW j μ hμ, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hμ, zero_mul]
  rw [Finsupp.onFinset_sum _ (fun μ => zero_mul _)]
  refine PowerSeries.ext fun l => ?_
  rw [← Gluing.branchEq, coeff_schurSeries_mul_branchEq hW h0 hN ν l]
  simp only [hsum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [if_pos hμ]
  simp only [b, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, Finset.sum_mul]
  exact (sum_range_range_shift l fun t x y => PowerSeries.coeff x (c t μ) *
    PowerSeries.coeff y (schurSeries μ (symSeries W))).symm

end SkeinStructure.PlaneCurve

end
