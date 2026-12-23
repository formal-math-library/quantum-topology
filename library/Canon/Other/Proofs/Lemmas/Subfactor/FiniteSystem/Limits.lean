import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Basic
import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness
import Canon.Other.Proofs.Lemmas.Subfactor.DoubleCommutant
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Other.Proofs.Subfactor.Hyperfinite

/-!
# Bounded sequences converging in the norm of the trace

Limits of bounded sequences in the norm of the trace are compatible with products and stars. The
completion of a system is hyperfinite.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_tendsto_toL2_of_le`
* `Canon.FiniteVonNeumannAlgebra.tendsto_toL2_mul_of_left_le`
* `Canon.FiniteSystem.isHyperfinite`
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace
open Filter Topology

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- A bounded sequence that is Cauchy in the norm of the trace has a limit with the same bound. -/
theorem exists_tendsto_toL2_of_le {x : ℕ → M} {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C)
    (hx : CauchySeq fun n => toL2 (x n)) :
    ∃ a : M, ‖a‖ ≤ C ∧ Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a)) := by
  rcases ((norm_nonneg (x 0)).trans (hC 0)).eq_or_lt with rfl | hpos
  · refine ⟨0, norm_zero.le, ?_⟩
    rw [show (fun n => toL2 (x n)) = fun _ => toL2 (0 : M) from funext fun n => by
      rw [norm_le_zero_iff.1 (hC n)]]
    exact tendsto_const_nhds
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨a, ha, hlim⟩ := exists_tendsto_toL2 (x := fun n => (C⁻¹ : ℂ) • x n) (fun n => by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_le_one₀ hpos]
      exact hC n)
    (by simp only [map_smul]; exact (hξ.const_smul (C⁻¹ : ℂ)).cauchySeq)
  refine ⟨(C : ℂ) • a, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le ha
  · have h2 := hlim.const_smul (C : ℂ)
    simp only [← map_smul, smul_smul] at h2
    simpa [hpos.ne'] using h2

/-- Multiplication on the left by a bounded sequence is continuous for the norm of the trace. -/
theorem tendsto_toL2_mul_of_left_le {x y : ℕ → M} {a b : M} {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C)
    (hx : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a)))
    (hy : Tendsto (fun n => toL2 (y n)) atTop (𝓝 (toL2 b))) :
    Tendsto (fun n => toL2 (x n * y n)) atTop (𝓝 (toL2 (a * b))) := by
  simpa using tendsto_toL2_star (tendsto_toL2_mul (fun n => (norm_star (x n)).le.trans (hC n))
    (tendsto_toL2_star hy) (tendsto_toL2_star hx))

/-- The trace is continuous for its norm. -/
theorem tendsto_tr {x : ℕ → M} {a : M}
    (hx : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 a))) :
    Tendsto (fun n => tr (x n)) atTop (𝓝 (tr a)) := by
  have h := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := toL2 (1 : M))) hx
  simpa [inner_toL2] using h

end FiniteVonNeumannAlgebra

namespace FiniteSystem

open FiniteVonNeumannAlgebra

variable (S : FiniteSystem.{u})

/-- The union is dense for the norm of the trace. -/
theorem exists_twoNorm_sub_lt (x : S.Carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ ⋃ n, Set.range (S.of n), twoNorm (x - a) < ε := by
  obtain ⟨n, a, h⟩ := S.exists_near x hε
  exact ⟨_, Set.mem_iUnion.2 ⟨n, a, rfl⟩, by rwa [← norm_toL2]⟩

/-- The completion of a system is hyperfinite if it is a factor. -/
theorem isHyperfinite [IIOneFactor S.Carrier] : IsHyperfinite S.Carrier := by
  refine ⟨fun n => ((leftMul (M := S.Carrier)).comp (S.of n)).range,
    monotone_nat_of_le_succ fun n => ?_, fun n => ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨S.incl n a, congrArg leftMul (S.of_incl n a)⟩
  · exact Module.Finite.of_surjective
      (((leftMul (M := S.Carrier)).comp (S.of n)).toAlgHom.rangeRestrict.toLinearMap)
      (((leftMul (M := S.Carrier)).comp (S.of n)).toAlgHom.rangeRestrict_surjective)
  · refine Set.Subset.antisymm (fun T hT => ?_) ?_
    · refine exists_leftMul_eq fun a => hT (rightMul a) ?_ |>.symm
      rintro _ ⟨-, ⟨n, rfl⟩, b, rfl⟩
      exact leftMul_comp_rightMul _ a
    · rintro _ ⟨x, rfl⟩
      refine Set.centralizer_subset (Set.centralizer_subset ?_)
        (leftMul_mem_centralizer_centralizer (fun y ε hε => S.exists_twoNorm_sub_lt y hε) x)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨n, b, rfl⟩ := Set.mem_iUnion.1 ha
      exact Set.mem_iUnion.2 ⟨n, b, rfl⟩

/-- The completion is infinite dimensional if the dimensions are unbounded. -/
theorem not_finiteDimensional (h : ∀ d, ∃ n, d < Module.finrank ℂ (S.alg n)) :
    ¬ FiniteDimensional ℂ S.Carrier := fun hf => by
  obtain ⟨n, hn⟩ := h (Module.finrank ℂ S.Carrier)
  exact hn.not_ge (LinearMap.finrank_le_finrank_of_injective
    (f := (S.of n).toAlgHom.toLinearMap) (S.of_injective n))

/-- Expectations of elements commuting with one algebra commute with it. -/
theorem commute_expect {n : ℕ} {x : S.Carrier} {a : S.alg n}
    (h : S.of n a * x = x * S.of n a) : a * S.expect n x = S.expect n x * a := by
  rw [← S.expect_mul_left, h, S.expect_mul_right]

end FiniteSystem

end Canon

end
