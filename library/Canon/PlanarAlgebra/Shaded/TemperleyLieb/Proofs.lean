/-
Proof of the statement on the Temperley–Lieb planar algebras of index at least four.
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.PathGraph
import Canon.Lemmas.TemperleyLieb.GramNondegenerate
import Canon.PlanarAlgebra.Shaded.TemperleyLieb.Statements

/-!
# Proof: the Temperley–Lieb–Jones standard invariants
-/

namespace ShadedPlanar

open TemperleyLiebB

/-- **The Temperley–Lieb–Jones standard invariant at every index `μ ≥ 4`.**

Route: positivity is `TemperleyLiebB.gram_posDef`, an induction by the block form of the Gram
matrices with positive Chebyshev values, in place of a citation; closing boxes turns the trace
form into it (`TemperleyLiebB.boxCoeff_contract_adj`). The operations satisfy the axioms as they
are computed in the calculus of boxes (`PlanarEmbedding.SubfactorCalculus.isSubfactor`). The
Jones–Wenzl idempotent is the one minimal projection outside the ideal of the Jones projection
(`ShadedPlanar.BoxModel.absorbing`), so both graphs are the path
(`PlanarEmbedding.Absorbing.isomorphic_dynkinAInfty`); its trace is the Chebyshev value
(`TemperleyLiebB.markovTrace_jonesWenzl`). -/
theorem temperleyLieb_isSubfactor_principalGraph_AInfty_proved (μ : ℝ) (hμ : 4 ≤ μ) :
    Real.sqrt μ ^ 2 = μ ∧
    (∀ (s : Bool) (n : ℕ) (x : Diagram 0 (2 * n) →₀ ℂ), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧
        (temperleyLieb (Real.sqrt μ)).traceForm (s := s) (n := n) x x = (r : ℂ)) ∧
    (∃ h : IsSubfactor (temperleyLieb (Real.sqrt μ)) (Real.sqrt μ),
      PointedGraph.Isomorphic
        ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
          (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty) ∧
    (∃ h : IsSubfactor (temperleyLieb (Real.sqrt μ)).dual (Real.sqrt μ),
      PointedGraph.Isomorphic
        ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
          (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty) ∧
    ∀ n : ℕ, 1 ≤ n →
      jonesWenzl ℂ (Real.sqrt μ : ℂ) n ≠ 0 ∧
        ∃ r : ℝ, 0 < r ∧
          markovTrace ℂ (Real.sqrt μ : ℂ) n (jonesWenzl ℂ (Real.sqrt μ : ℂ) n) = (r : ℂ) := by
  have hδ : 2 ≤ Real.sqrt μ := Real.le_sqrt_of_sq_le (by norm_num; exact hμ)
  refine ⟨Real.sq_sqrt (by linarith), rightTrace_star_mul_self_pos hδ,
    ⟨_, (boxModel_temperleyLieb _).isomorphic_dynkinAInfty (isSubfactor_temperleyLieb hδ) hδ⟩,
    ⟨_, (boxModel_dual_temperleyLieb _).isomorphic_dynkinAInfty
      (isSubfactor_dual_temperleyLieb hδ) hδ⟩,
    fun n _ => ⟨fun e => ?_, (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (Real.sqrt μ),
      eval_S_pos_of_two_le hδ n, ?_⟩⟩
  · have := eps_jonesWenzl (k := ℂ) (Real.sqrt μ : ℂ) n
    rw [e, map_zero] at this
    exact zero_ne_one this
  · rw [markovTrace_jonesWenzl n fun j _ => BoxModel.isUnit_eval_S hδ j,
      ← Polynomial.Chebyshev.map_S Complex.ofRealHom, ← Complex.ofRealHom_eq_coe,
      Polynomial.eval_map_apply]
    rfl

end ShadedPlanar
