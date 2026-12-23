/-
Tests for the curvature of the prequantum line bundle on the moduli space of flat connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.StatementNotions.AtiyahBottCurvature
import Canon.StatementNotions.PublishedConnection.Sanity

/-!
# Tests for the curvature of the prequantum line bundle

The values on velocities determine the curvature, and the curvature determines the factor of the
invariant form: this is `4πn / gcd(n, d)`.
-/

noncomputable section

open FlatConnection FurtherNotions.ThetaIdentification QuantumRep.SUn
open StatementNotions.PublishedConnection.Sanity
open QuantumRep.SUn.Representation.Sanity
open scoped Manifold ContDiff MatrixGroups Real

namespace StatementNotions.AtiyahBottCurvature.Sanity

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {c : ℝ}

/-- **The curvature form** is the multiple `c` of the symplectic form: the velocities of curves of
representations are all tangent vectors. -/
theorem hasAtiyahBottCurvature_iff_form_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : letI := Q.charted
    HasAtiyahBottCurvature Q c ↔ (prequantumCircleBundle Q).form = c • atiyahBottForm Q := by
  let := Q.charted
  refine ⟨fun H => funext fun m => ?_, fun H γ γ' hγ hγ' h₀ => ?_⟩
  · obtain ⟨ρ, rfl⟩ := Prequantum.Sanity.toModuli_surjective m
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    obtain ⟨γ, hγ, rfl, rfl⟩ := Prequantum.Sanity.exists_velocity Q h hh ρ v
    obtain ⟨γ', hγ', h₀, rfl⟩ := Prequantum.Sanity.exists_velocity Q h hh (γ 0) w
    exact (H γ γ' hγ hγ' h₀.symm).trans
      (congrArg (c * ·) (atiyahBottForm_eq Q γ γ' hγ hγ' h₀.symm).symm)
  · rw [← atiyahBottForm_eq Q γ γ' hγ hγ' h₀]
    exact congrArg (fun B => (B (γ 0).toModuli : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) _ _) H

/-- **The factor** is `4πn / gcd(n, d)`, and no other. -/
theorem hasAtiyahBottCurvature_iff (hn : 2 ≤ n) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g n d) :
    HasAtiyahBottCurvature Q c ↔ c = 4 * π * (n / n.gcd d.val : ℕ) :=
  (hasAtiyahBottCurvature_iff_form_eq hh).trans (form_prequantumCircleBundle_eq_iff Q hn hh ρ c)

/-- For `(2, 2, 0)` the factor is `4π`. -/
theorem hasAtiyahBottCurvature_genusTwo (Q : QuantumModuli 2 2 0) (c : ℝ) :
    HasAtiyahBottCurvature Q c ↔ c = 4 * π :=
  (hasAtiyahBottCurvature_iff_form_eq isTeichmullerPoint_extensionRep).trans
    (form_prequantumCircleBundle_genusTwo Q c)

/-- Example: in genus two there is a moduli space whose line bundle has this curvature. -/
theorem exists_hasAtiyahBottCurvature :
    ∃ Q : QuantumModuli 2 2 0, HasAtiyahBottCurvature Q (4 * π) :=
  let ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  ⟨Q, (hasAtiyahBottCurvature_genusTwo Q _).2 rfl⟩

/-- We read the printed factor as a likely misprint. -/
theorem not_hasAtiyahBottCurvature_printed (Q : QuantumModuli 2 2 0) :
    ¬ HasAtiyahBottCurvature Q (-1 / (2 * π)) := fun h => by
  have h1 := (hasAtiyahBottCurvature_genusTwo Q _).1 h
  have h2 : -1 / (2 * π) < 0 := div_neg_of_neg_of_pos (by norm_num) (mul_pos two_pos Real.pi_pos)
  linarith [mul_pos four_pos Real.pi_pos]

/-- The line bundle is not flat. -/
theorem not_hasAtiyahBottCurvature_zero (Q : QuantumModuli 2 2 0) : ¬ HasAtiyahBottCurvature Q 0 :=
  fun h => (mul_pos four_pos Real.pi_pos).ne ((hasAtiyahBottCurvature_genusTwo Q 0).1 h)

end StatementNotions.AtiyahBottCurvature.Sanity

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
