import Canon.Aarhus.LensPairing.Sanity
import Canon.GPPV.SurgerySum
import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Links2.PlumbingLMO.BlowUp
import Canon.Published2.PlumbingLMO

/-!
# Tests for the LMO invariant of a plumbed manifold
-/

noncomputable section

namespace Published2.PlumbingLMO.Sanity

open Jacobi Jacobi.GaussianParts Matrix FurtherTheory.UnitaryPlumbing

/-- For one vertex the series is a Gaussian with two wheels elements. -/
theorem treeSeries_singleVertex (p : ℤ) : treeSeries (Plumbing.singleVertex p) =
    quadraticExp ((Plumbing.singleVertex p).linkingMatrix.map (Int.cast : ℤ → ℂ)) * wheelsColour ℂ 0 ^ 2 := by
  simp [treeSeries, degree_singleVertex]

/-- One vertex of weight `p ≠ 0` gives the value of the lens space `L(p, 1)`. -/
theorem value_singleVertex {p : ℤ} (hp : p ≠ 0) :
    value (Plumbing.singleVertex p) =
      Aarhus.thetaExp ((3 * p.sign - p - 2 / p) / 48) * Aarhus.lensPairing p.natAbs := by
  have habs : wheelsPairing ℂ (p : ℂ)⁻¹ = wheelsPairing ℂ ((p.natAbs : ℕ) : ℂ)⁻¹ := by
    have h : ((p.natAbs : ℕ) : ℂ) = ((|p| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice p with h' | h'
    · rw [h, h']
    · rw [h, h', Int.cast_neg, inv_neg, wheelsPairing_neg]
  rw [value, Aarhus.seriesPairing_wheels_wheels, treeSeries_singleVertex, gaussianIntegral_singleVertex hp,
    pairingSeries_one_colour, habs, ← lensPairing_mul_wheelsPairing_one, signature_singleVertex]
  have hu := Ring.inverse_mul_cancel _ (isUnit_wheelsPairing (k := ℂ) 1)
  have hθ : Aarhus.thetaExp ((3 * p.sign - p - 2 / p) / 48) =
      Aarhus.thetaExp ((3 * p.sign - p) / 48) * Aarhus.thetaExp (-(2 * (p : ℂ)⁻¹) / 48) := by
    rw [← Aarhus.thetaExp_add]
    congr 1
    ring
  rw [hθ, show ∑ v, ((Plumbing.singleVertex p).weight v : ℂ) = p by simp [Plumbing.singleVertex]]
  linear_combination (Aarhus.thetaExp ((3 * p.sign - p) / 48) * Aarhus.thetaExp (-(2 * (p : ℂ)⁻¹) / 48) *
    Aarhus.lensPairing p.natAbs) * hu

/-- One vertex of weight `1` or `-1` is a diagram of the three-sphere. -/
theorem value_sphere :
    value (Plumbing.singleVertex 1) = 1 ∧ value (Plumbing.singleVertex (-1)) = 1 := by
  constructor
  · rw [value_singleVertex one_ne_zero, Int.natAbs_one, Aarhus.LensPairingSanity.lensPairing_one, mul_one,
      ← Aarhus.thetaExp_zero]
    norm_num
  · rw [value_singleVertex (by norm_num), Int.natAbs_neg, Int.natAbs_one,
      Aarhus.LensPairingSanity.lensPairing_one, mul_one, ← Aarhus.thetaExp_zero]
    norm_num

/-- One vertex of weight `2` is a diagram of the projective space, whose value is not that of the
three-sphere. -/
theorem value_projectiveSpace :
    value (Plumbing.singleVertex 2) = Aarhus.lensPairing 2 ∧ value (Plumbing.singleVertex 2) ≠ 1 := by
  have h : value (Plumbing.singleVertex 2) = Aarhus.lensPairing 2 := by
    rw [value_singleVertex two_ne_zero]
    norm_num [Aarhus.thetaExp_zero, Int.sign_eq_one_of_pos]
  exact ⟨h, h ▸ Aarhus.LensPairingSanity.lensPairing_ne.1⟩

/-- A blow-up at a vertex of a tree does not change the value. -/
theorem value_blowUp {s : ℕ} {Γ : Plumbing.Graph s} {Γ' : Plumbing.Graph (s + 1)} {v : Fin s} {ε : ℤ}
    (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) (hΓ : Γ.linkingMatrix.det ≠ 0) :
    value Γ' = value Γ := by
  have hi := h.inertia_eq hε
  have hsum : ∑ u, (Γ'.weight u : ℂ) = ∑ u, (Γ.weight u : ℂ) + 2 * ε := by
    rw [Fin.sum_univ_castSucc, h.weight_new]
    simp only [h.weight_old, Int.cast_add, Finset.sum_add_distrib]
    simp
    ring
  have h1 := gaussianIntegral_blowUp h hε hΓ
  change value Γ' = _
  rw [value, show treeSeries Γ' = quadraticExp _ * wheelPowers Γ'.degree from rfl, h1, ← mul_assoc, mul_assoc (Ring.inverse _),
    ← Aarhus.thetaExp_add, value]
  congr 3
  rw [hi.1, hi.2, hsum]
  rcases hε with rfl | rfl <;> simp <;> ring

end Published2.PlumbingLMO.Sanity

end
