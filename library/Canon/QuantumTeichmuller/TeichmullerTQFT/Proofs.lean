import Canon.Lemmas.AndersenKashaev.Continuation
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gauge
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Moves
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Values
import Canon.QuantumTeichmuller.TeichmullerTQFT.Statements

/-!
# The Teichmüller TQFT of admissible triangulations

On an admissible triangulation the forms of the delta factors are independent, and the quadratic
phase of the integrand pairs non-degenerately the directions in which its modulus is constant.
Hence the partition function exists as a limit of damped integrals, and is a tempered distribution.
A gauge transformation is an imaginary translation of the face variables, and a shaped 3-2 move
reduces by Fubini to the five-term identity of the quantum dilogarithm.  These properties give the
Teichmüller TQFT, which the axioms determine on the cut tetrahedra and hence, by gluing,
everywhere.

## Main results

* `QuantumTeichmuller.partitionFunction_pachner_gauge_proved`
* `QuantumTeichmuller.teichmullerTQFT_functor_proved`
-/

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped Real SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

open OrderedTriangulation

/-- A root `b` with positive real part of a real `(b + b⁻¹) ^ (-2) = ℏ` has `b + b⁻¹` positive. -/
theorem exists_pos_eq_add_inv {ħ : ℝ} {b : ℂ} (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) : ∃ Q : ℝ, 0 < Q ∧ b + b⁻¹ = (Q : ℂ) := by
  have hQ : 0 < (b + b⁻¹).re := by
    rw [add_re]
    exact add_pos hb (AndersenKashaev.inv_re_pos hb)
  refine ⟨_, hQ, Complex.ext (ofReal_re _).symm (Eq.trans ?_ (ofReal_im _).symm)⟩
  have hsq : (b + b⁻¹) ^ 2 = ((ħ⁻¹ : ℝ) : ℂ) := by rw [ofReal_inv, ← hbħ, inv_inv]
  have h := congrArg Complex.im hsq
  rw [pow_two, mul_im, ofReal_im] at h
  nlinarith

/-- **The Teichmüller TQFT** of Andersen and Kashaev.

Route: as in the source, the partition function of an admissible triangulation converges, which is
the convergence theorem that the source cites (`Shape.exists_clm_of_isNondegenerate`, with
`isAdmissible_iff_isRigid`); gauge invariance is a contour shift
(`Shape.damped_eq_of_isBasedGaugeEquivalent`) and 3-2 invariance the five-term identity, continued
holomorphically from `b > 0` (`Shape.damped_eq_of_isThreeTwoMove`); a gluing is a limit of damped
integrals (`Shape.IsGluing.tendsto_partitionFunction_of_isNondegenerate`); uniqueness follows by
induction on tetrahedra without gluings, product test functions being dense
(`OrderedTriangulation.eq_partitionFunction_of_axioms`).

Departures: for convergence the source multiplies distributions by a criterion on their wave front
sets and constrains them by operators of boundary curves; both are replaced by the limit of damped
integrals (`Shape.tendsto_gaussianDamping`).  The source also cites a fundamental lemma on the
change of the order of the vertices.  Here the order is part of the triangulation and the five-term
identity is proved at every edge (`integral_fiveTerm_of_add_inv`, `integral_fiveTerm_last`), so the
lemma is not needed. -/
theorem teichmullerTQFT_functor_proved (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (Meromorphic (Complex.faddeevPhiC b) ∧
      ∀ z, Complex.faddeevPhiC b⁻¹ z = Complex.faddeevPhiC b z) ∧
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      α.IsConvergent b ∧ ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
    ∃ G, IsTeichmullerTQFT b G ∧
      (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
        ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) ∧
      ∀ G', IsTeichmullerTQFT b G' → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        X.IsAdmissible → G' X α ℓ = G X α ℓ := by
  classical
  obtain ⟨Q, hQ, hbQ⟩ := exists_pos_eq_add_inv hb hbħ
  obtain ⟨-, -, hr⟩ := AndersenKashaev.parameter_cases hQ hbQ
  have hZ : ∀ (X : OrderedTriangulation) (α : X.Shape), ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      X.IsAdmissible → ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ :=
    fun X α => by
      by_cases hX : X.IsAdmissible
      · exact (α.exists_clm_of_isNondegenerate hQ hbQ hX.isNondegenerate).imp fun Z hZ _ => hZ
      · exact ⟨0, fun h => absurd h hX⟩
  choose Z hZ using hZ
  have hval : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
      ∀ φ, (levelPhase Q ℓ • Z X α) φ = leveledPartitionFunction b α ℓ φ := fun X α ℓ hX φ => by
    rw [smul_apply, smul_eq_mul, hZ X α hX, leveledPartitionFunction_eq hbQ]
  refine ⟨⟨AndersenKashaev.meromorphic_faddeevPhiC hb hr,
      AndersenKashaev.faddeevPhiC_inv_apply hb hr⟩,
    fun X α hX => ⟨α.isConvergent_of_isNondegenerate hQ hbQ hX.isNondegenerate, Z X α, hZ X α hX⟩,
    fun X α ℓ => levelPhase Q ℓ • Z X α,
    (isTeichmullerTQFT_iff_eq_leveledPartitionFunction hQ hbQ).2 hval, hval,
    fun G' hG' X α ℓ hX => ContinuousLinearMap.ext fun φ => ?_⟩
  rw [hval X α ℓ hX, (isTeichmullerTQFT_iff_eq_leveledPartitionFunction hQ hbQ).1 hG' X α ℓ hX]

/-- **Shaped 2-3 and gauge invariance of the partition function.**

Route: the results that the source cites for its main theorem.  Convergence: the second homology
vanishes if and only if no function on the edges but zero is additive on the faces and zero on the
boundary (`isAdmissible_iff_isRigid`), so the quadratic phase is non-degenerate and the damped
integrals converge to a tempered distribution (`Shape.exists_clm_of_isNondegenerate`).  The charged
pentagon identity is `integral_fiveTerm_of_add_inv`, with `integral_fiveTerm_last`, and gives
`Shape.damped_eq_of_isThreeTwoMove`; a contour shift gives the gauge property
`Shape.damped_eq_of_isBasedGaugeEquivalent`.

Departures: these are statements on integrals, with Fubini, in place of the operator calculus of the
source; for `b` on the unit circle they are continued holomorphically from `b > 0`.  The fundamental
lemma of the source, on the change of the order of the vertices, is not used: the pentagon identity
is proved for a new edge between any two of the five vertices. -/
theorem partitionFunction_pachner_gauge_proved (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ) (hb : 0 < b.re)
    (hbħ : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) :
    (∀ (X : OrderedTriangulation) (α : X.Shape), X.IsAdmissible →
      α.IsConvergent b ∧ ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = α.partitionFunction b φ) ∧
    (∀ (X : OrderedTriangulation) (α β : X.Shape) (ℓ ℓ' : ℝ), X.IsAdmissible →
      α.IsBasedGaugeEquivalent β ℓ ℓ' → ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        β.partitionFunction b φ = Complex.exp ((Real.pi * (ℓ - ℓ') / (4 * ħ) : ℝ) * Complex.I) *
          α.partitionFunction b φ) ∧
    (∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape)
      (B : X.BoundaryFace ≃ Y.BoundaryFace) (ℓ ℓ' : ℝ),
      X.IsAdmissible → Y.IsAdmissible → β.IsThreeTwoMove α ℓ' ℓ B.symm →
      ∀ φ : 𝓢(Y.BoundaryFace → ℝ, ℂ),
        β.partitionFunction b φ = Complex.exp ((Real.pi * (ℓ - ℓ') / (4 * ħ) : ℝ) * Complex.I) *
          α.partitionFunction b fun x => φ fun s => x (B.symm s)) ∧
    ∃ G, IsTeichmullerTQFT b G ∧
      (∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
        ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) ∧
      ∀ G', IsTeichmullerTQFT b G' → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        X.IsAdmissible → G' X α ℓ = G X α ℓ := by
  obtain ⟨Q, hQ, hbQ⟩ := exists_pos_eq_add_inv hb hbħ
  have key : ∀ {ℓ ℓ' : ℝ} {z w : ℂ}, exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) * z =
      exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) * w →
      w = exp (((π * Q ^ 2 / 4 * (ℓ - ℓ') : ℝ) : ℂ) * I) * z := fun {ℓ ℓ' z w} h => by
    rw [show exp (((π * Q ^ 2 / 4 * (ℓ - ℓ') : ℝ) : ℂ) * I) =
        exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) /
          exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) by
        rw [← exp_sub]; congr 1; push_cast; ring,
      div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have hphase : ∀ ℓ ℓ' : ℝ, π * Q ^ 2 / 4 * (ℓ - ℓ') = π * (ℓ - ℓ') / (4 * ħ) := fun ℓ ℓ' => by
    have h : (Q ^ 2)⁻¹ = ħ := by
      rw [hbQ] at hbħ
      exact_mod_cast hbħ
    rw [← h]
    field_simp
  refine ⟨fun X α hX => ⟨α.isConvergent_of_isNondegenerate hQ hbQ hX.isNondegenerate,
    α.exists_clm_of_isNondegenerate hQ hbQ hX.isNondegenerate⟩, fun X α β ℓ ℓ' hX h φ => ?_,
    fun X Y α β B ℓ ℓ' hX hY h φ => ?_, (teichmullerTQFT_functor_proved ħ hħ b hb hbħ).2.2⟩
  · rw [← hphase]
    exact key (Shape.damped_eq_of_isBasedGaugeEquivalent hQ hbQ h hX.isNondegenerate φ)
  · rw [← hphase]
    exact key (Shape.damped_eq_of_isThreeTwoMove hQ hbQ h
      hY.isNondegenerate hX.isNondegenerate φ).symm

end QuantumTeichmuller

end
