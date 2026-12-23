import Canon.Lemmas.Analysis.UnitaryGroup.WeylInjective
import Canon.Lemmas.Cluster.QuantumIntertwiner.Phase
import Canon.Lemmas.Links.Quantum.WeylSystem
import Canon.Published.Quantum.WeylSystem.Sanity
import Canon.Published3.Cluster.DoubleWeylOperator

/-!
# Tests for the Weyl operators of the quantum double

The operators of the generators `x_p` and `b_p` are the known unitary groups, and the operators form
a Weyl system for the commutation relations of the double, which is irreducible.
-/

noncomputable section

open Cluster MeasureTheory Published.Quantum

namespace Published3.DoubleWeylOperator.Sanity

variable {I : Type*} [Fintype I]

/-- The operators are those of the lemmas on quantum intertwiners. -/
private theorem eq_doubleSystem (f : RationalFeed I) (ħ : ℝ) (u : (I → ℝ) × (I → ℝ)) :
    doubleWeylOperator f ħ u = f.doubleSystem ħ u := by
  ext h : 1
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ))
    fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2)).quasiMeasurePreserving
  refine (Schrodinger.coeFn_translation _ _).trans ?_
  refine (hq.ae_eq_comp (Schrodinger.coeFn_phase _ _)).trans ?_
  filter_upwards [hq.ae_eq_comp (Schrodinger.coeFn_translation
      (fun p => -(Real.pi * (ħ / f.d p) * u.1 p / 2)) h),
    _root_.WeylSystem.coeFn_schrodinger (f.phaseMap ħ u) h] with a h1 h2
  rw [RationalFeed.doubleSystem, h2]
  refine (congrArg (_ * ·) h1).trans ?_
  rw [RationalFeed.phaseMap_apply]
  refine congrArg₂ (fun (r : ℝ) y => Complex.exp (r * Complex.I) * h y) ?_ (funext fun p => ?_)
  · have key : ∀ g : I → ℝ, ∑ p, u.1 p * ∑ q, (f.ε p q : ℝ) * g q
        = ∑ q, Matrix.vecMul u.1 (Matrix.of fun p q => (f.ε p q : ℝ)) q * g q := fun g =>
      Matrix.dotProduct_mulVec u.1 (Matrix.of fun p q => (f.ε p q : ℝ)) g
    simp only [ContinuousMap.coe_mk, RationalFeed.logMonomial, dotProduct, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.sum_sub_distrib, key, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_div]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · simp only [Pi.add_apply]
    ring

variable [DecidableEq I]

/-- Value. On the multiples of the generator `x_p` the operators are the unitary group of the
operator `x_p`. -/
theorem x_generator (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    doubleWeylOperator f ħ (Pi.single p t, 0) = f.xGroup ħ p t := by
  rw [eq_doubleSystem, f.xGroup_eq]
  simp [QuantumTeichmuller.doubleX, QuantumTeichmuller.xFrame, ← Pi.single_smul]

/-- Value. On the multiples of the generator `b_p` the operators are those of the operator `2 a_p`
of position. -/
theorem b_generator (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    doubleWeylOperator f ħ (0, Pi.single p t) = Schrodinger.positionGroup p (2 * t) := by
  rw [eq_doubleSystem]
  ext h : 1
  refine Lp.ext ?_
  filter_upwards [_root_.WeylSystem.coeFn_schrodinger (f.phaseMap ħ (0, Pi.single p t)) h,
    Schrodinger.coeFn_phase ⟨fun x => 2 * t * x p, by fun_prop⟩ h] with a h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [RationalFeed.phaseMap_apply, sub_zero, Matrix.zero_vecMul, Pi.zero_apply, mul_zero,
    smul_dotProduct, single_dotProduct, dotProduct_zero', ContinuousMap.coe_mk, smul_eq_mul]
  rw [zero_div, add_zero, mul_assoc 2 t]
  exact congrArg (_ * h ·) (add_zero a)

/-- Value. For the generators `x̃_p = x_p + ∑ ε_pq b_q` of the opposite algebra the operators are
the unitary groups of the operators `x̃_p`. -/
theorem opposite_generator (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    doubleWeylOperator f ħ (Pi.single p t, fun q => t * f.ε p q) = f.oppositeXGroup ħ p t := by
  rw [eq_doubleSystem, f.oppositeXGroup_eq]
  simp only [QuantumTeichmuller.doubleXTilde, QuantumTeichmuller.xFrame, Prod.smul_mk,
    ← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

/-- Property. The operators are a Weyl system for the form of the commutation relations
`[x_p, x_q] = 2πi ħ ε_pq / d_q`, `[x_p, b_q] = 2πi ħ_p δ_pq` and `[b_p, b_q] = 0`, which is
non-degenerate for `ħ > 0`. -/
theorem isWeylSystem (f : RationalFeed I) (ħ : ℝ) :
    ∃ (ω : LinearMap.BilinForm ℝ ((I → ℝ) × (I → ℝ)))
      (W : (I → ℝ) × (I → ℝ) → unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I)),
      IsWeylSystem ω W ∧ (∀ u, W u = doubleWeylOperator f ħ u) ∧ (0 < ħ → ω.Nondegenerate) ∧
      ∀ p q, ω (Pi.single p 1, 0) (Pi.single q 1, 0) = 2 * Real.pi * ħ * f.ε p q / f.d q ∧
        ω (Pi.single p 1, 0) (0, Pi.single q 1) = (if p = q then 2 * Real.pi * (ħ / f.d p) else 0) ∧
        ω (0, Pi.single p 1) (0, Pi.single q 1) = 0 := by
  have hW := f.weylSystem_doubleSystem ħ
  obtain ⟨W, hW', hS⟩ := (Published.Links.WeylSystem.weylSystem_iff _).1 hW
  refine ⟨_, W, hS, fun u => (hW' u).trans (eq_doubleSystem f ħ u).symm, fun hħ => ?_,
    fun p q => ⟨?_, ?_, ?_⟩⟩
  · have h : ∀ u, (∀ v, QuantumTeichmuller.doubleForm ħ f.ε (fun q => (f.d q : ℝ)) u v = 0) →
        u = 0 := by
      intro u hu
      have h0 : ∀ v, _root_.WeylSystem.stdForm I (f.phaseMap ħ u) v = 0 := fun v => by
        obtain ⟨v, rfl⟩ := f.surjective_phaseMap hħ v
        rw [f.stdForm_phaseMap, hu]
      refine LinearMap.injective_iff_surjective.2 (f.surjective_phaseMap hħ)
        (Eq.trans (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (map_zero _).symm)
      · simpa [_root_.WeylSystem.stdForm] using h0 (0, Pi.single i 1)
      · simpa [_root_.WeylSystem.stdForm] using h0 (Pi.single i 1, 0)
    exact ⟨h, fun u hu => h u fun v => by rw [hW.form_swap, hu, neg_zero]⟩
  · exact QuantumTeichmuller.doubleForm_x_x ħ f.ε _ p q
  · exact (QuantumTeichmuller.doubleForm_x_b ħ f.ε _ p q).trans (by rw [mul_div_assoc])
  · simp [QuantumTeichmuller.doubleForm, QuantumTeichmuller.xForm]

omit [DecidableEq I] in
/-- Property. For `ħ > 0` only the scalars commute with all these operators. -/
theorem irreducible (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ)
    (T : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I)
    (hT : ∀ u, Commute T (doubleWeylOperator f ħ u)) : ∃ c : ℂ, T = c • 1 :=
  f.schur_doubleSystem hħ T fun u => eq_doubleSystem f ħ u ▸ hT u

omit [DecidableEq I] in
/-- Failure. For `ħ = 0` the operators commute: they are a Weyl system only for the form zero. -/
theorem eq_zero_of_isWeylSystem (f : RationalFeed I)
    {ω : LinearMap.BilinForm ℝ ((I → ℝ) × (I → ℝ))}
    {W : (I → ℝ) × (I → ℝ) → unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I)}
    (hW : IsWeylSystem ω W) (h : ∀ u, W u = doubleWeylOperator f 0 u) : ω = 0 := by
  classical
  have hnt := Schrodinger.nontrivial_L2_pi I
  have hc : ∀ u v, Commute (W u : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) (W v) := fun u v => by
    rw [h, h, eq_doubleSystem, eq_doubleSystem]
    refine (f.weylSystem_doubleSystem 0).commute_of_form_eq_zero ?_
    simp [QuantumTeichmuller.doubleForm, QuantumTeichmuller.xForm,
      QuantumTeichmuller.doublePairing, Matrix.toBilin'_apply]
  refine WeylSystemSanity.eq_zero_of_exp_pow one_ne_zero fun u v => ?_
  have h1 := WeylSystemSanity.mul_eq_smul_mul hW u v
  rw [(hc u v).eq] at h1
  have h2 : (W v * W u : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) ≠ 0 :=
    (Unitary.isUnit_coe (U := W v * W u)).ne_zero
  exact (pow_one _).trans (smul_left_injective ℂ h2 (h1.symm.trans (one_smul ℂ _).symm))

end Published3.DoubleWeylOperator.Sanity

end
