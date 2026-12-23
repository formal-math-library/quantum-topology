import Canon.Lemmas.Analysis.WeylSystem.Continuity
import Canon.Lemmas.Links.Quantum.WeylSystem
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The multiplier and the Gaussian average of a Weyl system

The unitary operators of a Weyl system, `Published.Quantum.IsWeylSystem`, are multiplied by adding
the vectors, up to a phase. Von Neumann's proof that the Schrödinger representation is unique rests
on an average of the operators with a Gaussian weight.

## Main definitions

* `Published3.weylMultiplier`: the phase.
* `Published3.gaussianAverage`: von Neumann's average of the operators.
-/

noncomputable section

open MeasureTheory Published.Quantum

namespace Published3

/-- The **Weyl multiplier** `exp (-i ω(u, v) / 2)` of two vectors `u` and `v` of a real vector space
with the symplectic form `ω`: the phase in the canonical commutation relations in the form of Weyl.

Original citation: Weyl, Gruppentheorie und Quantenmechanik; Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Dereziński, Introduction to representations of the canonical commutation and
anticommutation relations, arXiv:math-ph/0511030, §3.1, eq. (9)).
Convention: the sign is that of Bratteli and Robinson. -/
def weylMultiplier {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)
    (u v : V) : ℂ :=
  Complex.exp (-Complex.I * ω u v / 2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ω : LinearMap.BilinForm ℝ V} {W : V → unitary (H →L[ℂ] H)}

/-- The Gaussian function `exp (-‖v‖² / 4)` is integrable. -/
theorem integrable_gaussian : Integrable fun v : V => Real.exp (-‖v‖ ^ 2 / 4) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := 1 / 4)
    (by norm_num) 0 0).norm.congr (.of_forall fun v => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]
  ring

/-- The integrand of the Gaussian average is integrable. -/
theorem integrable_gaussian_smul (hW : IsWeylSystem ω W) (x : H) :
    Integrable fun v => (Real.exp (-‖v‖ ^ 2 / 4) : ℂ) • (W v : H →L[ℂ] H) x :=
  (integrable_gaussian.smul_const ‖x‖).mono'
    (by
      have := ((Published.Links.WeylSystem.isWeylSystem_iff W).1 hW).continuous_apply x
      exact Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun v => by
      rw [norm_smul, Unitary.norm_map, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rfl)

/-- The **Gaussian average** `x ↦ ∫ exp (-‖v‖² / 4) W v x dv` of a Weyl system on a Euclidean space
`V`, with the Lebesgue measure `dv`. When the norm is compatible with the symplectic form `ω`, that
is `ω(u, v) = ⟪J u, v⟫` for an orthogonal map `J`, this is the operator in von Neumann's proof of
the uniqueness of the Schrödinger representation, a positive multiple of an orthogonal projection.

See more: standard notion (von Neumann, Die Eindeutigkeit der Schrödingerschen Operatoren)
Convention: the average is not normalised: for a compatible norm and `dim V = 2 n` its square is `(2 π) ^ n` times it. It is defined for every Euclidean norm on `V`, compatible or not. -/
def gaussianAverage (hW : IsWeylSystem ω W) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ v, (Real.exp (-‖v‖ ^ 2 / 4) : ℂ) • (W v : H →L[ℂ] H) x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_gaussian_smul hW x) (integrable_gaussian_smul hW y)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm _ c]
        exact integral_smul c _ }
    (∫ v : V, Real.exp (-‖v‖ ^ 2 / 4)) fun x => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, Unitary.norm_map, Complex.norm_real]
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le]

end Published3
