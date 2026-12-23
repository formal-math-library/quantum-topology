/-
Tests for the principal symbol of the linearised Kapustin–Witten equations.
-/
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Published2.NahmPole.LinearizationSymbol
import Mathlib.Analysis.Matrix.Order

/-!
# Tests for the symbol of the linearised Kapustin–Witten equations

The symbol is the value of the linearisation on products with a function that vanishes at the
point.  In flat space it multiplies lengths by the length of the covector, so that the linearised
equations are elliptic.
-/

namespace Published2.NahmPole.LinearizationSymbolSanity

open KapustinWitten KapustinWitten.Sanity
open scoped Manifold ContDiff Bundle Matrix

universe w

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- Property. The symbol is the part of first order of the linearisation: its value on jets of pairs
that vanish at the point and have the derivatives `ξ ⊗ a` and `ξ ⊗ ϕ` there. -/
theorem jetLinearization_eq (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (ξ : Fin 4 → ℝ) (a ϕ : Fin 4 → 𝔸) :
    jetLinearization g c A φ ((0, fun μ ν => ξ μ • a ν), (0, fun μ ν => ξ μ • ϕ ν)) =
      linearizationSymbol g ξ (a, ϕ) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp [jetLinearization, linearizationSymbol]
  · simp [jetLinearization, linearizationSymbol, divergence, smul_smul]
  · simp [jetLinearization, linearizationSymbol, divergence, smul_smul]

/-- Value. The components of the symbol in flat space. -/
theorem linearizationSymbol_one (ξ : Fin 4 → ℝ) (a ϕ : Fin 4 → 𝔸) :
    (linearizationSymbol 1 ξ (a, ϕ)).1 0 1 =
        ξ 0 • a 1 - ξ 1 • a 0 + (ξ 2 • ϕ 3 - ξ 3 • ϕ 2) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).1 0 2 =
        ξ 0 • a 2 - ξ 2 • a 0 + (ξ 3 • ϕ 1 - ξ 1 • ϕ 3) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).1 0 3 =
        ξ 0 • a 3 - ξ 3 • a 0 + (ξ 1 • ϕ 2 - ξ 2 • ϕ 1) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).1 2 3 =
        ξ 2 • a 3 - ξ 3 • a 2 + (ξ 0 • ϕ 1 - ξ 1 • ϕ 0) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).1 3 1 =
        ξ 3 • a 1 - ξ 1 • a 3 + (ξ 0 • ϕ 2 - ξ 2 • ϕ 0) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).1 1 2 =
        ξ 1 • a 2 - ξ 2 • a 1 + (ξ 0 • ϕ 3 - ξ 3 • ϕ 0) ∧
      (linearizationSymbol 1 ξ (a, ϕ)).2.1 = ∑ μ, ξ μ • ϕ μ ∧
      (linearizationSymbol 1 ξ (a, ϕ)).2.2 = -∑ μ, ξ μ • a μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := starTwo_one (fun κ l => ξ κ • ϕ l - ξ l • ϕ κ)
    fun κ l => (neg_sub _ _).symm
  refine ⟨congrArg (_ + ·) h1, congrArg (_ + ·) h2, congrArg (_ + ·) h3, congrArg (_ + ·) h4,
    congrArg (_ + ·) h5, congrArg (_ + ·) h6, ?_, ?_⟩ <;>
  simp [linearizationSymbol, Matrix.one_apply]

/-- Value. **The square of the symbol is that of the Laplacian**: in flat space, for real forms, the
symbol multiplies the sum of the squares of the components by `|ξ|²`. -/
theorem sum_sq_linearizationSymbol (ξ a ϕ : Fin 4 → ℝ) :
    (linearizationSymbol 1 ξ (a, ϕ)).1 0 1 ^ 2 + (linearizationSymbol 1 ξ (a, ϕ)).1 0 2 ^ 2 +
        (linearizationSymbol 1 ξ (a, ϕ)).1 0 3 ^ 2 + (linearizationSymbol 1 ξ (a, ϕ)).1 2 3 ^ 2 +
        (linearizationSymbol 1 ξ (a, ϕ)).1 3 1 ^ 2 + (linearizationSymbol 1 ξ (a, ϕ)).1 1 2 ^ 2 +
        (linearizationSymbol 1 ξ (a, ϕ)).2.1 ^ 2 + (linearizationSymbol 1 ξ (a, ϕ)).2.2 ^ 2 =
      (∑ μ, ξ μ ^ 2) * (∑ μ, a μ ^ 2 + ∑ μ, ϕ μ ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := linearizationSymbol_one ξ a ϕ
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Fin.sum_univ_four, smul_eq_mul]
  ring

/-- In flat space the symbol at a covector other than zero has trivial kernel. -/
theorem eq_zero_of_linearizationSymbol_one_eq_zero {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0)
    {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hp : linearizationSymbol 1 ξ p = 0) : p = 0 := by
  obtain ⟨a, ϕ⟩ := p
  have hs : ∑ μ, ξ μ ^ 2 ≠ 0 := fun h0 => hξ (funext fun μ => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => sq_nonneg (ξ μ)).1 h0 μ
      (Finset.mem_univ μ)
    exact pow_eq_zero_iff two_ne_zero |>.1 h1)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := linearizationSymbol_one ξ a ϕ
  rw [hp] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Fin.sum_univ_four, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    at h1 h2 h3 h4 h5 h6 h7 h8 hs
  have ha : ∀ μ, (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2) • a μ = 0 := fun μ => by
    fin_cases μ
    · show _ • a 0 = 0
      linear_combination (norm := module) ξ 1 • h1 + ξ 2 • h2 + ξ 3 • h3 + ξ 0 • h8
    · show _ • a 1 = 0
      linear_combination (norm := module) -ξ 0 • h1 + ξ 2 • h6 - ξ 3 • h5 + ξ 1 • h8
    · show _ • a 2 = 0
      linear_combination (norm := module) -ξ 0 • h2 - ξ 1 • h6 + ξ 3 • h4 + ξ 2 • h8
    · show _ • a 3 = 0
      linear_combination (norm := module) -ξ 0 • h3 + ξ 1 • h5 - ξ 2 • h4 + ξ 3 • h8
  have hϕ : ∀ μ, (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2) • ϕ μ = 0 := fun μ => by
    fin_cases μ
    · show _ • ϕ 0 = 0
      linear_combination (norm := module) ξ 1 • h4 + ξ 2 • h5 + ξ 3 • h6 - ξ 0 • h7
    · show _ • ϕ 1 = 0
      linear_combination (norm := module) -ξ 0 • h4 + ξ 2 • h3 - ξ 3 • h2 - ξ 1 • h7
    · show _ • ϕ 2 = 0
      linear_combination (norm := module) -ξ 0 • h5 - ξ 1 • h3 + ξ 3 • h1 - ξ 2 • h7
    · show _ • ϕ 3 = 0
      linear_combination (norm := module) -ξ 0 • h6 + ξ 1 • h2 - ξ 2 • h1 - ξ 3 • h7
  exact Prod.ext (funext fun μ => (smul_eq_zero.1 (ha μ)).resolve_left hs)
    (funext fun μ => (smul_eq_zero.1 (hϕ μ)).resolve_left hs)

/-- A product of matrices acts on one-forms by its factors. -/
theorem pullOne_mul (M N : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → 𝔸) :
    pullOne (M * N) p = pullOne M (pullOne N p) := by
  funext μ
  simp only [pullOne, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- An invertible matrix moves only the zero one-form to zero. -/
theorem eq_zero_of_pullOne_eq_zero {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : IsUnit K.det)
    {p : Fin 4 → 𝔸} (hp : pullOne K p = 0) : p = 0 := by
  have h1 := pullOne_mul K⁻¹ K p
  rw [Matrix.nonsing_inv_mul _ hK, hp] at h1
  have h2 : pullOne 1 p = p := funext fun μ => by simp [pullOne, Matrix.one_apply]
  rw [← h2, h1]
  exact funext fun μ => by simp [pullOne]

open scoped MatrixOrder in
/-- Property. **The linearised equations are elliptic**: for every metric the symbol at a covector
other than zero is injective. -/
theorem injective_linearizationSymbol {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    Function.Injective
      (linearizationSymbol g ξ : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →ₗ[ℝ] Target 𝔸) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, ϕ⟩ hp
  -- coordinates in which the metric is flat
  obtain ⟨K, hK, hgK⟩ : ∃ K : Matrix (Fin 4) (Fin 4) ℝ, 0 < K.det ∧ 1 = K * g * Kᵀ := by
    obtain ⟨J, hJ, hJ0⟩ : ∃ J : Matrix (Fin 4) (Fin 4) ℝ, J * J = g ∧ J.PosSemidef :=
      ⟨CFC.sqrt g, CFC.sqrt_mul_sqrt_self g hg.posSemidef.nonneg,
        Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg g)⟩
    have ht : Jᵀ = J := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hJ0.isHermitian
    have hd : 0 < J.det := lt_of_le_of_ne hJ0.det_nonneg fun h0 => by
      have h1 := congrArg Matrix.det hJ
      rw [Matrix.det_mul, ← h0, zero_mul] at h1
      exact hg.det_pos.ne h1
    have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hd.ne'
    refine ⟨J⁻¹, ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_pos.2 hd
    · rw [Matrix.transpose_nonsing_inv, ht, ← hJ, Matrix.nonsing_inv_mul_cancel_left _ _ hu,
        Matrix.mul_nonsing_inv _ hu]
  have hjet : ∀ b : Fin 4 → 𝔸, pullJet K 0 (0, fun μ ν => ξ μ • b ν) =
      (0, fun μ ν => pullOne K ξ μ • pullOne K b ν) := fun b => by
    refine Prod.ext (funext fun μ => by simp [pullJet, pullOne]) (funext₂ fun μ ν => ?_)
    simp only [pullJet, pullTwo, pullOne, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      Finset.sum_smul_sum, smul_eq_mul, smul_smul]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => by ring_nf
  have h0 : pullOne K (0 : Fin 4 → 𝔸) = 0 := funext fun μ => by simp [pullOne]
  have h1 := linearization_pull (H := 0) (c := 0) (c' := 0) hK hgK (fun _ _ _ => rfl) (by simp) 0 0
    ((0, fun μ ν => ξ μ • a ν), (0, fun μ ν => ξ μ • ϕ ν))
  rw [jetLinearization_eq, hp, hjet, hjet, h0, jetLinearization_eq] at h1
  have hu : IsUnit K.det := isUnit_iff_ne_zero.2 hK.ne'
  have h2 := eq_zero_of_linearizationSymbol_one_eq_zero
    (fun h3 => hξ (eq_zero_of_pullOne_eq_zero hu h3)) (h1.trans (by
      refine Prod.ext (funext₂ fun μ ν => ?_) rfl
      simp [pullTarget, pullTwo]))
  exact Prod.ext (eq_zero_of_pullOne_eq_zero hu (congrArg Prod.fst h2))
    (eq_zero_of_pullOne_eq_zero hu (congrArg Prod.snd h2))

end Algebra

/-- Property. **The symbol of the operator `L`.**  If the function `f` vanishes at the interior
point `z`, the linearisation at fields on a four-manifold sends `(f a, f ϕ)` there to the symbol at
the covector `df` of the value of `(a, ϕ)`. -/
theorem linearization_smul {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) {f : Coord → ℝ}
    {a ϕ : Coord → Fin 4 → 𝔸} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (ha : DifferentiableAt ℝ a z) (hϕ : DifferentiableAt ℝ ϕ z) (h0 : f z = 0) :
    linearization g F φ i z (jet (fun v => f v • a v) z, jet (fun v => f v • ϕ v) z) =
      linearizationSymbol (gram g φ z) (fun μ => fderiv ℝ f z (Pi.single μ 1)) (a z, ϕ z) := by
  have hjet : ∀ {b : Coord → Fin 4 → 𝔸}, DifferentiableAt ℝ b z →
      jet (fun v => f v • b v) z = (0, fun μ ν => fderiv ℝ f z (Pi.single μ 1) • b z ν) :=
    fun {b} hb => by
      refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
      · show f z • b z = 0
        rw [h0, zero_smul]
      · have h1 : fderiv ℝ (fun v => f v • b v ν) z = _ :=
          (hf.hasFDerivAt.smul (differentiableAt_pi.1 hb ν).hasFDerivAt).fderiv
        show fderiv ℝ (fun v => f v • b v ν) z (Pi.single μ 1) = _
        rw [h1, h0, zero_smul, zero_add]
        rfl
  rw [hjet ha, hjet hϕ]
  exact jetLinearization_eq _ _ _ _ _ _ _

end Published2.NahmPole.LinearizationSymbolSanity
