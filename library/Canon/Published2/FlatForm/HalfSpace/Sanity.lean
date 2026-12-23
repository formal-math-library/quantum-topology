/-
Tests of the norm of forms on hyperbolic 3-space with values in a representation of `SL(2, ℂ)`.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Links2.FlatForm.Frame
import Canon.Lemmas.Links2.FlatForm.HalfSpaceExamples
import Canon.Published2.FlatForm.Equivariant.Sanity
import Canon.Published2.FlatForm.HalfSpace
import Canon.Published2.HermitianModel.Sanity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The norm of forms with values in a flat bundle over a hyperbolic 3-manifold: tests

* The norm of a function at the image of the point `(0, 1)` under `g` is the norm of its value moved
  by `ρ(g)⁻¹`, for every `g`, if the norm is invariant under the unitary matrices
  (`normSq_ofFunction_smul_base`).
* If the unitary matrices act by isometries of a Euclidean space, then the norm of a form at the
  point `g (0, 1)` may be computed with the matrix `g` (`normSq_smul_base`), the norm of an
  equivariant form is invariant (`normSq_smul`), and every fundamental domain decides whether the
  form is square integrable (`isSquareIntegrable_iff`).  The standard representation is an example
  (`norm_standard`).
* Values: for the trivial representation the norm of functions and of one-forms is the usual one
  (`normSq_ofFunction_one`, `normSq_oneForm_one`); the norm of a constant function in the standard
  representation is not constant (`normSq_standard`).
* The constant function one is square integrable when the quotient has finite volume
  (`isSquareIntegrable_one_iff`).  The indicator function of an invariant set is square integrable
  on the quotient by the translations by integers (`isSquareIntegrable_indicator`).  That of a point
  is not, although its integral is zero, as it is not equivariant
  (`not_isSquareIntegrable_indicator`).
* The integral is that of the hyperbolic volume `dx dy dt / t³`.  On the quotient by the translations
  by Gaussian integers the function that is one in a set of heights `t` is square integrable exactly
  when the integral of `1 / t³` over these heights is finite (`isSquareIntegrable_heights_iff`), as
  it is in the cusp `t > 1` (`isSquareIntegrable_horoball`) but not for the heights `t < 1`
  (`not_isSquareIntegrable_low`).
-/

noncomputable section

namespace Published2.FlatForm.HalfSpaceTests

open Hyperbolic HermitianModel HermitianModel.Sanity MeasureTheory
open scoped Manifold MatrixGroups

attribute [local instance] halfSpaceChart

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : SL(2, ℂ) →* V →L[ℝ] V) {k : ℕ}

/-- The norm at the point `x` is computed with a matrix that carries the point `(0, 1)` to `x`. -/
theorem exists_normSq_eq (x : UpperHalfSpace) : ∃ g : SL(2, ℂ), g • base = x ∧
    ∀ η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V,
      normSq ρ η x = (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin 3, ‖ρ g⁻¹ (η x fun i =>
        (x.t • ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] (f i) : ℂ × ℝ))‖ ^ 2 := by
  have hs : ((√x.t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 x.t_pos).ne'
  have hsq : (x.t : ℂ) = ((√x.t : ℝ) : ℂ) * ((√x.t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt x.t_pos.le]
  let g : SL(2, ℂ) :=
    ⟨!![(√x.t : ℂ), x.z / √x.t; 0, (√x.t : ℂ)⁻¹], by simp [Matrix.det_fin_two, hs]⟩
  have hg : g.1 = !![(√x.t : ℂ), x.z / √x.t; 0, (√x.t : ℂ)⁻¹] := rfl
  refine ⟨g, toHermitian_injective ?_, fun η => rfl⟩
  rw [toHermitian_smul_base, hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
      hsq] <;> field_simp
  ring

/-- The norm of a function at the image of the point `(0, 1)` under `g` is the norm of its value
moved by `ρ(g)⁻¹`, if the unitary matrices preserve the norm. -/
theorem normSq_ofFunction_smul_base (hρ : ∀ u : SL(2, ℂ), u • base = base → ∀ v, ‖ρ u v‖ = ‖v‖)
    (f : UpperHalfSpace → V) (g : SL(2, ℂ)) :
    normSq ρ (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) f) (g • base) =
      ‖ρ g⁻¹ (f (g • base))‖ ^ 2 := by
  obtain ⟨h, hg, h1⟩ := exists_normSq_eq ρ (k := 0) (g • base)
  rw [h1, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have h2 : ρ h⁻¹ (f (g • base)) = ρ (h⁻¹ * g) (ρ g⁻¹ (f (g • base))) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  have h3 : (h⁻¹ * g) • base = base := by
    rw [mul_smul, ← hg, inv_smul_smul]
  exact congrArg (· ^ 2) ((congrArg norm h2).trans (hρ _ h3 _))

/-- For the trivial representation the norm of a function is that of its value. -/
theorem normSq_ofFunction_one (f : UpperHalfSpace → V) (x : UpperHalfSpace) :
    normSq 1 (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) f) x = ‖f x‖ ^ 2 := by
  rw [normSq, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  rfl

/-- For the trivial representation the norm of a one-form is that of the hyperbolic metric. -/
theorem normSq_oneForm_one (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin 1]→L[ℝ] V)
    (x : UpperHalfSpace) :
    normSq 1 η x = x.t ^ 2 * (‖η x fun _ => ((1, 0) : ℂ × ℝ)‖ ^ 2 +
      ‖η x fun _ => ((Complex.I, 0) : ℂ × ℝ)‖ ^ 2 + ‖η x fun _ => ((0, 1) : ℂ × ℝ)‖ ^ 2) := by
  have h : ∀ v : ℂ × ℝ, ‖η x fun _ => (x.t • v : ℂ × ℝ)‖ ^ 2 = x.t ^ 2 * ‖η x fun _ => v‖ ^ 2 :=
    fun v => by
      have h1 := (η x).map_smul_univ (fun _ => x.t) fun _ => v
      rw [Fin.prod_univ_one] at h1
      refine (congrArg (‖·‖ ^ 2) h1).trans ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [normSq, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp, Fin.sum_univ_three,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_add, mul_add, ← h, ← h, ← h]
  rfl

end General

section Invariance

/-- The pullback of a form under a matrix, with the derivative in the coordinates. -/
theorem pullback_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V) (g : SL(2, ℂ))
    (x : UpperHalfSpace) : DifferentialForm.pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (g • ·) η x =
      (η (g • x)).compContinuousLinearMap (fderiv ℝ (actionCoords g) x.coords) :=
  congrArg (η (g • x)).compContinuousLinearMap (hasMFDerivAt_smul g x).mfderiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : SL(2, ℂ) →* V →L[ℝ] V}
  {k : ℕ}

/-- The norm at the point `g (0, 1)` may be computed with the matrix `g`, if the unitary matrices
act by isometries of a Euclidean space. -/
theorem normSq_smul_base (hρ : ∀ u : SL(2, ℂ), u • base = base → ∀ v, ‖ρ u v‖ = ‖v‖)
    (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V) (g : SL(2, ℂ)) :
    normSq ρ η (g • base) = (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin 3, ‖ρ g⁻¹
      (DifferentialForm.pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (g • ·) η base fun i =>
        (![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] (f i) : ℂ × ℝ))‖ ^ 2 := by
  obtain ⟨h, hh, h1⟩ := exists_normSq_eq ρ (k := k) (g • base)
  have h2 : ∀ v, ‖ρ g⁻¹ v‖ = ‖ρ h⁻¹ v‖ := fun v => by
    have h3 : (g⁻¹ * h) • base = base := by rw [mul_smul, hh, inv_smul_smul]
    rw [← hρ _ h3 (ρ h⁻¹ v), ← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨O, hO, h4⟩ := exists_orthogonal (D := fderiv ℝ (actionCoords g) base.coords)
    (c := (g • base).t) (g • base).t_pos.ne' fun v => by
      rw [lengthSq_fderiv_actionCoords]
      exact congrArg (fun r : ℝ => r ^ 2 * lengthSq v) (div_one _)
  rw [h1]
  simp only [h2]
  refine congrArg _ ?_
  let φ : MultilinearMap ℝ (fun _ : Fin k => ℂ × ℝ) V :=
    ((ρ h⁻¹).compContinuousAlternatingMap (η (g • base))).toMultilinearMap
  refine (sum_norm_sq_orthogonal φ (fun i => (g • base).t • unitVector i) hO).symm.trans ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [← h4, pullback_smul]
  rfl

/-- The norm of an equivariant form is invariant. -/
theorem normSq_smul (hρ : ∀ u : SL(2, ℂ), u • base = base → ∀ v, ‖ρ u v‖ = ‖v‖)
    {Γ : Subgroup SL(2, ℂ)} {η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V}
    (hη : IsEquivariant 𝓘(ℝ, ℂ × ℝ) (ρ.comp Γ.subtype) η) (γ : Γ) (x : UpperHalfSpace) :
    normSq ρ η (γ • x) = normSq ρ η x := by
  obtain ⟨g, rfl, -⟩ := exists_normSq_eq ρ (k := k) x
  let η' : UpperHalfSpace → (ℂ × ℝ) [⋀^Fin k]→L[ℝ] V := η
  have h1 : γ • g • base = ((γ : SL(2, ℂ)) * g) • base := by rw [Subgroup.smul_def, mul_smul]
  have h2 : ∀ w : Fin k → ℂ × ℝ, η' (((γ : SL(2, ℂ)) * g) • base)
      (fun i => fderiv ℝ (actionCoords (γ * g)) base.coords (w i)) =
        ρ γ (η' (g • base) fun i => fderiv ℝ (actionCoords g) base.coords (w i)) := fun w => by
    rw [fderiv_actionCoords_mul, mul_smul]
    have h3 := (pullback_smul η γ (g • base)).symm.trans (hη γ (g • base))
    exact congrArg (fun α : (ℂ × ℝ) [⋀^Fin k]→L[ℝ] V =>
      α fun i => fderiv ℝ (actionCoords g) base.coords (w i)) h3
  rw [h1, normSq_smul_base hρ, normSq_smul_base hρ]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => congrArg (fun v : V => ‖v‖ ^ 2) ?_)
  simp only [pullback_smul]
  refine (congrArg (ρ (γ * g)⁻¹) (h2 _)).trans ?_
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  rfl

/-- Every fundamental domain decides whether an equivariant form is square integrable. -/
theorem isSquareIntegrable_iff (hρ : ∀ u : SL(2, ℂ), u • base = base → ∀ v, ‖ρ u v‖ = ‖v‖)
    {Γ : Subgroup SL(2, ℂ)} [Countable Γ] {F : Set UpperHalfSpace} (hF : IsFundamentalDomain Γ F)
    (η : (x : UpperHalfSpace) → TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin k]→L[ℝ] V) :
    IsSquareIntegrable ρ Γ η ↔ IsEquivariant 𝓘(ℝ, ℂ × ℝ) (ρ.comp Γ.subtype) η ∧
      AEStronglyMeasurable (β := (ℂ × ℝ) [⋀^Fin k]→L[ℝ] V) η ∧
        ∫⁻ x in F, ENNReal.ofReal (normSq ρ η x) < ⊤ := by
  have h1 : MeasurableConstSMul Γ UpperHalfSpace :=
    ⟨fun γ => (isometry_smul UpperHalfSpace (γ : SL(2, ℂ))).continuous.measurable⟩
  have h2 : SMulInvariantMeasure Γ UpperHalfSpace volume := ⟨fun γ s hs =>
    (UpperHalfSpace.measurePreserving_isometryEquiv (moebius γ)).measure_preimage
      hs.nullMeasurableSet⟩
  refine and_congr_right fun hη => and_congr_right fun _ => ⟨?_, fun h => ⟨F, hF, h⟩⟩
  rintro ⟨F', hF', h⟩
  rwa [hF.setLIntegral_eq hF' _ fun γ x => congrArg ENNReal.ofReal (normSq_smul hρ hη γ x)]

end Invariance

/-- The norm of the standard representation is invariant under the unitary matrices. -/
theorem norm_standard {u : SL(2, ℂ)} (hu : u • base = base) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖standard u v‖ = ‖v‖ := by
  have h : u.1 * u.1.conjTranspose = 1 := by
    rw [← toHermitian_smul_base, hu, toHermitian_base]
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.mem_unitaryGroup_iff.2 h)) v

/-- The norm of the constant function `(1, 0)` with values in the standard representation. -/
theorem normSq_standard (x : UpperHalfSpace) :
    normSq standard (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) fun _ => !₂[1, 0]) x = x.t⁻¹ := by
  let g : SL(2, ℂ) := ⟨!![(√x.t : ℂ), x.z / √x.t; 0, (√x.t : ℂ)⁻¹], by
    simp [Matrix.det_fin_two, (Real.sqrt_pos.2 x.t_pos).ne']⟩
  have h : standard g⁻¹ !₂[1, 0] = !₂[((√x.t)⁻¹ : ℂ), 0] := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (g⁻¹).1 !₂[1, 0] = _
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.toEuclideanCLM_toLp]
    ext i
    fin_cases i <;> simp [g, Matrix.mulVec, dotProduct]
  rw [normSq, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  refine (congrArg (‖·‖ ^ 2) h).trans ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sq_sqrt x.t_pos.le]

/-- The constant function one is square integrable on the quotient by a group exactly when the
quotient has finite volume. -/
theorem isSquareIntegrable_one_iff (Γ : Subgroup SL(2, ℂ)) :
    IsSquareIntegrable 1 Γ (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) fun _ => (1 : ℝ)) ↔
      ∃ F : Set UpperHalfSpace, IsFundamentalDomain Γ F ∧ volume F < ⊤ := by
  have h1 : ∀ F : Set UpperHalfSpace, ∫⁻ x in F, ENNReal.ofReal (normSq 1
      (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) fun _ => (1 : ℝ)) x) = volume F := fun F => by
    simp [normSq_ofFunction_one]
  constructor
  · rintro ⟨-, -, F, hF, h⟩
    exact ⟨F, hF, (h1 F).symm.trans_lt h⟩
  · rintro ⟨F, hF, h⟩
    have h2 : AEStronglyMeasurable (fun _ : UpperHalfSpace =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (ℂ × ℝ) (Fin 0) (1 : ℝ)) volume :=
      aestronglyMeasurable_const
    refine ⟨fun g x => ?_, h2, F, hF, (h1 F).trans_lt h⟩
    ext v
    rfl

/-! ### The translations by integers -/

/-- The integral of the squared norm of the indicator function of a set. -/
theorem lintegral_normSq_indicator {s : Set UpperHalfSpace} (hs : MeasurableSet s)
    (F : Set UpperHalfSpace) : ∫⁻ x in F, ENNReal.ofReal (normSq 1
      (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) (s.indicator fun _ => (1 : ℝ))) x) =
        volume (s ∩ F) := by
  rw [← Measure.restrict_apply hs, ← lintegral_indicator_one hs]
  refine lintegral_congr fun x => ?_
  rw [normSq_ofFunction_one]
  by_cases hx : x ∈ s <;> simp [hx]

/-- The indicator function of the set of the points `(z, t)` with `0 ≤ Im z ≤ 1` and `1 ≤ t ≤ 2` is
a square integrable function on the quotient by the translations by integers. -/
theorem isSquareIntegrable_indicator : IsSquareIntegrable 1 (Subgroup.zpowers unipotent)
    (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) (Set.indicator
      {x | x.z.im ∈ Set.Icc 0 1 ∧ x.t ∈ Set.Icc 1 2} fun _ => (1 : ℝ))) := by
  have hz : Continuous fun x : UpperHalfSpace => x.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun x : UpperHalfSpace => x.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hs : MeasurableSet {x : UpperHalfSpace | x.z.im ∈ Set.Icc 0 1 ∧ x.t ∈ Set.Icc 1 2} :=
    ((isClosed_Icc.preimage (Complex.continuous_im.comp hz)).inter
      (isClosed_Icc.preimage ht)).measurableSet
  refine ⟨(EquivariantTests.isEquivariant_ofFunction_iff _ _).2 ?_,
    aestronglyMeasurable_indicator hs, _, isFundamentalDomain_unipotent, ?_⟩
  · rintro ⟨_, n, rfl⟩ x
    change Set.indicator _ (fun _ => (1 : ℝ)) (unipotent ^ n • x) = _
    rw [unipotent_zpow_smul]
    simp [Set.indicator]
  · refine (lintegral_normSq_indicator hs _).trans_lt ?_
    have hK : IsCompact (UpperHalfSpace.coords ⁻¹' ((Set.Icc 0 1 ×ℂ Set.Icc 0 1) ×ˢ Set.Icc 1 2)) :=
      UpperHalfSpace.isOpenEmbedding_coords.isInducing.isCompact_preimage'
        ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc) fun q hq => by
          rw [UpperHalfSpace.range_coords]
          exact one_pos.trans_le hq.2.1
    refine (measure_mono ?_).trans_lt hK.measure_lt_top
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨h3, h4.le⟩, h1⟩, h2⟩

/-- The indicator function of a point has the integral zero, but it is not a square integrable
function on the quotient by the translations by integers, since it is not invariant. -/
theorem not_isSquareIntegrable_indicator (p : UpperHalfSpace) :
    ¬ IsSquareIntegrable 1 (Subgroup.zpowers unipotent)
      (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) (Set.indicator {p} fun _ => (1 : ℝ))) := by
  rintro ⟨h, -⟩
  have h1 := (EquivariantTests.isEquivariant_ofFunction_iff _ _).1 h
    ⟨unipotent ^ (1 : ℤ), 1, rfl⟩ p
  have h2 : unipotent ^ (1 : ℤ) • p ≠ p := fun h2 => by
    have h3 := congrArg UpperHalfSpace.z ((unipotent_zpow_smul 1 p).symm.trans h2)
    simp at h3
  have h4 : Set.indicator {p} (fun _ => (1 : ℝ)) (unipotent ^ (1 : ℤ) • p) =
      Set.indicator {p} (fun _ => (1 : ℝ)) p := h1
  rw [Set.indicator_of_notMem (s := {p}) h2, Set.indicator_of_mem (Set.mem_singleton p)] at h4
  exact zero_ne_one h4

/-! ### A cusp -/

/-- The function that is one on the points `(z, t)` with `t` in the set `T` and zero elsewhere is
square integrable on the quotient by the translations by Gaussian integers exactly when the integral
of `1 / t³` over the positive numbers in `T` is finite. -/
theorem isSquareIntegrable_heights_iff {T : Set ℝ} (hT : MeasurableSet T) :
    IsSquareIntegrable 1 gaussianTranslations (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ)
      (Set.indicator {x | x.t ∈ T} fun _ => (1 : ℝ))) ↔
        ∫⁻ t in Set.Ioi 0 ∩ T, ENNReal.ofReal (1 / t ^ 3) < ⊤ := by
  let A : Set ℂ := Set.Ico 0 1 ×ℂ Set.Ico 0 1
  have h1 : MeasurableSet {x : UpperHalfSpace | x.t ∈ T} :=
    (continuous_snd.comp UpperHalfSpace.continuous_coords).measurable hT
  have h2 : MeasurableSet {x : UpperHalfSpace | x.z ∈ A} :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).measurable
      ((Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico))
  have h3 : UpperHalfSpace.coords '' ({x | x.t ∈ T} ∩ {x | x.z ∈ A}) = A ×ˢ (Set.Ioi 0 ∩ T) := by
    ext q
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ ⟨hx.2, x.t_pos, hx.1⟩, fun hq =>
      ⟨UpperHalfSpace.mk q.1 q.2 hq.2.1, ⟨hq.2.2, hq.1⟩, rfl⟩⟩
  have h4 : volume A = 1 := by
    refine (Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)).trans ?_
    simp [Measure.volume_eq_prod]
  have h5 : volume ({x : UpperHalfSpace | x.t ∈ T} ∩ {x | x.z ∈ A}) =
      ∫⁻ t in Set.Ioi 0 ∩ T, ENNReal.ofReal (1 / t ^ 3) := by
    rw [UpperHalfSpace.volume_eq_lintegral (h1.inter h2), h3, Measure.volume_eq_prod,
      setLIntegral_prod _ (by fun_prop)]
    simp [h4]
  have := countable_gaussianTranslations
  rw [isSquareIntegrable_iff (by simp) isFundamentalDomain_gaussianTranslations,
    lintegral_normSq_indicator h1, h5]
  refine ⟨fun h => h.2.2, fun h => ⟨(EquivariantTests.isEquivariant_ofFunction_iff _ _).2 ?_,
    aestronglyMeasurable_indicator h1, h⟩⟩
  rintro ⟨g, m, n, hg⟩ x
  change Set.indicator _ (fun _ => (1 : ℝ)) (g • x) = _
  rw [smul_of_eq hg]
  by_cases hx : x.t ∈ T <;> simp [Set.indicator, hx]

/-- The function that is one on the horoball of the points `(z, t)` with `1 < t` and zero elsewhere
is square integrable on the quotient by the translations by Gaussian integers, since the horoball is
there the neighbourhood of a cusp and has the finite volume `1 / 2`. -/
theorem isSquareIntegrable_horoball : IsSquareIntegrable 1 gaussianTranslations
    (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ)
      (Set.indicator {x | x.t ∈ Set.Ioi 1} fun _ => (1 : ℝ))) := by
  rw [isSquareIntegrable_heights_iff measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one),
    UpperHalfSpace.lintegral_Ioi_inv_cube one_pos]
  exact ENNReal.ofReal_lt_top

/-- The function that is one on the points `(z, t)` with `t < 1` and zero elsewhere is not square
integrable on the quotient by the translations by Gaussian integers, since the volume of the
quotient near the plane `t = 0` is infinite. -/
theorem not_isSquareIntegrable_low : ¬ IsSquareIntegrable 1 gaussianTranslations
    (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ)
      (Set.indicator {x | x.t ∈ Set.Iio 1} fun _ => (1 : ℝ))) := by
  rw [isSquareIntegrable_heights_iff measurableSet_Iio, Set.Ioi_inter_Iio]
  intro h
  have h1 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -3) one_pos).1 ⟨?_, ?_⟩
  · norm_num at h1
  · exact (measurable_id.pow_const _).aestronglyMeasurable
  · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) h
    change ‖t ^ (-3 : ℝ)‖ₑ ≤ _
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_neg ht.1.le, one_div]
    norm_cast

end Published2.FlatForm.HalfSpaceTests

end
