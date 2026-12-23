/-
Tests for the coherent orientations of model operators.
-/
import Canon.Published5.ModelOrientation
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.Links5.ClassOrientation
import Canon.Lemmas.Links5.CoherentOrientationExists
import Canon.Lemmas.Published5.SphereSplicing

/-!
# Tests for the coherent orientations of model operators

* The operator kills holomorphic functions; the constants `i α`, where `α` is no multiple of `π`,
  are nondegenerate ends and zero is not.
* The potential that rises from `-i π / 2` to `i π / 2` has a framing with one equation, and the
  operators with given ends form an affine space.
* Every coherent orientation gives the sign one to an invertible operator that does not depend on
  time, framed by no unknown and no equation, and is unchanged when both ends move by `2 π i k`.
* A function with a simple positive zero splices in a sphere, its conjugate does not, and with the
  sphere a static operator becomes one that is oriented by the value at a point.
* In dimension zero the sign of the determinant is the only coherent orientation, and in every
  dimension the diagonal ends have one.
* A coherent orientation of the model operators orients the determinant lines over all homotopy
  classes of disks of every Heegaard diagram: it is a coherent system of orientations of the diagram
  read in frames.
-/

noncomputable section

open scoped Manifold ContDiff Real ComplexConjugate Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.PointOrientation Published5.StepOperator Published5.SphereSplicing

namespace Published5.ModelOrientationSanity

section Operator

variable {d : ℕ}

/-- The operator on the strip. -/
theorem modelOperator_apply {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {ξ : ℝ × ℝ → Fin d → ℂ}
    {p : ℝ × ℝ} (hp : p ∈ strip) : modelOperator B ξ p =
      fderivWithin ℝ ξ strip p (1, 0) + Complex.I • fderivWithin ℝ ξ strip p (0, 1) + B p (ξ p) :=
  if_pos hp

/-- **Holomorphic functions are solutions.**  Without a potential the operator kills `h (s + i t)`
for every holomorphic `h`. -/
theorem modelOperator_zero_comp {h : ℂ → Fin d → ℂ} (hh : Differentiable ℂ h) :
    modelOperator 0 (fun p => h (p.1 + p.2 * Complex.I)) = 0 := by
  funext p
  by_cases hp : p ∈ strip
  · have e : (fun p : ℝ × ℝ => h (p.1 + p.2 * Complex.I)) = h ∘ Complex.equivRealProdCLM.symm :=
      funext fun p => congrArg h (Complex.equivRealProdCLM_symm_apply p).symm
    have hc := ((hh _).hasFDerivAt.restrictScalars ℝ).comp p
      Complex.equivRealProdCLM.symm.hasFDerivAt
    rw [modelOperator_apply hp, e, (hc.hasFDerivWithinAt (s := strip)).fderivWithin
      (uniqueDiffOn_strip p hp)]
    have h1 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I • (1 : ℂ) := by
      simp [Complex.equivRealProdCLM_symm_apply]
    have h2 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
      simp [Complex.equivRealProdCLM_symm_apply]
    show fderiv ℂ h _ (Complex.equivRealProdCLM.symm (1, 0)) +
      Complex.I • fderiv ℂ h _ (Complex.equivRealProdCLM.symm (0, 1)) + 0 = 0
    rw [h1, h2, map_smul, smul_smul, Complex.I_mul_I]
    simp
  · exact if_neg hp

end Operator

section Ends

theorem isScalarRep_modelRep {a : ℝ → ℝ} : IsScalarRep (modelRep fun p => scalar (a p.2))
    (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) a :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Nondegenerate ends**: the constants `i α`, where `α` is no multiple of `π`, from two lines at
the angle `α`. -/
theorem isNondegenerateEnd_scalar {α : ℝ} (hα : ∀ n : ℤ, α ≠ n * π) :
    IsNondegenerateEnd fun _ => scalar α := by
  rw [scalar_eq_diagI]
  exact ⟨contDiffOn_const, bijOn_diagI fun _ => hα⟩

/-- **A degenerate end**: the constant zero, from one line taken twice. -/
theorem not_isNondegenerateEnd_zero :
    ¬ IsNondegenerateEnd fun _ : ℝ => (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) := by
  rintro ⟨-, -, -, hsurj⟩
  obtain ⟨ξ, hξ, he⟩ := hsurj (toSection_mem_stripTargets
    ((isRapid_coord bigonVelocity_mem.1).const_mul Complex.I))
  set f := fun p => ξ p 0
  have hf : IsRapid f := isRapid_coord hξ.1
  have hr : IsScalarRep (modelRep fun _ => (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)))
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) fun _ => 0 :=
    ⟨fun _ _ _ => rfl, fun _ _ w => by simp [modelRep, StripRep.potential]⟩
  have heq : ∀ p ∈ strip, -Complex.I * dsWithin f p + dtWithin f p =
      ((Real.cosh (π / 2 * p.2))⁻¹ : ℝ) := fun p hp => by
    have h := (hr.operator_apply (hξ.1.2.1.differentiableOn (by simp)) hp).symm.trans
      ((congrFun (congrFun he p) 0).trans (toSection_apply hp 0))
    have h' := mul_left_cancel₀ Complex.I_ne_zero h
    rw [bigonVelocity, toSection_apply hp] at h'
    simpa [modeOperator] using h'
  have hslice := fun {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g strip) t => continuousOn_slice hg t
  have hode : ∀ t, HasDerivAt (coeffAt 0 f) (Real.cosh (π / 2 * t))⁻¹ t := fun t => by
    refine (hasDerivAt_coeffAt hf 0 t).congr_deriv ?_
    have e : modeCoeff 0 (fun s => dtWithin f (s, t)) = modeCoeff 0 fun s =>
        ((Real.cosh (π / 2 * t))⁻¹ : ℝ) - -Complex.I * dsWithin f (s, t) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have := heq (s, t) (mem_strip hs)
      exact congrArg (fun z : ℂ => (z * conj (stripMode 0 s)).re) (by linear_combination this)
    show modeCoeff 0 (fun s => dtWithin f (s, t)) = _
    rw [e, modeCoeff_sub (u := fun _ => (((Real.cosh (π / 2 * t))⁻¹ : ℝ) : ℂ))
        (v := fun x => -Complex.I * dsWithin f (x, t)) continuousOn_const
        (continuousOn_const.mul (hslice hf.dsWithin.continuousOn t)) 0,
      modeCoeff_ds (hslice hf.continuousOn t) (hslice hf.dsWithin.continuousOn t)
        (fun s hs => hasDerivWithinAt_across hf.differentiableOn hs t) ((hξ.2 t).1 0)
        ((hξ.2 t).2 0)]
    generalize (Real.cosh (π / 2 * t))⁻¹ = v
    simp [modeCoeff, stripMode]
  have hmono : StrictMono (coeffAt 0 f) := strictMono_of_deriv_pos fun t => by
    rw [(hode t).deriv]
    exact inv_pos.2 (Real.cosh_pos _)
  obtain ⟨δ, hδ, C, -, hC⟩ := hf.exists_bound
  have hb : ∀ t, |coeffAt 0 f t| ≤ C * Real.exp (-δ * |t|) := fun t =>
    abs_modeCoeff_le_sup (fun s hs => hC (s, t) (mem_strip hs)) 0
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t : ℝ => |t|) l atTop →
      Tendsto (coeffAt 0 f) l (𝓝 0) := fun hl =>
    squeeze_zero_norm hb (by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop hδ)).const_mul C
      simpa [Function.comp_def] using h)
  have h1 := hmono.monotone.ge_of_tendsto (hlim tendsto_abs_atTop_atTop) 1
  have h0 := hmono.monotone.le_of_tendsto (hlim tendsto_abs_atBot_atTop) 0
  exact absurd (hmono (zero_lt_one (α := ℝ))) (by linarith)

/-- **An operator of index one**: the potential `i a(t)`, where `a` rises from `-π/2` to `π/2`, has
the constants `-i π / 2` and `i π / 2` as its ends. -/
theorem hasEnds_step : HasEnds univ (fun p => scalar (step p.2))
    (fun _ => scalar (((-1 : ℤˣ) : ℤ) * (π / 2))) fun _ => scalar (((1 : ℤˣ) : ℤ) * (π / 2)) :=
  ⟨(contDiff_scalar.comp (contDiff_step.comp contDiff_snd)).contDiffOn,
    ⟨mem_univ _, isNondegenerateEnd_scalar (ne_of_odd (-1) (by push_cast; ring)),
      convergesAtEnd_step _⟩,
    mem_univ _, isNondegenerateEnd_scalar (ne_of_odd 0 (by push_cast; ring)), convergesAtEnd_step _⟩

/-- It is onto with a kernel of dimension one, and so framed by one equation. -/
theorem isModelFraming_step : IsModelFraming (fun p => scalar (step p.2)) valueBorder :=
  StepOperator.isFraming isScalarRep_modelRep

end Ends

section Segment

variable {d : ℕ} {E : Set (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Convergence to the same function is kept under affine combinations. -/
theorem convergesAtEnd_segment {σ : ℤˣ} (hb : ContDiffOn ℝ ∞ b (Icc 0 1))
    (hB : ContDiffOn ℝ ∞ B strip) (hB' : ContDiffOn ℝ ∞ B' strip) (h : ConvergesAtEnd B b σ)
    (h' : ConvergesAtEnd B' b σ) (τ : ℝ) :
    ConvergesAtEnd (fun p => (1 - τ) • B p + τ • B' p) b σ := by
  have hb' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => b p.1) strip :=
    hb.comp contDiffOn_fst fun p hp => hp.1
  have key := convergesAtEnd_combination (f := fun p => B p - b p.1) (g := fun p => B' p - b p.1)
    (l := 0) (m := 0) (σ := σ) (hB.sub hb') (hB'.sub hb') (by simpa [ConvergesAtEnd] using h)
    (by simpa [ConvergesAtEnd] using h') (1 - τ) τ
  have e : ∀ p : ℝ × ℝ, (1 - τ) • B p + τ • B' p - b p.1 =
      (1 - τ) • (B p - b p.1) + τ • (B' p - b p.1) := fun p => by module
  simpa [ConvergesAtEnd, e] using key

/-- **The operators with given ends form an affine space**: the segment between two of them is a
deformation. -/
theorem isDeformation_segment (h : HasEnds E B b c) (h' : HasEnds E B' b c) :
    IsDeformation E (fun τ p => (1 - τ) • B p + τ • B' p) b c := by
  refine ⟨fun τ _ => ⟨(h.1.const_smul (1 - τ)).add (h'.1.const_smul τ), ⟨h.2.1.1, h.2.1.2.1,
    convergesAtEnd_segment h.2.1.2.1.1 h.1 h'.1 h.2.1.2.2 h'.2.1.2.2 τ⟩, h.2.2.1, h.2.2.2.1,
    convergesAtEnd_segment h.2.2.2.1.1 h.1 h'.1 h.2.2.2.2 h'.2.2.2.2 τ⟩, ?_, fun ε hε => ?_⟩
  · have h1 := h.1.continuousOn.comp (continuousOn_snd (s := Icc (0 : ℝ) 1 ×ˢ strip))
      fun a ha => ha.2
    have h2 := h'.1.continuousOn.comp (continuousOn_snd (s := Icc (0 : ℝ) 1 ×ˢ strip))
      fun a ha => ha.2
    exact ((continuousOn_const.sub continuousOn_fst).smul h1).add (continuousOn_fst.smul h2)
  · have hs : ∀ {x y z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
        ‖x - z‖ ≤ ε / 2 → ‖y - z‖ ≤ ε / 2 → ‖(1 - τ) • x + τ • y - z‖ < ε := by
      intro x y z τ hτ hx hy
      have e : (1 - τ) • x + τ • y - z = (1 - τ) • (x - z) + τ • (y - z) := by module
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2), Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.1, hτ.2, mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left hy hτ.1]
    obtain ⟨R₁, h₁⟩ := exists_norm_sub_le_of_convergesAtEnd h.2.1.2.2 (half_pos hε)
    obtain ⟨R₂, h₂⟩ := exists_norm_sub_le_of_convergesAtEnd h'.2.1.2.2 (half_pos hε)
    obtain ⟨R₃, h₃⟩ := exists_norm_sub_le_of_convergesAtEnd h.2.2.2.2 (half_pos hε)
    obtain ⟨R₄, h₄⟩ := exists_norm_sub_le_of_convergesAtEnd h'.2.2.2.2 (half_pos hε)
    refine ⟨max (max R₁ R₂) (max R₃ R₄), fun τ hτ s hs' t ht => ?_⟩
    simp only [ge_iff_le, max_le_iff] at ht
    have hm : ∀ t : ℝ, (s, t) ∈ strip := fun t => ⟨hs', mem_univ _⟩
    exact ⟨hs hτ (h₁ (s, -t) (hm _) (by simpa using ht.1.1))
        (h₂ (s, -t) (hm _) (by simpa using ht.1.2)),
      hs hτ (h₃ (s, t) (hm _) (by simpa using ht.2.1)) (h₄ (s, t) (hm _) (by simpa using ht.2.2))⟩

end Segment

section Static

variable {d : ℕ} {E : Set (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- An operator that does not depend on time has its ends. -/
theorem hasEnds_static {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hE : b ∈ E)
    (hb : IsNondegenerateEnd b) : HasEnds E (fun p => b p.1) b b :=
  ⟨hb.1.comp contDiffOn_fst fun _ hp => hp.1, ⟨hE, hb, convergesAtEnd_static b _⟩, hE, hb,
    convergesAtEnd_static b _⟩

/-- An operator that does not depend on time is framed by no unknown and no equation. -/
theorem isModelFraming_noBorder {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hb : IsNondegenerateEnd b) : IsModelFraming (fun p => b p.1) (noBorder d) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun η hη y => ?_⟩
  have : IsEmpty (Fin (noBorder d).m) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨ξ, hξ, rfl⟩ := hb.2.surjOn hη
  refine ⟨(ξ, Fin.elim0), ⟨hξ, Prod.ext (by simp [Border.extend]) (funext fun i => i.elim0)⟩,
    fun x hx => Prod.ext (hb.2.injOn hx.1 hξ ?_) (funext fun i => i.elim0)⟩
  simpa [Border.extend] using (Prod.ext_iff.1 hx.2).1

/-- **Static operators** are oriented by the framing with no unknown and no equation. -/
theorem sgn_noBorder (h : IsCoherentOrientation E sgn) {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hE : b ∈ E) (hb : IsNondegenerateEnd b) : sgn (fun p => b p.1) (noBorder d) = 1 := by
  have he := hasEnds_static hE hb
  have hf := isModelFraming_noBorder hb
  obtain ⟨T₀, hT⟩ := h.glue _ _ b b b _ _ 0 he he (fun s _ t _ => ⟨rfl, rfl⟩) hf hf
  have h' := hT T₀ le_rfl
  rw [glue_self fun p t => ⟨rfl, rfl, rfl, rfl⟩,
    eq_noBorder (b := ((noBorder d).transport _ _).append _) rfl rfl] at h'
  change sgn (fun p => b p.1) _ = _ at h'
  rcases h.eq_one_or _ b b _ he hf with e | e
  · exact e
  · rw [e] at h'
    norm_num [show (noBorder d).m = 0 from rfl] at h'

end Static

section Turn

variable {d : ℕ}

/-- The trivialisation that turns `k` times. -/
def fullTurn (k : ℤ) (s : ℝ) : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Complex.exp (2 * π * Complex.I * k * s)) (Complex.exp_ne_zero _))

theorem turnSection_fullTurn (k : ℤ) (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    turnSection (fullTurn k) ξ p = Complex.exp (2 * π * Complex.I * k * p.1) • ξ p := rfl

theorem isTrivialisation_fullTurn (k : ℤ) : IsTrivialisation (fullTurn (d := d) k) := by
  refine ⟨?_, ContinuousLinearEquiv.ext (funext fun v => ?_),
    ContinuousLinearEquiv.ext (funext fun v => ?_)⟩
  · have e : (fun s => (fullTurn (d := d) k s : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) = fun s : ℝ =>
        Complex.exp (2 * π * Complex.I * k * s) • ContinuousLinearMap.id ℂ (Fin d → ℂ) :=
      funext fun s => ContinuousLinearMap.ext fun v => rfl
    rw [e]
    exact (((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).smul contDiff_const).contDiffOn
  · show Complex.exp (2 * π * Complex.I * k * (0 : ℝ)) • v = v
    simp
  · show Complex.exp (2 * π * Complex.I * k * (1 : ℝ)) • v = v
    rw [show 2 * π * Complex.I * k * (1 : ℝ) = k * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_smul]

/-- A turn changes the potential by a constant. -/
theorem modelOperator_fullTurn (k : ℤ) (a : ℝ → ℝ) {ξ : ℝ × ℝ → Fin 1 → ℂ}
    (hξ : DifferentiableOn ℝ ξ strip) :
    modelOperator (fun p => scalar (a p.2 - 2 * π * k)) (turnSection (fullTurn k) ξ) =
      turnSection (fullTurn k) (modelOperator (fun p => scalar (a p.2)) ξ) := by
  funext p
  by_cases hp : p ∈ strip
  · have hu : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (2 * π * Complex.I * k * q.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (Complex.exp (2 * π * Complex.I * k * p.1) * (2 * π * Complex.I * k))) p := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (2 * π * Complex.I * k * s))
          (Complex.exp (2 * π * Complex.I * k * p.1) * (2 * π * Complex.I * k)) p.1 := by
        have := ((hasDerivAt_id (p.1 : ℂ)).const_mul (2 * π * Complex.I * k)).cexp.comp_ofReal
        simpa using this
      exact h1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h := hu.hasFDerivWithinAt (s := strip) |>.smul (hξ p hp).hasFDerivWithinAt
    rw [turnSection_fullTurn k (modelOperator _ ξ), modelOperator_apply hp, modelOperator_apply hp,
      turnSection_fullTurn k ξ, show turnSection (fullTurn k) ξ =
        (fun q : ℝ × ℝ => Complex.exp (2 * π * Complex.I * k * q.1)) • ξ from rfl,
      h.fderivWithin (uniqueDiffOn_strip p hp)]
    funext j
    simp [scalar]
    ring
  · rw [turnSection_fullTurn]
    exact (if_neg hp).trans (by rw [show modelOperator _ ξ p = 0 from if_neg hp, smul_zero])

/-- **Shifting both ends** by `2 π i k` does not change the sign of an operator of index one. -/
theorem sgn_fullTurn {E : Set (ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))}
    {sgn : (ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → StripBorder 1 → ℤ}
    (h : IsCoherentOrientation E sgn) {a : ℝ → ℝ} {k : ℤ}
    {b c b' c' : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hB : HasEnds E (fun p => scalar (a p.2)) b c)
    (hB' : HasEnds E (fun p => scalar (a p.2 - 2 * π * k)) b' c')
    (hf : IsModelFraming (fun p => scalar (a p.2)) valueBorder) :
    sgn (fun p => scalar (a p.2 - 2 * π * k)) valueBorder =
      sgn (fun p => scalar (a p.2)) valueBorder := by
  have e : valueBorder.transport (turnSection (fullTurn k))
      (turnSection fun s => (fullTurn k s).symm) = valueBorder := by
    have h0 : (fullTurn k 0 : (Fin 1 → ℂ) ≃L[ℂ] (Fin 1 → ℂ)).symm = .refl ℂ _ := by
      rw [(isTrivialisation_fullTurn k).2.1]
      rfl
    refine congrArg (fun z => (⟨0, 1, z⟩ : StripBorder 1)) (Prod.ext (funext fun j => j.elim0)
      (Prod.ext (funext fun ξ => funext fun _ => ?_) rfl))
    show (((fullTurn k 0).symm (ξ (0, 0))) 0).re = (ξ (0, 0) 0).re
    rw [h0]
    rfl
  rw [← h.turn _ b c _ b' c' (fullTurn k) valueBorder hB hB' (isTrivialisation_fullTurn k)
    (fun ξ hξ => modelOperator_fullTurn k a (hξ.1.2.1.differentiableOn (by simp))) hf, e]

end Turn

section Sphere

/-- **A sphere spliced into the line bundle**, by a function with a simple positive zero. -/
theorem isSplicing_sphereMap : IsSplicing sphereMap (1 / 2, 0) (.proj 0) := by
  have h := isInsertion_sphereMap (a := fun _ => 0) (isPotential_scalar 0)
  obtain ⟨h0, c, hc, h1, h2⟩ := fderivWithin_sphereMap
  exact ⟨contDiff_sphereMap.contDiffOn, sphereMap_edges, ⟨2, fun s _ t ht => sphereMap_far s ht⟩,
    h.interior 0, fun p hp hq => h.bijective p hp fun ⟨_, e⟩ => hq e.symm, h.surjective 0,
    h.eq_zero_iff 0, 1, by rw [h0]; rfl, by rw [h1]; simpa using hc, by rw [h1, h2]; simp⟩

/-- A negative zero splices in no sphere: the function of the example may not be conjugated. -/
theorem not_isSplicing_conj : ¬ IsSplicing
    (fun p => conj (zeroFactor 1 p) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (1 / 2, 0)
      (.proj 0) := by
  rintro ⟨-, -, -, hmem, -, -, -, w, -, h1, h2⟩
  have hq : zeroPoint 1 0 = (1 / 2, 0) := by simp [zeroPoint, zeroHeight]
  have hz := (fderiv_zeroFactor 1 0).2
  rw [hq] at hz
  have hd := ((Complex.conjCLE.hasFDerivAt.comp ((1 / 2, 0) : ℝ × ℝ)
    ((contDiff_zeroFactor 1).differentiable (by simp) _).hasFDerivAt).smul_const
      (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))).hasFDerivWithinAt (s := strip)
  have e := hd.fderivWithin (uniqueDiffOn_strip _ ⟨Ioo_subset_Icc_self hmem.1, mem_univ _⟩)
  have hv : ∀ z, fderivWithin ℝ (fun p => conj (zeroFactor 1 p) •
      ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) strip (1 / 2, 0) z w 0 =
        conj (fderiv ℝ (zeroFactor 1) (1 / 2, 0) z) * w 0 := fun z =>
    congrFun (DFunLike.congr_fun (DFunLike.congr_fun e z) w) 0
  replace h2 := ((hv _).symm.trans h2).trans (congrArg (Complex.I * ·) (hv _))
  rw [hz, map_mul, Complex.conj_I] at h2
  refine h1 ((hv _).trans ((mul_eq_zero.1 (?_ : 2 * Complex.I * _ = 0)).resolve_left (by simp)))
  linear_combination -h2

/-- **The sphere has its complex orientation**: spliced into the operator with the constant
potential `-i π / 2`, it gives one of index two, with the ends `-i π / 2` and `3 i π / 2`, that is
oriented by the value at an interior point. -/
theorem sgn_sphere {E : Set (ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))}
    {sgn : (ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → StripBorder 1 → ℤ}
    (h : IsCoherentOrientation E sgn) (h₁ : (fun _ => scalar (-(π / 2))) ∈ E)
    (h₂ : (fun _ => scalar (3 * π / 2)) ∈ E) :
    sgn (spherePotential fun _ => -(π / 2)) pointBorder = 1 := by
  have hi := isInsertion_sphereMap (a := fun _ => -(π / 2)) (isPotential_scalar (-(π / 2)))
  have hg : ∀ n : ℤ, -(π / 2) ≠ n * π := ne_of_odd (-1) (by push_cast; ring)
  have hend := isNondegenerateEnd_scalar hg
  have he := convergesAtEnd_spherePotential (a := fun _ => -(π / 2)) (γ := 3 * π / 2) (by ring)
    (isPotential_scalar (-(π / 2)))
  have hB' : HasEnds E (spherePotential fun _ => -(π / 2)) _ _ :=
    ⟨hi.potential'.contDiffOn, ⟨h₁, hend, he.1⟩, h₂,
      isNondegenerateEnd_scalar (ne_of_odd 1 (by push_cast; ring)), he.2⟩
  have hf := isModelFraming_noBorder hend
  have := h.sphere _ _ _ _ _ _ sphereMap (1 / 2, 0) (.proj 0) (noBorder 1) (fun _ => Fin.elim0)
    (hasEnds_static h₁ hend) hB' isSplicing_sphereMap hi.operator_comp
    (fun _ _ => funext fun i => i.elim0) hf (hi.isFraming_sphereSumBorder (fun _ => hg)
      (fun _ => hg) hf (fun i => i.elim0) fun _ _ => funext fun i => i.elim0)
  rw [← sgn_noBorder h h₁ hend, ← sphereSumBorder_noBorder fun _ => Fin.elim0]
  exact this

end Sphere

section Zero

/-- In dimension zero there is one end, and it is nondegenerate. -/
theorem hasEnds_zero (B : ℝ × ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ))
    (b c : ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) : HasEnds univ B b c := by
  have h : ∀ b : ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), IsNondegenerateEnd b := fun b =>
    ⟨contDiffOn_of_subsingleton, fun _ _ => stripTargets_zero ▸ mem_univ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ => ⟨0, stripSections_zero ▸ mem_univ _, Subsingleton.elim _ _⟩⟩
  exact ⟨contDiffOn_of_subsingleton, ⟨mem_univ _, h b, convergesAtEnd_subsingleton _ _ _⟩,
    mem_univ _, h c, convergesAtEnd_subsingleton _ _ _⟩

/-- **Dimension zero.**  A framing is an invertible matrix, and the only coherent orientation is the
sign of its determinant. -/
theorem isCoherentOrientation_zero_iff
    {sgn : (ℝ × ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) → StripBorder 0 → ℤ} :
    IsCoherentOrientation univ sgn ↔ ∀ B k ψ Q A, IsModelFraming B ⟨k, k, ψ, Q, A⟩ →
      sgn B ⟨k, k, ψ, Q, A⟩ = SignType.sign A.det := by
  have hD : ∀ B : ℝ × ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), modelOperator B = nullOperator :=
    fun B => operator_eq _ _
  have hM : ∀ {B f}, IsModelFraming B f → f.IsFraming nullOperator (stripSections 0)
      (stripTargets 0) (stripForms 0) := fun {B _} h => by rwa [IsModelFraming, hD] at h
  have hsgn : ∀ {B B' f}, sgn B f = sgn B' f := fun {B B' _} => by rw [Subsingleton.elim B B']
  constructor
  · intro h B k ψ Q A hf
    have he := hasEnds_zero B 0 0
    have h0 : IsModelFraming B emptyBorder := by rw [IsModelFraming, hD]; exact isFraming_empty
    have h1 : sgn B emptyBorder = 1 := by
      obtain ⟨T₀, hT⟩ := h.glue B B 0 0 0 _ _ 0 he he
        (fun _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩) h0 h0
      have h' := hT T₀ le_rfl
      rw [transport_eq, transport_eq, eq_noBorder (b := emptyBorder.append _) rfl rfl,
        hsgn (B' := B)] at h'
      change sgn B emptyBorder = _ at h'
      rcases h.eq_one_or B 0 0 _ he h0 with e | e
      · exact e
      · simp [e] at h'
    rw [h.mul_relSign B 0 0 _ _ he h0 hf, h1, one_mul, hD]
    exact nullSign_eq_sign_det ψ Q A (hM hf)
  · intro h
    have key : ∀ {B f}, IsModelFraming B f → sgn B f = nullSign f := fun {B f} hf => by
      obtain ⟨m, n, ψ, Q, A⟩ := f
      obtain rfl : m = n := m_eq_n (hM hf)
      rw [h B m ψ Q A hf, nullSign_eq_sign_det ψ Q A (hM hf)]
    refine ⟨fun B b c f _ hf => ?_, fun B b c f g _ hf hg => ?_, fun B b c f g σ hB hf hg hσ => ?_,
      fun B b c B' b' c' u f _ _ _ _ hf => ?_, fun B b c f r _ hf => ?_,
      fun B B' b c e f f' R _ _ _ hf hf' => ⟨0, fun T _ => ?_⟩,
      fun _ _ _ _ _ _ M q v f Q _ _ hM => ?_⟩
    · rw [key hf]
      exact isUnit_nullSign (hM hf)
    · rw [key hf, key hg, hD]
      exact nullSign_mul_relSign (hM hf) (hM hg)
    · have h' : TransportSign (fun _ => nullOperator) (stripSections 0) (stripTargets 0)
          (stripForms 0) f g σ := by
        convert hσ using 2
      rw [key hf, key hg, nullSign_mul_relSign (hM hf) (hM hg),
        TransportSign.eq_sign h' (transportSign_null (hM hf)), mul_comm]
    · rw [transport_eq, hsgn]
    · rw [transport_eq, hsgn]
    · have ha := nullSign_append (hM hf) (hM hf')
      rw [transport_eq, transport_eq, key (B := B) hf, key (B := B') hf', hsgn (B' := B),
        key (by rw [IsModelFraming, hD]; exact ha.1)]
      exact ha.2
    · obtain ⟨w, hw⟩ := hM.2.2.2.2.2.1 1
      rw [Subsingleton.elim w 0, map_zero] at hw
      exact absurd hw zero_ne_one

end Zero

/-- **Existence.**  The constant ends `i a`, for the diagonal matrices `a` of real numbers none of
which is a multiple of `π`, have a coherent orientation. -/
theorem exists_isCoherentOrientation (d : ℕ) : ∃ sgn, IsCoherentOrientation
    {b | ∃ a : Fin d → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * π) ∧
      ∀ s v k, b s v k = Complex.I * a k * v k} sgn :=
  Links5.exists_isCoherentOrientation d

/-- **Existence with the values of the examples**: there is one with the sign one for the operator
with the constant potential `-i π / 2` and for that with a sphere spliced in. -/
theorem exists_sgn_sphere : ∃ sgn, IsCoherentOrientation
    {b | ∃ a : Fin 1 → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * π) ∧
      ∀ s v k, b s v k = Complex.I * a k * v k} sgn ∧
    sgn (fun _ => scalar (-(π / 2))) (noBorder 1) = 1 ∧
      sgn (spherePotential fun _ => -(π / 2)) pointBorder = 1 := by
  obtain ⟨sgn, h⟩ := exists_isCoherentOrientation 1
  have hg : ∀ n : ℤ, -(π / 2) ≠ n * π := ne_of_odd (-1) (by push_cast; ring)
  have h₁ := scalar_mem_ends hg
  exact ⟨sgn, h, sgn_noBorder h h₁ (isNondegenerateEnd_scalar hg),
    sgn_sphere h h₁ (scalar_mem_ends (ne_of_odd 1 (by push_cast; ring)))⟩

/-- **Classes of disks.**  Every coherent orientation whose ends include the diagonal ones gives a
coherent system of orientations of every Heegaard diagram `D`: along every disk of every class there
is a frame in which the operator is a model operator, and its determinant line is oriented as that
of this model operator. -/
theorem exists_orientations {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M} (D : AnalyticDiagram o)
    {E : Set (ℝ → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (D.genus + 1 - 1) → ℂ))}
    (hE : {b | ∃ a : Fin (D.genus + 1 - 1) → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * π) ∧
      ∀ s v k, b s v k = Complex.I * a k * v k} ⊆ E)
    {sgn : (ℝ × ℝ → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (D.genus + 1 - 1) → ℂ)) →
      StripBorder (D.genus + 1 - 1) → ℤ} (h : IsCoherentOrientation E sgn) :
    ∃ w : D.Orientations, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      (r : StripRep (D.genus + 1 - 1) D.SymProduct), r.IsOver φ →
        ∃ q : StripRep (D.genus + 1 - 1) D.SymProduct, q.IsOver φ ∧ q.map = r.map ∧
          q.operator (complexStructurePath D.SymProduct) = modelOperator q.potential ∧
          ∀ f, IsModelFraming q.potential f →
            w.sign φ (complexStructurePath D.SymProduct) q f = sgn q.potential f := by
  obtain ⟨w, hw⟩ := Links5.exists_orientations D hE h
  refine ⟨w, fun x y φ r hr => ?_⟩
  obtain ⟨q, h1, h2, -, h3, h4⟩ := hw x y φ r hr
  exact ⟨q, h1, h2, h3, h4⟩

end Published5.ModelOrientationSanity

end
