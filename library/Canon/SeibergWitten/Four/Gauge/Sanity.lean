/-
Tests for the gauge action in dimension four.
-/
import Canon.SeibergWitten.Four.Gauge
import Canon.Lemmas.Manifold.SpincFour.FlatTorusForms
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGaugeSpinors
import Canon.Lemmas.Manifold.SpincFour.FlatTorusTwoFrames
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDirac
import Canon.Lemmas.SeibergWitten.Four.GaugeRelation
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance
import Canon.SeibergWitten.Four.Equations.Sanity

/-!
# Tests for gauge equivalence and irreducibility

Gauge equivalence is an equivalence relation and preserves irreducibility and the equations.
On the flat torus
`χ = exp (2 π i x₀)` carries the trivial connection to the one with form `4 π dx₀` and the spinor
`(1, 0)` to `(χ⁻¹, 0)`; changing only the connection, or only the length of the spinor, leaves
the class, and the gauge image of a solution solves the equations.  A spinor vanishing
somewhere but not everywhere is irreducible; on a connected manifold irreducible means that only
the transformation one fixes the configuration, and reducible configurations are fixed by exactly
the constants.
-/

namespace Manifold.SpincStructureFour.GaugeTest

noncomputable section

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix ComplexConjugate

/-- The gauge transformation `χ` carries the trivial configuration with spinor `(1, 0)` to the
connection form `4 π dx₀` and the spinor `(χ⁻¹, 0)`. -/
theorem gaugeEquivalent_winding :
    Configuration.GaugeEquivalent ⟨flatConstConnection 0, constSpinor ![1, 0]⟩
      ⟨flatConstConnection ((4 * Real.pi) • coordForm 0), conjWindingSpinor⟩ := by
  refine ⟨FlatTorus.winding 0, FlatTorus.contMDiff_winding 0, FlatTorus.norm_winding 0,
    fun x => ?_, fun i x _ v => ?_⟩
  · ext a
    fin_cases a <;>
      simp [conjWindingSpinor, constSpinor, Complex.inv_def, Complex.normSq_eq_norm_sq,
        FlatTorus.norm_winding]
  · have hne : FlatTorus.winding 0 x ≠ 0 := fun h => by
      simpa [h] using FlatTorus.norm_winding 0 x
    have e : ∀ d : ℂ, d = 2 * (Real.pi : ℂ) * I * ((coordForm 0 ![v] : ℝ) : ℂ) *
        FlatTorus.winding 0 x → 4 * Real.pi * coordForm 0 ![v] =
          0 + 2 * ((FlatTorus.winding 0 x)⁻¹ * d).im := by
      intro d hd
      rw [hd, mul_comm _ (FlatTorus.winding 0 x), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      simp
      ring
    exact e _ (FlatTorus.mfderiv_winding 0 x v)

/-- The derivative of the spinor `(χ⁻¹, 0)`. -/
theorem spinorDeriv_conjWinding (v : EuclideanSpace ℝ (Fin 4)) (x : FlatTorus 4) :
    spinorDeriv conjWindingSpinor.1 v x =
      ![conj (2 * (Real.pi : ℂ) * I * (v 0 : ℂ) * FlatTorus.winding 0 x), 0] := by
  let L : ℂ →L[ℝ] Fin 2 → ℂ :=
    (LinearMap.toContinuousLinearMap
      ((LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).restrictScalars ℝ)).comp
        Complex.conjCLE.toContinuousLinearMap
  have hf : conjWindingSpinor.1 = L ∘ FlatTorus.winding 0 := funext fun y => by
    ext a; fin_cases a <;> simp [L, conjWindingSpinor]
  rw [spinorDeriv, hf, mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((FlatTorus.contMDiff_winding 0 x).mdifferentiableAt (by norm_num)),
    L.hasFDerivAt.hasMFDerivAt.mfderiv]
  refine (congrArg L (FlatTorus.mfderiv_winding 0 x v)).trans ?_
  ext a; fin_cases a <;> simp [L]

/-- The gauge image of an irreducible solution solves the same equations. -/
theorem isMonopole_gauge_image :
    Configuration.IsMonopole ⟨flatConstConnection ((4 * Real.pi) • coordForm 0), conjWindingSpinor⟩
      (-(1 / 4 : ℝ) • selfDualForm) := by
  obtain ⟨-, hcurv⟩ := EquationsTest.isMonopole_irreducible_example
  refine ⟨⟨_, isDiracOperator_flatDirac _, ?_⟩, fun q => ?_⟩
  · ext1
    funext x
    refine (flatDirac_apply _ _ x).trans ?_
    simp only [spinorDeriv_conjWinding, flatSpinForm_apply]
    rw [Fin.sum_univ_four]
    ext a
    fin_cases a <;>
      simp [flatMatrix_apply, conjWindingSpinor, coordForm_apply, smul_mulVec, one_mulVec,
        map_ofNat]
    ring
  · have e : ∀ α, (flatConstConnection α).curvature = 0 := fun α => funext (extDeriv_constForm α)
    have h := hcurv q
    dsimp only at h ⊢
    rw [e] at h ⊢
    refine h.trans ?_
    have hq : ∀ z : ℂ, ‖z‖ = 1 → spinorQuadratic ![z, 0] = spinorQuadratic ![1, 0] := by
      intro z hz
      rw [show ![z, 0] = z • ![(1 : ℂ), 0] by ext a; fin_cases a <;> simp,
        EquationsTest.spinorQuadratic_smul]
      have : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        simp
      rw [this, one_smul]
    exact (hq _ (by rw [RCLike.norm_conj]; exact FlatTorus.norm_winding 0 q)).symm

/-- Changing only the connection form by `dx₀` leaves the class of a nowhere zero spinor. -/
theorem not_gaugeEquivalent_connection :
    ¬Configuration.GaugeEquivalent ⟨flatConstConnection 0, constSpinor ![1, 0]⟩
      ⟨flatConstConnection (coordForm 0), constSpinor ![1, 0]⟩ := by
  rintro ⟨u, -, -, hψ, hθ⟩
  have hu : u = fun _ => 1 := funext fun x => by
    have h0 := congrFun (hψ x) 0
    simp [constSpinor] at h0
    exact h0
  subst hu
  have h := hθ () (FlatTorus.proj 0) (mem_univ _) (EuclideanSpace.single 0 1)
  rw [mfderiv_const] at h
  change coordForm 0 ![EuclideanSpace.single 0 1] = (0 : ℝ) + 2 * ((1 : ℂ)⁻¹ * 0).im at h
  simp [coordForm_apply] at h

/-- Scaling the spinor leaves the class: gauge transformations have modulus one. -/
theorem not_gaugeEquivalent_scale :
    ¬Configuration.GaugeEquivalent ⟨flatConstConnection 0, constSpinor ![1, 0]⟩
      ⟨flatConstConnection 0, constSpinor ![2, 0]⟩ := by
  rintro ⟨u, -, h1, hψ, -⟩
  have h0 := congrArg norm (congrFun (hψ (FlatTorus.proj 0)) 0)
  simp [constSpinor, h1] at h0

/-- A non-zero spinor and the zero spinor are never gauge equivalent. -/
theorem not_gaugeEquivalent_zero {A A' : DeterminantConnection flatTorus} :
    ¬Configuration.GaugeEquivalent ⟨A, constSpinor ![1, 0]⟩ ⟨A', 0⟩ := by
  rintro ⟨u, -, h1, hψ, -⟩
  have h0 := congrArg norm (congrFun (hψ (FlatTorus.proj 0)) 0)
  simp [constSpinor, h1] at h0

/-- Zero spinors are reducible. -/
theorem not_isIrreducible_zero (A : DeterminantConnection flatTorus) :
    ¬Configuration.IsIrreducible ⟨A, 0⟩ :=
  not_not.2 rfl

/-- A spinor that vanishes at a point but not identically is irreducible. -/
theorem isIrreducible_imWindingSpinor (A : DeterminantConnection flatTorus) :
    imWindingSpinor.1 (FlatTorus.proj 0) = 0 ∧ Configuration.IsIrreducible ⟨A, imWindingSpinor⟩ :=
  ⟨imWindingSpinor_zero, fun h => by
    have h1 := congrArg (fun ψ : flatTorus.plusSections =>
      ψ.1 (FlatTorus.proj (EuclideanSpace.single 0 (1 / 4))) 0) h
    simp only [imWindingSpinor_quarter] at h1
    simp at h1⟩


/-! ### General properties -/

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- A smooth function to the circle whose logarithmic derivative has no imaginary part is locally
constant. -/
theorem isLocallyConstant_of_logDeriv_im_eq_zero {u : M → ℂ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (h1 : ∀ x, ‖u x‖ = 1)
    (h : ∀ x, ∀ v : TangentSpace (𝓡 4) x,
      ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im = 0) : IsLocallyConstant u := by
  refine (IsLocallyConstant.iff_eventually_eq u).2 fun x => ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 4) x).mem_nhds (mem_extChartAt_target x))
  have hsub : ∀ z ∈ Metric.ball (extChartAt (𝓡 4) x x) ρ,
      HasFDerivAt (u ∘ (extChartAt (𝓡 4) x).symm) (0 : _ →L[ℝ] ℂ) z := fun z hz => by
    have hz' := hball hz
    have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
        (extChartAt (𝓡 4) x).symm z :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz')).mdifferentiableAt (by simp)
    have hc := ((hu _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hs.hasMFDerivAt
    have hd := hasMFDerivAt_iff_hasFDerivAt.1 hc
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    set y := (extChartAt (𝓡 4) x).symm z with hy
    have him := h y (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
      (extChartAt (𝓡 4) x).symm z w)
    have hn := hd.norm_sq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' =>
      show (1 : ℝ) = ‖(u ∘ (extChartAt (𝓡 4) x).symm) z'‖ ^ 2 by simp [h1])
    have hre := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L w)
      (hn.unique (hasFDerivAt_const (1 : ℝ) z))
    have key : ∀ a d : ℂ, ‖a‖ = 1 → (a⁻¹ * d).im = 0 → inner ℝ a d = (0 : ℝ) → d = 0 := by
      intro a d ha h₁ h₂
      have hne : a ≠ 0 := fun h0 => by simp [h0] at ha
      rw [Complex.inner] at h₂
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ha] at h₁
      have h₃ : a⁻¹ * d = 0 := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ha]
        refine Complex.ext ?_ (by simpa using h₁)
        simp [mul_comm d] at h₂ ⊢
        linarith
      exact (mul_eq_zero.1 h₃).resolve_left (inv_ne_zero hne)
    refine key (u y) _ (h1 y) him ?_
    rw [two_smul] at hre
    exact add_self_eq_zero.1 hre
  filter_upwards [(isOpen_extChartAt_preimage' (I := 𝓡 4) x
    (Metric.isOpen_ball (x := extChartAt (𝓡 4) x x) (ε := ρ))).mem_nhds
      ⟨mem_extChartAt_source x, Metric.mem_ball_self hρ⟩] with y hy
  have hc := (convex_ball (extChartAt (𝓡 4) x x) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := u ∘ (extChartAt (𝓡 4) x).symm)
    (fun z hz => (hsub z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hsub z hz).fderiv])
    hy.2 (Metric.mem_ball_self hρ)
  rw [Function.comp_apply, Function.comp_apply, (extChartAt (𝓡 4) x).left_inv hy.1,
    extChartAt_to_inv] at hc
  exact hc

/-- On a connected manifold the irreducible configurations are those fixed by the transformation
`1` alone. -/
theorem isIrreducible_iff_trivial_stabiliser [ConnectedSpace M] (c : Configuration S) :
    c.IsIrreducible ↔ ∀ u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u → (∀ x, ‖u x‖ = 1) →
      (∀ x, c.spinor.1 x = (u x)⁻¹ • c.spinor.1 x) →
      (∀ i, ∀ x ∈ S.baseSet i, ∀ v : TangentSpace (𝓡 4) x,
        2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im = 0) → ∀ x, u x = 1 := by
  refine ⟨fun hc u hu h1 hψ hd x => ?_, fun h h0 => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 fun h => hc (Subtype.ext h)
    have hlc := isLocallyConstant_of_logDeriv_im_eq_zero hu h1 fun y v => by
      linarith [hd (S.indexAt y) y (S.mem_baseSet_at y) v]
    rw [hlc.apply_eq_of_preconnectedSpace x x₀]
    have h2 : ((u x₀)⁻¹ - 1) • c.spinor.1 x₀ = 0 := by rw [sub_smul, ← hψ, one_smul, sub_self]
    exact inv_eq_one.1 (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hx₀))
  · have hne : ((-1 : ℂ)) ≠ 1 := by norm_num
    refine hne (h (fun _ => -1) contMDiff_const (fun _ => by simp) (fun x => ?_) (fun i x _ v => ?_)
      (Classical.arbitrary M))
    · simp [h0]
    · simp [mfderiv_const]
      change ((-1 : ℂ) * 0).im = 0
      simp

/-- A reducible configuration on a connected manifold is fixed by the constant transformations
and by no others. -/
theorem stabiliser_of_not_isIrreducible [ConnectedSpace M] {c : Configuration S}
    (hc : ¬c.IsIrreducible) {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (h1 : ∀ x, ‖u x‖ = 1) :
    ((∀ x, c.spinor.1 x = (u x)⁻¹ • c.spinor.1 x) ∧
      ∀ i, ∀ x ∈ S.baseSet i, ∀ v : TangentSpace (𝓡 4) x,
        2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im = 0) ↔
      ∀ x y, u x = u y := by
  refine ⟨fun h x y => ?_, fun h => ⟨fun x => ?_, fun i x _ v => ?_⟩⟩
  · exact (isLocallyConstant_of_logDeriv_im_eq_zero hu h1 fun z v => by
      linarith [h.2 (S.indexAt z) z (S.mem_baseSet_at z) v]).apply_eq_of_preconnectedSpace x y
  · simp [not_not.1 hc]
  · rw [show u = fun _ => u x from funext fun y => h y x, mfderiv_const]
    change 2 * ((u x)⁻¹ * 0).im = 0
    simp

/-- Gauge equivalence is an equivalence relation. -/
theorem gaugeEquivalent_equivalence :
    Equivalence (Configuration.GaugeEquivalent : Configuration S → Configuration S → Prop) :=
  Configuration.gaugeEquivalent_equivalence S

/-- Gauge equivalent configurations are irreducible together. -/
theorem isIrreducible_iff_of_gaugeEquivalent {c c' : Configuration S}
    (h : Configuration.GaugeEquivalent c c') : c.IsIrreducible ↔ c'.IsIrreducible :=
  h.isIrreducible_iff

/-- Gauge equivalent configurations solve the equations together. -/
theorem isMonopole_iff_of_gaugeEquivalent {c c' : Configuration S}
    (h : Configuration.GaugeEquivalent c c')
    (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    c.IsMonopole η ↔ c'.IsMonopole η :=
  h.isMonopole_iff

end General

end

end Manifold.SpincStructureFour.GaugeTest
