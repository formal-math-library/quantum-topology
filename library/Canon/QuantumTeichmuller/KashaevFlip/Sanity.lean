/-
Tests for Kashaev's flip operator.
-/
import Canon.QuantumTeichmuller.KashaevFlip
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Analysis.UnitaryGroup
import Canon.Lemmas.Analysis.UnitaryGroup.Generator
import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslationProduct
import Canon.Lemmas.Analysis.UnitaryGroup.SchrodingerGenerator
import Canon.Lemmas.Analysis.UnitaryGroup.WeylInjective
import Canon.Lemmas.QuantumTeichmuller.KashaevFlip
import Canon.Lemmas.StateIntegral.BetaIntegrand
import Canon.Lemmas.StateIntegral.Inversion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the flip operator

* the shear is the pull-back `x ↦ x + x_j e_i`; it adds `q_j` to `q_i` and is not the identity;
* the flip argument is `q_i + p_j - q_j` on Schwartz functions, and the flip group has this
  generator there, with the law of a group;
* the flip group turns `exp (i s q_j)` by the phase of `[p_j, q_j] = 1/(2πi)`;
* the shear fixes `q_j` and `p_i` and adds `p_i` to `p_j`; the flip argument obeys the relation
  of Heisenberg with `q_j` and is essentially self-adjoint;
* the flip is unitary, and the shear when followed by `Φ_b` of the argument; it satisfies the
  linear relations `T q_i = (q_i + q_j) T`, `T (p_i + p_j) = p_j T`, `T (p_i + q_j) = (p_i + q_j) T`
  and the pentagon;
* the spectrum of the flip argument is the whole line, so `Φ_b` is determined by the flip, which
  is not the shear;
* the flip argument maps its domain to itself and has commutator `-1/(2πi)` with `p_i`;
* the function of the argument in the flip extends analytically to the strip and solves Kashaev's
  functional equation, and `exp (i t p_i)` shifts its variable by `t/2π`.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Kashaev.Sanity

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem shearMap_apply (i j : I) (x : I → ℝ) :
    shearMap i j x = x + Pi.single i (x j) := by
  ext k
  rw [shearMap, Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, eq_comm,
    Finset.sum_ite_eq, ite_and]

/-- The shear takes `f` to `x ↦ f (x + x_j e_i)`. -/
theorem coeFn_shear {i j : I} (hij : i ≠ j) (f : Schrodinger.L2 I) :
    (shear hij f : (I → ℝ) → ℂ) =ᵐ[volume] fun x => f (x + Pi.single i (x j)) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_shearMap hij)] with x hx
  rw [← shearMap_apply]
  exact hx

/-- Conjugation by the shear adds `q_j` to `q_i`. -/
theorem shear_positionGroup {i j : I} (hij : i ≠ j) (t : ℝ) :
    shear hij * Schrodinger.positionGroup i t =
      Schrodinger.positionGroup i t * Schrodinger.positionGroup j t * shear hij := by
  ext f : 1
  simp only [mul_apply_eq_comp]
  refine Lp.ext ?_
  have hq := (measurePreserving_shearMap hij).quasiMeasurePreserving
  filter_upwards [coeFn_shear hij (Schrodinger.positionGroup i t f),
    hq.ae_eq_comp (Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f),
    Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩
      (Schrodinger.positionGroup j t (shear hij f)),
    Schrodinger.coeFn_phase ⟨fun x => t * x j, by fun_prop⟩ (shear hij f),
    coeFn_shear hij f] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply, shearMap_apply, ContinuousMap.coe_mk] at h2 h3 h4
  simp only [Schrodinger.positionGroup] at h1 h3 ⊢
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

/-- The shear is not the identity. -/
theorem shear_ne_one {i j : I} (hij : i ≠ j) : shear hij ≠ 1 := by
  intro h
  have hQ : Schrodinger.positionGroup j Real.pi = (1 : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) := by
    have e := shear_positionGroup hij Real.pi
    rw [h, one_mul, mul_one] at e
    have e2 := congrArg (fun T => Schrodinger.positionGroup i (-Real.pi) * T) e
    simp only [← mul_assoc, ← (Schrodinger.unitaryGroup_positionGroup i).map_add,
      neg_add_cancel, (Schrodinger.unitaryGroup_positionGroup i).map_zero, one_mul] at e2
    exact e2.symm
  set s : Set (I → ℝ) := Set.Icc (fun _ => 1 / 4) fun _ => 3 / 4 with hs
  have hms : volume s ≠ ⊤ := isCompact_Icc.measure_ne_top
  have e := Schrodinger.coeFn_phase (⟨fun x => Real.pi * x j, by fun_prop⟩ : C(I → ℝ, ℝ))
    (indicatorConstLp 2 measurableSet_Icc hms (1 : ℂ))
  have hone : Schrodinger.phase (⟨fun x => Real.pi * x j, by fun_prop⟩ : C(I → ℝ, ℝ))
      (indicatorConstLp 2 measurableSet_Icc hms (1 : ℂ)) =
      indicatorConstLp 2 measurableSet_Icc hms (1 : ℂ) :=
    congrArg (fun T : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I => T _) hQ
  rw [hone] at e
  have hne : ∀ᵐ x ∂(volume : Measure (I → ℝ)), x ∉ s := by
    filter_upwards [e, indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hms)
      (c := (1 : ℂ))] with x hx hi hmem
    rw [hi, Set.indicator_of_mem hmem, mul_one] at hx
    have him := congrArg Complex.im hx
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have h1 : (1 / 4 : ℝ) ≤ x j ∧ x j ≤ 3 / 4 := ⟨hmem.1 j, hmem.2 j⟩
    simp only [ContinuousMap.coe_mk] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne him
  rw [ae_iff] at hne
  simp only [not_not, Set.ofPred_mem_eq] at hne
  rw [hs, Real.volume_Icc_pi] at hne
  rw [Finset.prod_eq_zero_iff] at hne
  obtain ⟨k, -, hk⟩ := hne
  rw [ENNReal.ofReal_eq_zero] at hk
  norm_num at hk

/-- On a Schwartz function the flip argument is `(x_i - x_j) f + (2 π i)⁻¹ ∂f/∂x_j`. -/
theorem flipArgument_apply (i j : I) (f : 𝓢(I → ℝ, ℂ)) :
    ∃ h : f.toLp 2 volume ∈ (flipArgument i j).domain,
      flipArgument i j ⟨f.toLp 2 volume, h⟩ = (flipArgumentSchwartz i j f).toLp 2 volume ∧
        ∀ x, flipArgumentSchwartz i j f x = ((x i - x j : ℝ) : ℂ) * f x +
          (2 * Real.pi * Complex.I)⁻¹ * lineDeriv ℝ f x (Pi.single j 1) := by
  set g : Submodule ℂ (Schrodinger.L2 I × Schrodinger.L2 I) :=
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
        flipArgumentSchwartz i j)).range
  have hmem : ((f.toLp 2 volume, (flipArgumentSchwartz i j f).toLp 2 volume) :
      Schrodinger.L2 I × Schrodinger.L2 I) ∈ g := ⟨f, rfl⟩
  have hg : ∀ p ∈ g, p.1 = 0 → p.2 = 0 := by
    rintro p ⟨u, rfl⟩ hu
    have : u = 0 := SchwartzMap.injective_toLp (F := ℂ) 2 (volume : Measure (I → ℝ))
      (hu.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ)))).symm)
    subst this
    simp only [map_zero, Prod.snd_zero]
  have hgraph : ((f.toLp 2 volume, (flipArgumentSchwartz i j f).toLp 2 volume) :
      Schrodinger.L2 I × Schrodinger.L2 I) ∈ (flipArgument i j).graph := by
    rw [show flipArgument i j = g.toLinearPMap from rfl, Submodule.toLinearPMap_graph_eq g hg]
    exact hmem
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  simp only at hy1 hy2
  have hy : f.toLp 2 volume ∈ (flipArgument i j).domain := by rw [← hy1]; exact y.2
  refine ⟨hy, ?_, fun x => ?_⟩
  · rw [← hy2]
    congr 1
    exact Subtype.ext hy1.symm
  · have hg : (fun x : I → ℝ => ((x i - x j : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (f := fun x : I → ℝ => x i - x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i -
          ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).hasTemperateGrowth
    simp only [flipArgumentSchwartz, LinearMap.coe_mk, AddHom.coe_mk, SchwartzMap.add_apply,
      SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      SchwartzMap.lineDerivOp_apply, smul_eq_mul]

/-- The flip group is a unitary group whose generator on Schwartz functions is the flip
argument. -/
theorem generator_flipGroup {i j : I} (hij : i ≠ j) (f : 𝓢(I → ℝ, ℂ)) :
    UnitaryGroup (flipGroup i j) ∧
      ∃ h : f.toLp 2 volume ∈ (UnitaryGroup.generator (flipGroup i j)).domain,
        UnitaryGroup.generator (flipGroup i j) ⟨f.toLp 2 volume, h⟩ =
          (flipArgumentSchwartz i j f).toLp 2 volume := by
  refine ⟨unitaryGroup_flipGroup hij, ?_⟩
  set φ : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i - ContinuousLinearMap.proj j
  set v : I → ℝ := Pi.single j (1 / (2 * Real.pi))
  set c : ℝ := -(1 / (4 * Real.pi))
  set U : ℝ → Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
    fun t => Schrodinger.phase ⟨fun x => t * φ x, by fun_prop⟩
  set g : 𝓢(I → ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => ((x i - x j : ℝ) : ℂ)) f
  set g2 : 𝓢(I → ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => ((x i - x j : ℝ) : ℂ)) g
  have hgrow : (fun x : I → ℝ => ((x i - x j : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp φ.hasTemperateGrowth
  have hU : UnitaryGroup U := by
    have h0 := Schrodinger.unitaryGroup_phase_translation φ (0 : I → ℝ) 0 (by simp)
    refine (funext fun t => ?_ : _ = U) ▸ h0
    ext u : 1
    refine Lp.ext ?_
    simp only [mul_apply_eq_comp]
    filter_upwards [Schrodinger.coeFn_phase ⟨fun x => t * φ x + t ^ 2 * 0, by fun_prop⟩
        (Schrodinger.translation (t • (0 : I → ℝ)) u),
      Schrodinger.coeFn_translation (t • (0 : I → ℝ)) u,
      Schrodinger.coeFn_phase ⟨fun x => t * φ x, by fun_prop⟩ u] with x h1 h2 h3
    rw [h1, h2, h3]
    simp
  have ha : HasDerivAt (fun t => U t (f.toLp 2 volume)) (Complex.I • g.toLp 2 volume) 0 := by
    refine Schrodinger.hasDerivAt_phase (φ := ⟨fun x => φ x, by fun_prop⟩)
      (b := g2.toLp 2 volume) ?_ ?_
    · filter_upwards [Lp.coeFn_smul Complex.I (g.toLp 2 volume), g.coeFn_toLp 2 volume,
        f.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3]
      simp only [g, φ, SchwartzMap.smulLeftCLM_apply_apply hgrow, ContinuousMap.coe_mk, sub_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]
    · filter_upwards [g2.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h2 h3
      rw [h2, h3]
      simp only [g2, g, φ, SchwartzMap.smulLeftCLM_apply_apply hgrow, ContinuousMap.coe_mk,
        sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, sq, mul_assoc]
  have hb := Schrodinger.hasDerivAt_translation f v
  have h0 : Schrodinger.translation ((0 : ℝ) • v) (f.toLp 2 volume) = f.toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [Schrodinger.coeFn_translation ((0 : ℝ) • v) (f.toLp 2 volume)] with x hx
    rw [hx]
    simp
  have hab := hU.hasDerivAt_apply_family hb (h0.symm ▸ ha)
  have hk : HasDerivAt (fun t : ℝ => Complex.exp ((t ^ 2 * c : ℝ) * Complex.I)) 0 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c).ofReal_comp.mul_const
      Complex.I).cexp
  have hfam := hk.smul hab
  simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul] at hfam
  have hd : HasDerivAt (fun t => flipGroup i j t (f.toLp 2 volume))
      ((LineDeriv.lineDerivOp v f).toLp 2 volume + Complex.I • g.toLp 2 volume) 0 := by
    refine hfam.congr_of_eventuallyEq (.of_forall fun t => ?_)
    have hv : Pi.single j (t / (2 * Real.pi)) = t • v := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one_div]
    simp only [flipGroup, if_neg hij, mul_apply_eq_comp, hv, U, Pi.smul_apply']
    refine Lp.ext ?_
    filter_upwards [Schrodinger.coeFn_phase
        ⟨fun x => t * (x i - x j) + t ^ 2 * c, by fun_prop⟩
        (Schrodinger.translation (t • v) (f.toLp 2 volume)),
      Lp.coeFn_smul (Complex.exp ((t ^ 2 * c : ℝ) * Complex.I))
        (Schrodinger.phase ⟨fun x => t * φ x, by fun_prop⟩
          (Schrodinger.translation (t • v) (f.toLp 2 volume))),
      Schrodinger.coeFn_phase ⟨fun x => t * φ x, by fun_prop⟩
          (Schrodinger.translation (t • v) (f.toLp 2 volume))] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [ContinuousMap.coe_mk, φ, sub_apply, ContinuousLinearMap.proj_apply, c]
    push_cast
    ring
  refine ⟨hd.differentiableAt, ?_⟩
  change -Complex.I • deriv (fun t => flipGroup i j t (f.toLp 2 volume)) 0 = _
  rw [hd.deriv]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (-Complex.I)
      ((LineDeriv.lineDerivOp v f).toLp 2 volume + Complex.I • g.toLp 2 volume),
    Lp.coeFn_add ((LineDeriv.lineDerivOp v f).toLp 2 volume) (Complex.I • g.toLp 2 volume),
    Lp.coeFn_smul Complex.I (g.toLp 2 volume), g.coeFn_toLp 2 volume,
    (LineDeriv.lineDerivOp v f).coeFn_toLp 2 volume,
    (flipArgumentSchwartz i j f).coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6]
  have hv : v = (1 / (2 * Real.pi)) • (Pi.single j 1 : I → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [flipArgumentSchwartz, hv, LinearMap.coe_mk, AddHom.coe_mk, g,
    LineDeriv.lineDerivOp_left_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The flip group turns the group of `q_j` by a phase, as `[p_j, q_j] = 1/(2πi)` demands. -/
theorem flipGroup_positionGroup (i j : I) (t s : ℝ) :
    flipGroup i j t * Schrodinger.positionGroup j s =
      Complex.exp ((s * t / (2 * Real.pi) : ℝ) * Complex.I) •
        (Schrodinger.positionGroup j s * flipGroup i j t) := by
  ext f : 1
  refine Lp.ext ?_
  simp only [mul_apply_eq_comp, smul_apply, flipGroup, Schrodinger.positionGroup]
  set g : C(I → ℝ, ℝ) :=
    ⟨fun x => t * (x i - x j) + t ^ 2 * (if i = j then 0 else -(1 / (4 * Real.pi))),
      by fun_prop⟩ with hg
  set q : C(I → ℝ, ℝ) := ⟨fun x => s * x j, by fun_prop⟩ with hq
  set v : I → ℝ := Pi.single j (t / (2 * Real.pi)) with hv
  have hm := (measurePreserving_add_right (volume : Measure (I → ℝ)) v).quasiMeasurePreserving
  filter_upwards [Schrodinger.coeFn_phase g (Schrodinger.translation v (Schrodinger.phase q f)),
    Schrodinger.coeFn_translation v (Schrodinger.phase q f),
    hm.ae_eq_comp (Schrodinger.coeFn_phase q f),
    Lp.coeFn_smul (Complex.exp ((s * t / (2 * Real.pi) : ℝ) * Complex.I))
      (Schrodinger.phase q (Schrodinger.phase g (Schrodinger.translation v f))),
    Schrodinger.coeFn_phase q (Schrodinger.phase g (Schrodinger.translation v f)),
    Schrodinger.coeFn_phase g (Schrodinger.translation v f),
    Schrodinger.coeFn_translation v f] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, h4, Pi.smul_apply, h5, h6, h7, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [hg, hq, hv, ContinuousMap.coe_mk, Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

/-- The shear `exp (2πi p_i q_j)` commutes with `q_j` and with `p_i`, and adds `p_i` to `p_j`. -/
theorem shear_commutation {i j : I} (hij : i ≠ j) (t : ℝ) :
    shear hij * Schrodinger.positionGroup j t = Schrodinger.positionGroup j t * shear hij ∧
      shear hij * Schrodinger.momentumGroup i t = Schrodinger.momentumGroup i t * shear hij ∧
      Schrodinger.momentumGroup j t * shear hij =
        shear hij * (Schrodinger.momentumGroup i t * Schrodinger.momentumGroup j t) := by
  have hq := (measurePreserving_shearMap hij).quasiMeasurePreserving
  have hm := fun l : I => (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single l (t / (2 * Real.pi)))).quasiMeasurePreserving
  refine ⟨?_, ?_, ?_⟩ <;> ext f : 1 <;> refine Lp.ext ?_ <;>
    simp only [mul_apply_eq_comp, Schrodinger.momentumGroup, Schrodinger.positionGroup]
  · filter_upwards [coeFn_shear hij (Schrodinger.phase ⟨fun x => t * x j, by fun_prop⟩ f),
      hq.ae_eq_comp (Schrodinger.coeFn_phase ⟨fun x => t * x j, by fun_prop⟩ f),
      Schrodinger.coeFn_phase ⟨fun x => t * x j, by fun_prop⟩ (shear hij f),
      coeFn_shear hij f] with x h1 h2 h3 h4
    simp only [Function.comp_apply, shearMap_apply] at h2
    rw [h1, h2, h3, h4]
    simp [Pi.single_eq_of_ne hij.symm]
  · filter_upwards [coeFn_shear hij (Schrodinger.translation (Pi.single i (t / (2 * Real.pi))) f),
      hq.ae_eq_comp (Schrodinger.coeFn_translation (Pi.single i (t / (2 * Real.pi))) f),
      Schrodinger.coeFn_translation (Pi.single i (t / (2 * Real.pi))) (shear hij f),
      (hm i).ae_eq_comp (coeFn_shear hij f)] with x h1 h2 h3 h4
    simp only [Function.comp_apply, shearMap_apply] at h2 h4
    rw [h1, h2, h3, h4]
    congr 1
    simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero]
    abel
  · filter_upwards [Schrodinger.coeFn_translation (Pi.single j (t / (2 * Real.pi))) (shear hij f),
      (hm j).ae_eq_comp (coeFn_shear hij f),
      coeFn_shear hij (Schrodinger.translation (Pi.single i (t / (2 * Real.pi)))
        (Schrodinger.translation (Pi.single j (t / (2 * Real.pi))) f)),
      hq.ae_eq_comp (Schrodinger.coeFn_translation (Pi.single i (t / (2 * Real.pi)))
        (Schrodinger.translation (Pi.single j (t / (2 * Real.pi))) f)),
      ((hm i).comp hq).ae_eq_comp
        (Schrodinger.coeFn_translation (Pi.single j (t / (2 * Real.pi))) f)] with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply, shearMap_apply] at h2 h4 h5
    rw [h1, h2, h3, h4, h5]
    congr 1
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_add]
    abel

/-- The flip argument commutes with `q_i` and with `p_i + p_j`. -/
theorem flipGroup_commutation {i j : I} (hij : i ≠ j) (t s : ℝ) :
    flipGroup i j t * Schrodinger.positionGroup i s =
        Schrodinger.positionGroup i s * flipGroup i j t ∧
      flipGroup i j t * (Schrodinger.momentumGroup i s * Schrodinger.momentumGroup j s) =
        Schrodinger.momentumGroup i s * Schrodinger.momentumGroup j s * flipGroup i j t := by
  have hm := fun (l : I) (a : ℝ) => (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single l (a / (2 * Real.pi)))).quasiMeasurePreserving
  refine ⟨?_, ?_⟩ <;> ext f : 1 <;> refine Lp.ext ?_ <;>
    simp only [mul_apply_eq_comp, Schrodinger.momentumGroup, Schrodinger.positionGroup]
  · set q : C(I → ℝ, ℝ) := ⟨fun x => s * x i, by fun_prop⟩ with hq
    filter_upwards [coeFn_flipGroup i j t (Schrodinger.phase q f),
      (hm j t).ae_eq_comp (Schrodinger.coeFn_phase q f),
      Schrodinger.coeFn_phase q (flipGroup i j t f), coeFn_flipGroup i j t f] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3, h4]
    simp [hq, Pi.single_eq_of_ne hij]
    ring
  · set Ti := Schrodinger.translation (Pi.single i (s / (2 * Real.pi)) : I → ℝ)
    set Tj := Schrodinger.translation (Pi.single j (s / (2 * Real.pi)) : I → ℝ)
    filter_upwards [coeFn_flipGroup i j t (Ti (Tj f)),
      (hm j t).ae_eq_comp (Schrodinger.coeFn_translation _ (Tj f)),
      ((hm i s).comp (hm j t)).ae_eq_comp (Schrodinger.coeFn_translation _ f),
      Schrodinger.coeFn_translation _ (Tj (flipGroup i j t f)),
      (hm i s).ae_eq_comp (Schrodinger.coeFn_translation _ (flipGroup i j t f)),
      ((hm j s).comp (hm i s)).ae_eq_comp (coeFn_flipGroup i j t f)] with x h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h2 h3 h5 h6
    rw [h1, h2, h3, h4, h5, h6]
    congr 1
    · congr 2
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    · congr 1
      abel

/-- The flip satisfies `T q_i = (q_i + q_j) T` and `T (p_i + p_j) = p_j T`, as groups. -/
theorem flip_linear_relations {i j : I} (hij : i ≠ j) (b t : ℝ) :
    flip b hij * Schrodinger.positionGroup i t =
        Schrodinger.positionGroup i t * Schrodinger.positionGroup j t * flip b hij ∧
      flip b hij * (Schrodinger.momentumGroup i t * Schrodinger.momentumGroup j t) =
        Schrodinger.momentumGroup j t * flip b hij := by
  have hU := unitaryGroup_flipGroup hij
  set Φ := hU.functionalCalculus (star (Complex.faddeevPhiLine b)) with hΦ
  have key : ∀ S : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I,
      (∀ u, flipGroup i j u * S = S * flipGroup i j u) → Φ * S = S * Φ := fun S hS =>
    ContinuousLinearMap.ext fun v => by
      have hcomm : ∀ u w, S (flipGroup i j u w) = flipGroup i j u (S w) := fun u w => by
        simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun (hS u) w).symm
      simpa only [mul_apply_eq_comp, hΦ, UnitaryGroup.functionalCalculus_eq_calculus] using
        (hU.intertwine_calculus hU S hcomm (star (Complex.faddeevPhiLine b)) v).symm
  constructor
  · show shear hij * Φ * _ = _ * (shear hij * Φ)
    rw [mul_assoc, key _ fun u => (flipGroup_commutation hij u t).1, ← mul_assoc,
      shear_positionGroup hij t, mul_assoc]
  · show shear hij * Φ * _ = _ * (shear hij * Φ)
    rw [mul_assoc, key _ fun u => (flipGroup_commutation hij u t).2, ← mul_assoc,
      ← (shear_commutation hij t).2.2, mul_assoc]

/-- The relation of Heisenberg: the flip argument has commutator `1/(2πi)` with `q_j`. -/
theorem flipArgument_heisenberg {i j : I} (f : 𝓢(I → ℝ, ℂ)) :
    ∃ h h',
      flipArgument i j ⟨(SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ)) f).toLp 2 volume, h⟩ =
        (SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ))
            (flipArgumentSchwartz i j f)).toLp 2 volume +
          (2 * Real.pi * Complex.I)⁻¹ • f.toLp 2 volume ∧
      flipArgument i j ⟨f.toLp 2 volume, h'⟩ = (flipArgumentSchwartz i j f).toLp 2 volume := by
  set g := SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ)) f with hg
  obtain ⟨h, hA, hx⟩ := flipArgument_apply i j g
  obtain ⟨h', hA', hx'⟩ := flipArgument_apply i j f
  refine ⟨h, h', ?_, hA'⟩
  set L : (I → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j) with hL
  have hgrow : (fun x : I → ℝ => (x j : ℂ)).HasTemperateGrowth := L.hasTemperateGrowth
  have hd : ∀ x, lineDeriv ℝ g x (Pi.single j 1) =
      f x + (x j : ℂ) * lineDeriv ℝ f x (Pi.single j 1) := fun x => by
    have hgx : ⇑g = fun y => L y * f y := funext fun y => by
      rw [hg, SchwartzMap.smulLeftCLM_apply_apply hgrow]
      rfl
    have h1 := (L.hasFDerivAt (x := x)).mul (f.differentiableAt (x := x)).hasFDerivAt
    rw [hgx, show (fun y => L y * f y) = ⇑L * ⇑f from rfl, (h1.differentiableAt).lineDeriv_eq_fderiv,
      (f.differentiableAt (x := x)).lineDeriv_eq_fderiv, h1.fderiv]
    simp [hL]
    ring
  rw [hA]
  refine Lp.ext ?_
  filter_upwards [(flipArgumentSchwartz i j g).coeFn_toLp 2 volume,
    Lp.coeFn_add ((SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ))
      (flipArgumentSchwartz i j f)).toLp 2 volume)
      ((2 * Real.pi * Complex.I)⁻¹ • f.toLp 2 volume),
    (SchwartzMap.smulLeftCLM ℂ (fun x : I → ℝ => (x j : ℂ))
      (flipArgumentSchwartz i j f)).coeFn_toLp 2 volume,
    Lp.coeFn_smul (2 * Real.pi * Complex.I)⁻¹ (f.toLp 2 volume),
    f.coeFn_toLp 2 volume] with x e1 e2 e3 e4 e5
  rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, e5, hx, hd,
    SchwartzMap.smulLeftCLM_apply_apply hgrow, SchwartzMap.smulLeftCLM_apply_apply hgrow, hx']
  simp only [smul_eq_mul]
  ring

/-- The flip argument is essentially self-adjoint on the Schwartz functions, its closure being
the generator of the flip group. -/
theorem isEssentiallySelfAdjoint_flipArgument {i j : I} (hij : i ≠ j) :
    (flipArgument i j).IsEssentiallySelfAdjoint ∧
      (flipArgument i j).closure = UnitaryGroup.generator (flipGroup i j) :=
  ⟨⟨(closure_flipArgument hij).1,
    (closure_flipArgument hij).2 ▸ (unitaryGroup_flipGroup hij).isSelfAdjoint_generator'⟩,
    (closure_flipArgument hij).2⟩

/-- The pentagon relation of three flips. -/
theorem flip_pentagon_relation {b : ℝ} (hb : 0 < b) :
    flip b (show (0 : Fin 3) ≠ 1 by decide) * flip b (show (0 : Fin 3) ≠ 2 by decide) *
        flip b (show (1 : Fin 3) ≠ 2 by decide) =
      flip b (show (1 : Fin 3) ≠ 2 by decide) * flip b (show (0 : Fin 3) ≠ 1 by decide) :=
  flip_pentagon hb _ _ _

/-- The flip is unitary, and times `Φ_b` of the argument it is the shear; so it is the shear when
`Φ_b` is `1`. -/
theorem flip_spec {i j : I} (hij : i ≠ j) (b : ℝ) :
    flip b hij ∈ unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) ∧
      flip b hij * (unitaryGroup_flipGroup hij).functionalCalculus (Complex.faddeevPhiLine b) =
        shear hij ∧
      (b = 0 → flip b hij = shear hij) := by
  have h1 : ∀ x, ‖Complex.faddeevPhiLine b x‖ = 1 := fun x => by
    rcases eq_or_ne b 0 with rfl | hb
    · simp [Complex.faddeevPhiLine]
    · rw [Complex.faddeevPhiLine, dif_pos hb]
      change ‖Complex.faddeevPhi b x‖ = 1
      simpa only [Complex.faddeevPhi, abs_abs] using
        StateIntegral.norm_faddeevPhi_real (abs_pos.2 hb) x
  have hu : Complex.faddeevPhiLine b ∈ unitary (BoundedContinuousFunction ℝ ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;> ext x <;> simp [← Complex.normSq_eq_conj_mul_self, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h1 x]
  have hc := Unitary.map_mem ((unitaryGroup_flipGroup hij).functionalCalculus)
    (Unitary.star_mem hu)
  have hs : shear hij ∈ unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) := by
    let e : (I → ℝ) ≃ᵐ (I → ℝ) :=
      { toFun := shearMap i j
        invFun := fun x : I → ℝ => x - Pi.single i (x j)
        left_inv := fun x => by
          simp [shearMap_apply, Pi.single_eq_of_ne (Ne.symm hij)]
        right_inv := fun x => by
          simp [shearMap_apply, Pi.single_eq_of_ne (Ne.symm hij)]
        measurable_toFun := (measurePreserving_shearMap hij).measurable
        measurable_invFun := by
          exact (continuous_id.sub ((continuous_single (A := fun _ : I => ℝ) i).comp
            (continuous_apply j))).measurable }
    have he : shear hij =
        (Lp.compMeasurableEquiv e (measurePreserving_shearMap hij)).toLinearIsometry.toContinuousLinearMap :=
      rfl
    rw [he]
    exact (Unitary.linearIsometryEquiv.symm
      (Lp.compMeasurableEquiv e (measurePreserving_shearMap hij))).2
  refine ⟨mul_mem hs hc, ?_, fun hb => ?_⟩
  · rw [flip, mul_assoc, ← map_mul, (Unitary.mem_iff.1 hu).1, map_one, mul_one]
  · rw [flip, Complex.faddeevPhiLine, dif_neg (not_not.2 hb), star_one, map_one, mul_one]

/-- The flip argument and the shear commute with `p_i + q_j`, so the flip satisfies
`T (p_i + q_j) = (p_i + q_j) T`, as groups. -/
theorem flip_momentum_position_relation {i j : I} (hij : i ≠ j) (b t : ℝ) :
    flip b hij * (Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t) =
      Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t * flip b hij := by
  have hU := unitaryGroup_flipGroup hij
  have hA : ∀ u, flipGroup i j u * (Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t) =
      Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t * flipGroup i j u := fun u => by
    simp only [flipGroup, if_neg hij, Schrodinger.momentumGroup, Schrodinger.positionGroup]
    rw [← Schrodinger.phase_mul_translation_zero ⟨fun x : I → ℝ => t * x j, by fun_prop⟩,
      show Schrodinger.translation (Pi.single i (t / (2 * Real.pi)) : I → ℝ) =
        Schrodinger.phase 0 * Schrodinger.translation (Pi.single i (t / (2 * Real.pi))) by
        rw [show Schrodinger.phase (0 : C(I → ℝ, ℝ)) = 1 by
          ext f : 1
          refine Lp.ext ?_
          filter_upwards [Schrodinger.coeFn_phase (0 : C(I → ℝ, ℝ)) f] with x hx
          simp [hx], one_mul],
      Schrodinger.phase_translation_mul_phase_translation,
      Schrodinger.phase_translation_mul_phase_translation,
      Schrodinger.phase_translation_mul_phase_translation]
    congr 1
    · congr 1
      ext x
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
      ring
    · congr 1
      abel
  have hΦ : Commute (hU.functionalCalculus (star (Complex.faddeevPhiLine b)))
      (Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hcomm : ∀ u w, (Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t)
        (flipGroup i j u w) =
          flipGroup i j u ((Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t) w) :=
      fun u w => (DFunLike.congr_fun (hA u) w).symm
    simpa only [mul_apply_eq_comp, UnitaryGroup.functionalCalculus_eq_calculus] using
      (hU.intertwine_calculus hU _ hcomm (star (Complex.faddeevPhiLine b)) v).symm
  have hS : Commute (shear hij)
      (Schrodinger.momentumGroup i t * Schrodinger.positionGroup j t) :=
    Commute.mul_right (shear_commutation hij t).2.1 (shear_commutation hij t).1
  exact hS.mul_left hΦ

/-- The spectrum of the flip argument is the whole line: the group of `q_j` translates the
argument through every real number, so distinct functions of it are distinct operators. -/
theorem flipGroup_calculus_injective {i j : I} (hij : i ≠ j) :
    Function.Injective (unitaryGroup_flipGroup hij).functionalCalculus := by
  rw [UnitaryGroup.functionalCalculus_eq_calculus]
  have : Nontrivial (Schrodinger.L2 I) := Schrodinger.nontrivial_L2_pi I
  refine UnitaryGroup.calculus_injective_of_weyl _
    (V := fun s => Schrodinger.positionGroup j (s * (2 * Real.pi)))
    (fun s v => Schrodinger.norm_phase_apply _ v) fun s t => ?_
  rw [flipGroup_positionGroup]
  congr 4
  field_simp

/-- The flip is not the shear: `Φ_1 0 = exp (π i / 12)` is not `1`. -/
theorem flip_one_ne_shear {i j : I} (hij : i ≠ j) : flip 1 hij ≠ shear hij := by
  intro h
  have e := (flip_spec hij 1).2.1
  rw [h] at e
  have h1 : Complex.faddeevPhiLine 1 = 1 := flipGroup_calculus_injective hij (by
    rw [map_one]
    calc _ = (star (shear hij) * shear hij) *
          (unitaryGroup_flipGroup hij).functionalCalculus (Complex.faddeevPhiLine 1) := by
            rw [(Unitary.mem_iff.1 (shear_mem_unitary hij)).1, one_mul]
      _ = _ := by rw [mul_assoc, e, (Unitary.mem_iff.1 (shear_mem_unitary hij)).1])
  have h0 := DFunLike.congr_fun h1 0
  rw [Complex.faddeevPhiLine, dif_pos one_ne_zero] at h0
  change Complex.faddeevPhi 1 ((0 : ℝ) : ℂ) = 1 at h0
  rw [Complex.ofReal_zero, StateIntegral.faddeevPhi_zero one_pos, Complex.exp_eq_one_iff] at h0
  obtain ⟨n, hn⟩ := h0
  have him := congrArg Complex.im hn
  simp at him
  have h12 : ((1 : ℝ) - 24 * n) * Real.pi = 0 := by linarith
  have : ((1 : ℤ) : ℝ) = ((24 * n : ℤ) : ℝ) := by
    push_cast
    exact sub_eq_zero.1 ((mul_eq_zero.1 h12).resolve_right Real.pi_ne_zero)
  have := Int.cast_injective this
  omega

/-- Directional derivatives of a Schwartz function commute. -/
theorem lineDerivOp_lineDerivOp_comm (v w : I → ℝ) (f : 𝓢(I → ℝ, ℂ)) (x : I → ℝ) :
    lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x w = lineDeriv ℝ (fun y => lineDeriv ℝ f y w) x v := by
  have hd : ∀ u : I → ℝ, (fun y => lineDeriv ℝ f y u) = fun y => fderiv ℝ f y u := fun u =>
    funext fun y => (f.differentiableAt (x := y)).lineDeriv_eq_fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((f.smooth 2).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hu : ∀ u : I → ℝ, HasFDerivAt (fun y => fderiv ℝ f y u)
      ((fderiv ℝ (fderiv ℝ f) x).flip u) x := fun u => by
    simpa using h2.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  rw [hd, hd, (hu v).differentiableAt.lineDeriv_eq_fderiv, (hu v).fderiv,
    (hu w).differentiableAt.lineDeriv_eq_fderiv, (hu w).fderiv]
  exact ContDiffAt.isSymmSndFDerivAt (f.smooth 2).contDiffAt (by simp) w v

/-- The relation of Heisenberg with `p_i`: the flip argument has commutator `-1/(2πi)` with it,
so `∂/∂x_i` of its value exceeds its value at `∂f/∂x_i` by `f`. -/
theorem flipArgument_heisenberg_momentum {i j : I} (hij : i ≠ j) (f : 𝓢(I → ℝ, ℂ)) :
    ∃ h h',
      flipArgument i j ⟨(LineDeriv.lineDerivOp (Pi.single i 1 : I → ℝ) f).toLp 2 volume, h⟩ +
          f.toLp 2 volume =
        (LineDeriv.lineDerivOp (Pi.single i 1 : I → ℝ)
          (flipArgumentSchwartz i j f)).toLp 2 volume ∧
      flipArgument i j ⟨f.toLp 2 volume, h'⟩ = (flipArgumentSchwartz i j f).toLp 2 volume := by
  set e : I → ℝ := Pi.single i 1 with he
  set v : I → ℝ := Pi.single j 1 with hv
  obtain ⟨h, hA, hx⟩ := flipArgument_apply i j (LineDeriv.lineDerivOp e f)
  obtain ⟨h', hA', hx'⟩ := flipArgument_apply i j f
  refine ⟨h, h', ?_, hA'⟩
  set L : (I → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i - ContinuousLinearMap.proj j)
    with hL
  rw [hA]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add ((flipArgumentSchwartz i j (LineDeriv.lineDerivOp e f)).toLp 2 volume)
      (f.toLp 2 volume),
    (flipArgumentSchwartz i j (LineDeriv.lineDerivOp e f)).coeFn_toLp 2 volume,
    f.coeFn_toLp 2 volume,
    (LineDeriv.lineDerivOp e (flipArgumentSchwartz i j f)).coeFn_toLp 2 volume] with x e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, e3, e4, hx,
    SchwartzMap.lineDerivOp_apply _ (flipArgumentSchwartz i j f)]
  have hd : ∀ (u : I → ℝ) (g : 𝓢(I → ℝ, ℂ)) y,
      LineDeriv.lineDerivOp u g y = lineDeriv ℝ g y u := fun u g y =>
    SchwartzMap.lineDerivOp_apply u g y
  have hg : ⇑(flipArgumentSchwartz i j f) =
      (⇑L * ⇑f) + fun y => (2 * Real.pi * Complex.I)⁻¹ * LineDeriv.lineDerivOp v f y :=
    funext fun y => by
      rw [hx' y, Pi.add_apply, Pi.mul_apply, hd]
      rfl
  have h1 := (L.hasFDerivAt (x := x)).mul (f.differentiableAt (x := x)).hasFDerivAt
  have h2 := ((LineDeriv.lineDerivOp v f).differentiableAt (x := x)).hasFDerivAt.const_mul
    (2 * Real.pi * Complex.I)⁻¹
  have hc : lineDeriv ℝ (LineDeriv.lineDerivOp e f : 𝓢(I → ℝ, ℂ)) x v =
      lineDeriv ℝ (LineDeriv.lineDerivOp v f : 𝓢(I → ℝ, ℂ)) x e := by
    rw [show ⇑(LineDeriv.lineDerivOp e f : 𝓢(I → ℝ, ℂ)) = fun y => lineDeriv ℝ f y e from
        funext (hd e f),
      show ⇑(LineDeriv.lineDerivOp v f : 𝓢(I → ℝ, ℂ)) = fun y => lineDeriv ℝ f y v from
        funext (hd v f), lineDerivOp_lineDerivOp_comm]
  rw [hg, (h1.add h2).differentiableAt.lineDeriv_eq_fderiv, (h1.add h2).fderiv, hc,
    ((LineDeriv.lineDerivOp v f).differentiableAt (x := x)).lineDeriv_eq_fderiv]
  simp only [hd, (f.differentiableAt (x := x)).lineDeriv_eq_fderiv]
  simp [hL, he, Pi.single_eq_of_ne hij.symm]
  ring

/-- The flip argument maps its domain into itself. -/
theorem flipArgument_mapsTo_domain (i j : I) (v : (flipArgument i j).domain) :
    flipArgument i j v ∈ (flipArgument i j).domain := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨p, ⟨f, rfl⟩, rfl⟩ := Submodule.mem_map.1 hv
  obtain ⟨h, hA, -⟩ := flipArgument_apply i j f
  have := (flipArgument_apply i j (flipArgumentSchwartz i j f)).1
  rw [← hA] at this
  exact this

/-- The flip is the shear times a function `ψ` of the argument which is analytic on the strip
`|Im z| < (b + b⁻¹)/2` and solves the functional equation
`ψ (z + i b/2) = ψ (z - i b/2) (1 + exp (2π b z))`, to which the relation of the flip with
`exp (2π b p_i)` reduces. -/
theorem flip_functional_equation {i j : I} (hij : i ≠ j) {b : ℝ} (hb : 0 < b) :
    ∃ (ψ : ℂ → ℂ) (g : BoundedContinuousFunction ℝ ℂ),
      DifferentiableOn ℂ ψ {z | |z.im| < (b + b⁻¹) / 2} ∧
      (∀ x : ℝ, ψ (x + b / 2 * Complex.I) =
        ψ (x - b / 2 * Complex.I) * (1 + Complex.exp (2 * Real.pi * b * x))) ∧
      (∀ x : ℝ, g x = ψ x) ∧
      flip b hij = shear hij * (unitaryGroup_flipGroup hij).functionalCalculus g := by
  have hp : ∀ y : ℝ, |y| ≤ b / 2 → |y| < (b + b⁻¹) / 2 := fun y hy => by
    have := inv_pos.2 hb
    linarith
  refine ⟨fun z => (Complex.faddeevPhi b z)⁻¹, star (Complex.faddeevPhiLine b),
    fun z hz => ((StateIntegral.differentiableAt_faddeevPhi hb hz).inv
      (StateIntegral.faddeevPhi_ne_zero hb hz)).differentiableWithinAt, fun x => ?_, fun x => ?_,
    rfl⟩
  · have hn := StateIntegral.faddeevPhi_ne_zero hb (z := x - b / 2 * Complex.I)
      (hp _ (by simp [abs_div, abs_of_pos hb]))
    have e := StateIntegral.faddeevPhi_sub_half_mul hb (z := (x : ℂ))
      (by simp only [Complex.ofReal_im, abs_zero]; positivity)
    dsimp only
    rw [e] at hn ⊢
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul hn), one_mul]
  · rw [BoundedContinuousFunction.star_apply, Complex.faddeevPhiLine, dif_pos hb.ne']
    exact (Complex.inv_eq_conj (StateIntegral.norm_faddeevPhi_real hb x)).symm

/-- `exp (i t p_i)` carries the function `g` of the argument to `x ↦ g (x + t/2π)`. With
`flip_functional_equation`, and continued to `t = -2π b i`, this is the fourth relation of the
flip, `T exp (2π b p_i) = (exp (2π b (q_i + p_j)) + exp (2π b p_i)) T`. -/
theorem flip_momentum_conjugation {i j : I} (hij : i ≠ j) (b t : ℝ) :
    Schrodinger.momentumGroup i t * flip b hij =
      shear hij * ((unitaryGroup_flipGroup hij).functionalCalculus
        ((star (Complex.faddeevPhiLine b)).compContinuous
          ⟨fun x => x + t / (2 * Real.pi), by fun_prop⟩) * Schrodinger.momentumGroup i t) := by
  have hU := unitaryGroup_flipGroup hij
  have hW : ∀ u, Schrodinger.momentumGroup i t * flipGroup i j u =
      Complex.exp ((t / (2 * Real.pi) * u : ℝ) * Complex.I) •
        (flipGroup i j u * Schrodinger.momentumGroup i t) := fun u => by
    ext f : 1
    refine Lp.ext ?_
    simp only [mul_apply_eq_comp, smul_apply, Schrodinger.momentumGroup]
    have hm := fun (l : I) (a : ℝ) => (measurePreserving_add_right (volume : Measure (I → ℝ))
      (Pi.single l (a / (2 * Real.pi)))).quasiMeasurePreserving
    filter_upwards [Schrodinger.coeFn_translation (Pi.single i (t / (2 * Real.pi))) (flipGroup i j u f),
      (hm i t).ae_eq_comp (coeFn_flipGroup i j u f),
      Lp.coeFn_smul (Complex.exp ((t / (2 * Real.pi) * u : ℝ) * Complex.I))
        (flipGroup i j u (Schrodinger.translation (Pi.single i (t / (2 * Real.pi))) f)),
      coeFn_flipGroup i j u (Schrodinger.translation (Pi.single i (t / (2 * Real.pi))) f),
      (hm j u).ae_eq_comp (Schrodinger.coeFn_translation (Pi.single i (t / (2 * Real.pi))) f)]
      with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h2 h5
    rw [h1, h2, h3, Pi.smul_apply, h4, h5, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
      add_right_comm x]
    congr 2
    simp [Pi.single_eq_of_ne hij.symm, if_neg hij]
    ring
  have key : ∀ g : BoundedContinuousFunction ℝ ℂ,
      Schrodinger.momentumGroup i t * hU.calculus g =
        hU.calculus (g.compContinuous ⟨fun x => 1 * x + t / (2 * Real.pi), by fun_prop⟩) *
          Schrodinger.momentumGroup i t := fun g => by
    ext v : 1
    rw [← hU.calculus_affine 1 (t / (2 * Real.pi)), mul_apply_eq_comp, mul_apply_eq_comp]
    refine hU.intertwine_calculus (hU.affine 1 _) _ (fun u w => ?_) g v
    have h := DFunLike.congr_fun (hW u) w
    simp only [mul_apply_eq_comp, smul_apply] at h
    rw [smul_apply, one_mul, h]
  rw [flip, ← mul_assoc, ← (shear_commutation hij t).2.1, mul_assoc,
    UnitaryGroup.functionalCalculus_eq_calculus, key]
  simp only [one_mul]

end Kashaev.Sanity

end
