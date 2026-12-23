/-
The orientation of the periods of the lifted end of the complement.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.CuspShape
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.ComplementEnd

/-!
# The orientation of the periods of the end

In the coordinates (turns of the parallel, turns of the meridian, depth) the lifted end of a
positive structure has positive Jacobian and climbs, so its two periods are positively oriented
at infinity.

## Main results

* `WRT.FigureEightAsymptotics.det_endPeriods_pos`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.CoordinateModels
open VolumeConjecture.Expansion

/-- The coordinates (turns of the parallel, turns of the meridian, depth). -/
def turnCoords (z : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (z 0, (z 1 : ℂ) + (z 2 : ℂ) * Complex.I)

/-- The coordinates of a tube. -/
def turnTubeCoords (z : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (2 * Real.pi * z 0, Complex.exp (2 * Real.pi * Complex.I * (turnCoords z).2))

/-- The coordinates of a tube are smooth. -/
theorem contDiff_turnTubeCoords : ContDiff ℝ ∞ turnTubeCoords := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul (hp 0)).prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (hp 1)).add
      ((Complex.ofRealCLM.contDiff.comp (hp 2)).mul contDiff_const))).cexp

/-- The coordinates of a tube preserve the orientation. -/
theorem preservesAt_turnTubeCoords (z : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      turnTubeCoords z := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
    Manifold3.finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    Manifold3.realComplexBasis (Module.Basis.orientation_reindex _ _).symm
    Manifold3.stdOrientationRealComplex_eq ?_
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  set c : ℂ := 2 * Real.pi * Complex.I
  set w := Complex.exp (c * (turnCoords z).2) with hw
  have h : HasFDerivAt turnTubeCoords
      (((2 * Real.pi) • p 0).prod (w • c • (Complex.ofRealCLM.comp (p 1) +
        Complex.I • Complex.ofRealCLM.comp (p 2)))) z := by
    refine ((p 0).hasFDerivAt.const_mul (2 * Real.pi)).prodMk (HasFDerivAt.cexp ?_)
    exact ((Complex.ofRealCLM.hasFDerivAt.comp z (p 1).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z (p 2).hasFDerivAt).mul_const Complex.I)).const_mul c
  set A := (((2 * Real.pi) • p 0).prod (w • c • (Complex.ofRealCLM.comp (p 1) +
    Complex.I • Complex.ofRealCLM.comp (p 2))))
  have key : 0 < Manifold3.realComplexBasis.det
      fun i => A ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    simp [A, p, c]
    have hn : 0 < w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_apply]
      exact Complex.normSq_pos.2 (Complex.exp_ne_zero _)
    nlinarith [mul_pos (mul_pos (mul_pos Real.pi_pos Real.pi_pos) Real.pi_pos) hn]
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact key

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The polar coordinates of a tube that preserves orientation are smooth and preserve it. -/
theorem contMDiff_preserves_polarTube (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun z => polarTube T (turnCoords z)) ∧
      (Manifold.Orientation.euclidean 3).Preserves
        ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        fun z => polarTube T (turnCoords z) := by
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z => T 0 (turnTubeCoords z) :=
    (T.contMDiff_self 0).comp contDiff_turnTubeCoords.contMDiff
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun z => polarTube T (turnCoords z) := fun z => by
    have h := hv z
    rw [contMDiffAt_iff_target] at h ⊢
    exact ⟨IsInducing.subtypeVal.continuousAt_iff.2 h.1, h.2⟩
  refine ⟨hs, Manifold.Orientation.Preserves.of_subtype_val_comp
    (hs.mdifferentiable (by simp)) fun z => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := T 0) (f := turnTubeCoords)
    (hT 0 _) (preservesAt_turnTubeCoords z) ((T.contMDiff_self 0).mdifferentiableAt (by simp))
    ((contDiff_turnTubeCoords.contMDiff).mdifferentiableAt (by simp))

variable {S₀ : CompleteStructure ↥K.complement}

/-- **The periods are positively oriented.** -/
theorem det_endPeriods_pos (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hpos : S₀.IsPositive ((Manifold.sphereOrientation 3).restrictOpens K.complement))
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S₀.proj (logChart x))
    {Q : C(ℝ × ℂ, UpperHalfSpace)}
    {δ : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ)}
    (hQ : ∀ y, S₀.proj (Q y) = polarTube T y)
    (hclimb : ∀ H, ∃ R, ∀ y : ℝ × ℂ, R < y.2.im → H < (Q y).t)
    (hper : ∀ (n k : ℤ) y, Q (y + ((n : ℝ), (k : ℂ))) =
      latticeShift (δ (Multiplicative.ofAdd (n, k))) • Q y) :
    (δ (Multiplicative.ofAdd (1, 0))).toAdd.2 * (δ (Multiplicative.ofAdd (0, 1))).toAdd.1 <
      (δ (Multiplicative.ofAdd (1, 0))).toAdd.1 * (δ (Multiplicative.ofAdd (0, 1))).toAdd.2 := by
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    logChartHomeomorph.symm (Q (turnCoords z))
  have hsmooth : ∀ z, ContDiffAt ℝ ∞ G z ∧ 0 < (fderiv ℝ G z).det := fun z => by
    obtain ⟨hs, ho⟩ := contMDiff_preserves_polarTube T hT
    have key : ∀ x, logChartHomeomorph.symm (logChart x) = x :=
      logChartHomeomorph.symm_apply_apply
    have h := contDiffAt_det_pos_logChart
      (F := fun q => polarTube T (turnCoords (logChartHomeomorph.symm q)))
      (D := fun q => Q (turnCoords (logChartHomeomorph.symm q))) hpos hsm
      (by simpa only [key] using hs) (by simpa only [key] using ho)
      (Q.continuous.comp (by
        have : Continuous turnCoords := by unfold turnCoords; fun_prop
        exact this.comp logChartHomeomorph.symm.continuous))
      (fun q => hQ _) z
    simpa only [key] using h
  -- the periods in these coordinates
  set v₁ := (δ (Multiplicative.ofAdd (1, 0))).toAdd
  set v₂ := (δ (Multiplicative.ofAdd (0, 1))).toAdd
  have hshift : ∀ (n k : ℤ) (u : EuclideanSpace ℝ (Fin 3)),
      turnCoords u = ((n : ℝ), (k : ℂ)) → ∀ z, G (z + u) =
        G z + WithLp.toLp 2 ![((δ (Multiplicative.ofAdd (n, k))).toAdd.1 : ℝ),
          (δ (Multiplicative.ofAdd (n, k))).toAdd.2 * (2 * √3), 0] := fun n k u hu z => by
    have hadd : turnCoords (z + u) = turnCoords z + turnCoords u := by
      ext <;> simp [turnCoords]
      ring
    show logChartHomeomorph.symm _ = logChartHomeomorph.symm _ + _
    rw [hadd, hu, hper]
    set v := δ (Multiplicative.ofAdd (n, k))
    show logChartHomeomorph.symm
      ((latticeShift (Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2))).1 _) = _
    rw [coe_latticeShift]
    ext i
    show (![_, _, _] : Fin 3 → ℝ) i = (![_, _, _] : Fin 3 → ℝ) i + (![_, _, _] : Fin 3 → ℝ) i
    fin_cases i <;> simp [translation_apply_z, translation_apply_t]
  have hc : Continuous fun z => G z 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      (continuous_iff_continuousAt.2 fun z => (hsmooth z).1.continuousAt)
  have h10 : turnCoords (EuclideanSpace.single 0 1) = (((1 : ℤ) : ℝ), ((0 : ℤ) : ℂ)) := by
    simp [turnCoords]
  have h01 : turnCoords (EuclideanSpace.single 1 1) = (((0 : ℤ) : ℝ), ((1 : ℤ) : ℂ)) := by
    simp [turnCoords]
  obtain ⟨h₀, hlow⟩ := Orientation.exists_forall_le_of_periodic (f := fun z => G z 2) hc
    (fun z => by simp [hshift 1 0 _ h10 z]) (fun z => by simp [hshift 0 1 _ h01 z]) 1
  obtain ⟨R, hR⟩ := hclimb (Real.exp (h₀ + 1))
  set c₁ := max 1 (R + 1)
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  have hsingle : ∀ i : Fin 3, E.symm (Pi.single i 1) = EuclideanSpace.single i 1 := fun i => by
    ext k
    simp [E, EuclideanSpace.equiv]
  have hsign := Orientation.det_periods_pos (F := E ∘ G ∘ E.symm) (α := 0) (β := c₁ + 1)
    (fun x _ => ((E.contDiff.contDiffAt.comp x ((hsmooth (E.symm x)).1.comp x
      E.symm.contDiff.contDiffAt)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt)
    (fun x _ => by
      obtain ⟨hd1, hd2⟩ := hsmooth (E.symm x)
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hd2
      refine lt_of_lt_of_eq hd2 (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      have hd : HasFDerivAt (E ∘ G ∘ E.symm)
          ((E : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).comp
            ((fderiv ℝ G (E.symm x)).comp (E.symm : (Fin 3 → ℝ) →L[ℝ] _))) x :=
        E.hasFDerivAt.comp x
          ((hd1.differentiableAt (by simp)).hasFDerivAt.comp x E.symm.hasFDerivAt)
      simp [LinearMap.toMatrix_apply, Orientation.partialDeriv, hd.fderiv, hsingle]
      rfl)
    (v := ![(v₁.1 : ℝ), v₁.2 * (2 * √3), 0]) (w := ![(v₂.1 : ℝ), v₂.2 * (2 * √3), 0]) rfl rfl
    (fun x _ => by
      simp only [Function.comp_apply, map_add, hsingle, hshift 1 0 _ h10]
      rfl)
    (fun x _ => by
      simp only [Function.comp_apply, map_add, hsingle, hshift 0 1 _ h01]
      rfl)
    (c₀ := 1) (c₁ := c₁) (h := h₀) ⟨one_pos, by linarith [le_max_left 1 (R + 1)]⟩
    ⟨zero_lt_one.trans_le (le_max_left _ _), by linarith⟩ (le_max_left _ _)
    (fun x hx => hlow _ hx) (fun x hx => by
      have h1 := hR (turnCoords (E.symm x)) (by
        simp [turnCoords, E]
        rw [hx]
        linarith [le_max_right 1 (R + 1)])
      exact ((Real.lt_log_iff_exp_lt (UpperHalfSpace.t_pos _)).2 h1).le)
  simp at hsign
  have h3 : (0 : ℝ) < 2 * √3 := by positivity
  exact_mod_cast sub_pos.1 (pos_of_mul_pos_left
    (show 0 < ((v₁.1 : ℝ) * v₂.2 - v₁.2 * v₂.1) * (2 * √3) by linarith) h3.le)

end WRT.FigureEightAsymptotics

end
