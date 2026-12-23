import Canon.Skein.Cluster.Double.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

noncomputable section

open Set
open scoped Manifold ContDiff ComplexConjugate

namespace QT.Witnesses.Skein.Cluster.Double.Basic

/-- The 2-form `dq ∧ dp` on `T*ℝ ≅ ℂ`. -/
def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (Complex.reCLM.smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM))

/-- `(dq ∧ dp)(v, w) = v_q w_p - w_q v_p`. -/
theorem areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - w.re * v.im := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- On `ℂ` with its identity chart, the chart expression of the constant field `dq ∧ dp` is
itself. -/
theorem localTwoForm_areaForm (x : ℂ) :
    Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => areaForm) x = fun _ => areaForm := by
  funext y
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

/-- A constant 2-form has exterior derivative `0`. -/
theorem extDerivWithin_const_eq_zero (c : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (s : Set ℂ) (y : ℂ) :
    extDerivWithin (fun _ : ℂ => c) s y = 0 := by
  simp only [extDerivWithin, fderivWithin_const_apply]
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- `dq ∧ dp` is nondegenerate. -/
theorem areaForm_nondegenerate (v : ℂ) (hv : ∀ w : ℂ, areaForm ![v, w] = 0) : v = 0 := by
  have h1 := hv 1
  have hI := hv Complex.I
  rw [areaForm_apply] at h1 hI
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at h1 hI
  exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- The canonical symplectic form `dq ∧ dp` on `T*ℝ ≅ ℂ`. -/
def cotangentForm : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := areaForm
  contDiffWithinAt x := (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range 𝓘(ℝ, ℂ))
    (extChartAt 𝓘(ℝ, ℂ) x x)) (localTwoForm_areaForm x)).mpr contDiffWithinAt_const
  closed x := (congrArg (fun f => extDerivWithin f (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) x x) = 0)
    (localTwoForm_areaForm x)).mpr (extDerivWithin_const_eq_zero _ _ _)
  nondegenerate _ v hv := areaForm_nondegenerate v hv

/-- Composition `(q, p) ∘ (q', p') = (q, p + p')`, extended linearly off `q = q'`. -/
def cotangentComp (z w : ℂ) : ℂ := z + w - (w.re : ℂ)

/-- The composition as a continuous linear map `ℂ × ℂ → ℂ`. -/
def compCLM : ℂ × ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ -
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem compCLM_apply (p : ℂ × ℂ) : compCLM p = Function.uncurry cotangentComp p := by
  simp [compCLM]
  rfl

theorem uncurry_cotangentComp : Function.uncurry cotangentComp = ⇑compCLM :=
  funext fun p => (compCLM_apply p).symm

/-- The composable locus `{(g, h) | target g = source h}`. -/
def composable : Set (ℂ × ℂ) := {p | p.1.re = p.2.re}

theorem mfderiv_re (g : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.re g = Complex.reCLM := by
  rw [mfderiv_eq_fderiv]
  exact Complex.reCLM.fderiv

theorem mfderiv_conj (g : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conj : ℂ → ℂ) g = Complex.conjCLE.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact Complex.conjCLE.toContinuousLinearMap.fderiv

/-- On the tangent cone of the composable locus, `mfderivWithin` of the composition is the linear
map `(v, w) ↦ v + w - re w`. -/
theorem mfderivWithin_comp_apply (g h v w : ℂ) (hgh : g.re = h.re) (hvw : v.re = w.re) :
    mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Function.uncurry cotangentComp)
      {p : ℂ × ℂ | p.1.re = p.2.re} (g, h) (v, w) = compCLM (v, w) := by
  have e : mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Function.uncurry cotangentComp)
      {p : ℂ × ℂ | p.1.re = p.2.re} (g, h) =
      fderivWithin ℝ (Function.uncurry cotangentComp) {p : ℂ × ℂ | p.1.re = p.2.re} (g, h) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderivWithin_eq_fderivWithin]
  rw [e]
  have hL : HasFDerivWithinAt (Function.uncurry cotangentComp) compCLM
      {p : ℂ × ℂ | p.1.re = p.2.re} (g, h) := by
    rw [uncurry_cotangentComp]
    exact compCLM.hasFDerivAt.hasFDerivWithinAt
  have hD := hL.differentiableWithinAt.hasFDerivWithinAt
  refine hD.unique_on hL ?_
  have hseg : segment ℝ (g, h) ((g, h) + (v, w)) ⊆ {p : ℂ × ℂ | p.1.re = p.2.re} := by
    rintro _ ⟨a, b, -, -, hab, rfl⟩
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    rw [hgh, hvw]
  simpa using mem_tangentConeAt_of_segment_subset hseg

/-- The base-point map `re : T*ℝ ≅ ℂ → ℝ` is a submersion: it is the first projection of
`ℂ ≃ ℝ × ℝ`. -/
theorem isSubmersion_re : Manifold.IsSubmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Complex.re :=
  Manifold.IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt Complex.continuous_re.continuousAt
      Complex.equivRealProdCLM (chartAt ℂ x) (chartAt ℝ x.re) (mem_chart_source _ _)
      (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun y _ => by simp [chartAt_self_eq])

/-- Inversion `p ↦ -p` negates `dq ∧ dp`. -/
theorem areaForm_conj (v w : ℂ) : areaForm ![conj v, conj w] = -areaForm ![v, w] := by
  rw [areaForm_apply, areaForm_apply]
  simp only [Complex.conj_re, Complex.conj_im]
  ring

/-- The graph of composition is isotropic: on composable tangent vectors (`v_q = w_q`),
`ω(v ∘ w, v' ∘ w') = ω(v, v') + ω(w, w')`. -/
theorem areaForm_compCLM (v v' w w' : ℂ) (hv : v.re = w.re) (hv' : v'.re = w'.re) :
    areaForm ![compCLM (v, w), compCLM (v', w')] = areaForm ![v, v'] + areaForm ![w, w'] := by
  simp only [compCLM_apply, Function.uncurry_apply_pair, areaForm_apply, cotangentComp,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im, Complex.add_im,
    Complex.ofReal_im]
  rw [hv, hv']
  ring

/-- The cotangent groupoid `T*ℝ ⇉ ℝ` with its canonical symplectic form `dq ∧ dp`: the symplectic
groupoid of the zero Poisson structure on `ℝ`.
Catalogue: qt-con-symplectic-groupoid. -/
def cotGroupoid : SymplecticGroupoid 𝓘(ℝ, ℂ) ℂ 𝓘(ℝ, ℝ) ℝ where
  form := cotangentForm
  source := Complex.re
  target := Complex.re
  unit := fun x => (x : ℂ)
  inv := conj
  comp := cotangentComp
  source_comp g h _ := by simp [cotangentComp]
  target_comp g h hgh := by simp [cotangentComp, hgh]
  comp_assoc g h k _ _ := by
    apply Complex.ext <;> simp [cotangentComp]; ring
  source_unit x := by simp
  target_unit x := by simp
  unit_comp g := by apply Complex.ext <;> simp [cotangentComp]
  comp_unit g := by apply Complex.ext <;> simp [cotangentComp]
  source_inv g := by simp
  target_inv g := by simp
  comp_inv g := by apply Complex.ext <;> simp [cotangentComp]
  inv_comp g := by apply Complex.ext <;> simp [cotangentComp]
  contMDiff_source := contMDiff_iff_contDiff.2 Complex.reCLM.contDiff
  contMDiff_target := contMDiff_iff_contDiff.2 Complex.reCLM.contDiff
  isSubmersion_source := isSubmersion_re
  isSubmersion_target := isSubmersion_re
  contMDiff_unit := contMDiff_iff_contDiff.2 Complex.ofRealCLM.contDiff
  contMDiff_inv := contMDiff_iff_contDiff.2 Complex.conjCLE.contDiff
  contMDiffOn_comp := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, uncurry_cotangentComp]
    exact (contMDiff_iff_contDiff.2 compCLM.contDiff).contMDiffOn
  form_inv g v w := by
    rw [mfderiv_conj]
    exact areaForm_conj v w
  form_comp g h v v' w w' hgh hv hv' := by
    rw [mfderiv_re, mfderiv_re] at hv hv'
    rw [mfderivWithin_comp_apply g h v w hgh hv, mfderivWithin_comp_apply g h v' w' hgh hv']
    exact areaForm_compCLM v v' w w' hv hv'

end QT.Witnesses.Skein.Cluster.Double.Basic
