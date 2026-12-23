import Canon.Geometry.Manifold.Symplectic.DualPair
import Canon.Geometry.Manifold.Symplectic.DualPair.Sanity

open Set Function Manifold
open scoped Manifold ContDiff RightActions

noncomputable section

local notation "E2" => Fin 2 → ℝ
local notation "𝔼1" => EuclideanSpace ℝ (Fin 1)
local notation "𝔼2" => EuclideanSpace ℝ (Fin 2)

set_option quotPrecheck false in
local notation "I2" => (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))

namespace QT.Witnesses.Geometry.Manifold.Symplectic.DualPair

/-- The Hamiltonian flow of `H = y` on the plane `(ℝ², {x, y} = 1)`: the translations
`φₜ(p) = p - t e₁` (`dx/dt = {y, x} = -1`, `dy/dt = {y, y} = 0`). -/
def translationFlow :
    HamiltonianFlow 𝓘(ℝ, E2) (fun _ => stdBivector) (fun p : E2 => p 1) where
  toFun t p := p - t • ![1, 0]
  map_zero p := by simp
  hasDerivAt g hg p t := by
    have hd : Differentiable ℝ g := (contMDiff_iff_contDiff.mp hg).differentiable (by simp)
    have hc : HasDerivAt (fun s : ℝ => p - s • (![1, 0] : E2)) (-(![1, 0] : E2)) t := by
      simpa using ((hasDerivAt_id t).smul_const (![1, 0] : E2)).const_sub p
    refine ((hd _).hasFDerivAt.comp_hasDerivAt t hc).congr_deriv ?_
    rw [bivectorBracket_std, fderiv_coord, map_neg]
    simp

/-- The partial derivative `x ↦ df_x(v)`. -/
def partialDeriv (f : E2 → ℝ) (v : E2) : E2 → ℝ := fun x => fderiv ℝ f x v

theorem contDiff_partialDeriv {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (v : E2) :
    ContDiff ℝ ∞ (partialDeriv f v) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem hasFDerivAt_partialDeriv {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (v x : E2) :
    HasFDerivAt (partialDeriv f v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_infty_iff_fderiv.mp hf).2).differentiable (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (h2 x).hasFDerivAt

theorem bivectorBracket_std_eq (f g : E2 → ℝ) :
    bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) f g =
      partialDeriv f ![1, 0] * partialDeriv g ![0, 1] -
        partialDeriv g ![1, 0] * partialDeriv f ![0, 1] :=
  funext (bivectorBracket_std f g)

theorem fderiv_bivectorBracket_std {f g : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x w : E2) :
    fderiv ℝ (bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) f g) x w =
      fderiv ℝ (fderiv ℝ f) x w ![1, 0] * fderiv ℝ g x ![0, 1] +
        fderiv ℝ f x ![1, 0] * fderiv ℝ (fderiv ℝ g) x w ![0, 1] -
      (fderiv ℝ (fderiv ℝ g) x w ![1, 0] * fderiv ℝ f x ![0, 1] +
        fderiv ℝ g x ![1, 0] * fderiv ℝ (fderiv ℝ f) x w ![0, 1]) := by
  rw [bivectorBracket_std_eq]
  have h := ((hasFDerivAt_partialDeriv hf ![1, 0] x).mul
    (hasFDerivAt_partialDeriv hg ![0, 1] x)).sub
      ((hasFDerivAt_partialDeriv hg ![1, 0] x).mul (hasFDerivAt_partialDeriv hf ![0, 1] x))
  rw [h.fderiv]
  simp only [partialDeriv, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

theorem snd_fderiv_symm {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E2) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  hf.contDiffAt.isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out) v w

/-- The standard (symplectic) Poisson structure `∂x ∧ ∂y` on the plane, `{x, y} = 1`:
`{f, g} = f_x g_y - g_x f_y`. -/
def stdPoisson : PoissonStructure 𝓘(ℝ, E2) E2 where
  bivector _ := stdBivector
  contMDiff_bracket f g hf hg := by
    rw [contMDiff_iff_contDiff] at hf hg ⊢
    rw [bivectorBracket_std_eq]
    exact ((contDiff_partialDeriv hf _).mul (contDiff_partialDeriv hg _)).sub
      ((contDiff_partialDeriv hg _).mul (contDiff_partialDeriv hf _))
  jacobi f g k hf hg hk := by
    rw [contMDiff_iff_contDiff] at hf hg hk
    funext x
    simp only [Pi.add_apply, Pi.zero_apply, bivectorBracket_std]
    simp only [fderiv_bivectorBracket_std hf hg, fderiv_bivectorBracket_std hg hk,
      fderiv_bivectorBracket_std hk hf]
    rw [snd_fderiv_symm hf x ![0, 1] ![1, 0], snd_fderiv_symm hg x ![0, 1] ![1, 0],
      snd_fderiv_symm hk x ![0, 1] ![1, 0]]
    ring

/-- An alternating 2-form on the line `ℝ →L[ℝ] ℝ` vanishes. -/
theorem alt_real_eq_zero (w : (ℝ →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℝ →L[ℝ] ℝ) :
    w ![a, b] = 0 := by
  have key : ∀ a : ℝ →L[ℝ] ℝ, a = a 1 • ContinuousLinearMap.id ℝ ℝ := fun a => by
    ext; simp
  have h : ![a, b] = Function.update (Function.update
      (fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℝ) 0 (a 1 • ContinuousLinearMap.id ℝ ℝ)) 1
        (b 1 • ContinuousLinearMap.id ℝ ℝ) := by
    ext i : 1; fin_cases i
    · exact key _
    · exact key _
  rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_comm (by decide),
    ContinuousAlternatingMap.map_update_smul]
  simp [w.map_eq_zero_of_eq (fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℝ) (i := 0) (j := 1) rfl
    (by decide)]

/-- Every Poisson structure on `ℝ` has zero bracket: the zero Poisson structure on the legs of
`isDualPair_coord0_coord0` is forced. -/
theorem bivectorBracket_real_eq_zero (P : PoissonStructure 𝓘(ℝ, ℝ) ℝ) (f g : ℝ → ℝ) :
    bivectorBracket 𝓘(ℝ, ℝ) P.bivector f g = 0 :=
  funext fun x => alt_real_eq_zero (P.bivector x) _ _

attribute [local instance] unitsLineAction

/-- The principal `ℝˣ`-bundle `ℝˣ × ℝ → ℝ`, `ℝˣ` acting by right multiplication on the first
factor. -/
def unitsLinePrincipalBundle :
    ContMDiffPrincipalBundle I2 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝˣ × ℝ) ℝ ℝˣ :=
  unitsLineBundle.toContMDiffPrincipalBundle

/-- The gauge automorphism `(x, y) ↦ (2 x, y)` of `ℝˣ × ℝ → ℝ` with `x⁻¹ dx ∧ dy`: right
translation by `2 ∈ ℝˣ`, equivariant along the identity, preserving the invariant form. -/
def unitsLineTranslateTwo : unitsLineBundle.Hom unitsLineBundle where
  toFun z := (z.1 * Units.mk0 2 two_ne_zero, 1 * z.2)
  contMDiff := by
    have h := (unitsLineBundle.contMDiff_smul).comp
      (contMDiff_id.prodMk (contMDiff_const (c := Units.mk0 (2 : ℝ) two_ne_zero)))
    refine h.congr fun z => ?_
    simp [unitsLine_smul]
  exists_groupHom := ⟨MonoidHom.id ℝˣ, fun p g => by
    simp only [unitsLine_smul, MonoidHom.id_apply, Prod.mk.injEq, and_true]
    rw [mul_assoc, mul_comm g, ← mul_assoc]⟩
  pullbackTwoForm_form := by
    show pullbackTwoForm I2 I2 _ unitsLineForm = unitsLineForm
    rw [pullbackTwoForm_unitsLine_scale, one_smul]

/-- The translation group `(ℝ, +)`, written multiplicatively. -/
def TransLine : Type := Multiplicative 𝔼1

instance : CommGroup TransLine := inferInstanceAs (CommGroup (Multiplicative 𝔼1))
instance : TopologicalSpace TransLine := inferInstanceAs (TopologicalSpace 𝔼1)
instance : ChartedSpace 𝔼1 TransLine := inferInstanceAs (ChartedSpace 𝔼1 𝔼1)
instance : T2Space TransLine := inferInstanceAs (T2Space 𝔼1)
instance : SecondCountableTopology TransLine := inferInstanceAs (SecondCountableTopology 𝔼1)
instance : IsManifold (𝓡 1) ∞ TransLine := inferInstanceAs (IsManifold (𝓡 1) ∞ 𝔼1)

/-- The additive coordinate of a translation. -/
def TransLine.toE (g : TransLine) : 𝔼1 := Multiplicative.toAdd g

/-- The translation by a vector. -/
def TransLine.ofE (v : 𝔼1) : TransLine := Multiplicative.ofAdd v

@[simp] theorem TransLine.toE_mul (g h : TransLine) : (g * h).toE = g.toE + h.toE := rfl
@[simp] theorem TransLine.toE_one : (1 : TransLine).toE = 0 := rfl
@[simp] theorem TransLine.toE_ofE (v : 𝔼1) : (TransLine.ofE v).toE = v := rfl
theorem TransLine.ext_toE {g h : TransLine} (e : g.toE = h.toE) : g = h := e

instance : LieGroup (𝓡 1) ∞ TransLine where
  contMDiff_mul := contMDiff_add (𝓡 1) ∞ (G := 𝔼1)
  contMDiff_inv := contMDiff_neg (𝓡 1) ∞ (G := 𝔼1)

/-- `v ↦ v₀ e₀ : ℝ¹ → ℝ²`, the direction of the translations. -/
def embedX : 𝔼1 →L[ℝ] 𝔼2 :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single 0 1)

/-- `p ↦ p₁ : ℝ² → ℝ¹`, the projection to the base. -/
def projY : 𝔼2 →L[ℝ] 𝔼1 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

@[simp] theorem embedX_apply (v : 𝔼1) (i : Fin 2) : embedX v i = if i = 0 then v 0 else 0 := by
  fin_cases i <;> simp [embedX]

@[simp] theorem projY_apply (p : 𝔼2) (i : Fin 1) : projY p i = p 1 := by
  fin_cases i; simp [projY]

/-- Translations act on the plane along the first coordinate: `p <• g = p + g e₀`. -/
instance transAction : MulAction TransLineᵐᵒᵖ 𝔼2 where
  smul g p := p + embedX g.unop.toE
  one_smul p := by
    show p + embedX (1 : TransLine).toE = p
    simp
  mul_smul g h p := by
    show p + embedX (g * h).unop.toE = (p + embedX h.unop.toE) + embedX g.unop.toE
    simp only [MulOpposite.unop_mul, TransLine.toE_mul, map_add]
    abel

theorem trans_smul (p : 𝔼2) (g : TransLine) : p <• g = p + embedX g.toE := rfl

/-- The area form `dx ∧ dy` on `ℝ²`. -/
def areaE2 : 𝔼2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼2 ℝ (0 : Fin 1) (EuclideanSpace.proj 1)))

theorem areaE2_apply (v : Fin 2 → 𝔼2) : areaE2 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [areaE2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The splitting `p ↦ (p₁, p₀) : ℝ² ≃ ℝ¹ × ℝ`. -/
def splitE2 : 𝔼2 ≃L[ℝ] 𝔼1 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := (projY p, p 0)
      invFun q := EuclideanSpace.single 0 q.2 + EuclideanSpace.single 1 (q.1 0)
      map_add' p q := by ext <;> simp
      map_smul' c p := by ext <;> simp
      left_inv p := by ext i; fin_cases i <;> simp
      right_inv q := by
        ext i
        · fin_cases i; simp
        · simp }

theorem isSubmersion_projY : IsSubmersion (𝓡 2) (𝓡 1) ∞ projY :=
  IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_continuousAt projY.continuous.continuousAt
      splitE2 (chartAt 𝔼2 x) (chartAt 𝔼1 (projY x))
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun y _ => by simp [chartAt_self_eq, splitE2])

theorem pullbackTwoForm_translate (c : 𝔼2) :
    pullbackTwoForm (𝓡 2) (𝓡 2) (· + c) (fun _ => areaE2) = fun _ => areaE2 := by
  funext p
  simp only [pullbackTwoForm, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  ext v
  rfl

/-- The principal `ℝ`-bundle `ℝ² → ℝ`, `(x, y) ↦ y`, with `ℝ` translating `x`, and the invariant
closed form `dx ∧ dy` on the total space. -/
def translationBundle : PrincipalBundleWithForm (𝓡 2) (𝓡 1) (𝓡 1) 𝔼2 𝔼1 TransLine where
  proj := projY
  surjective_proj b := ⟨EuclideanSpace.single 1 (b 0), by ext i; fin_cases i; simp⟩
  isSubmersion_proj := isSubmersion_projY
  contMDiff_smul := by
    show ContMDiff _ _ ∞ fun q : 𝔼2 × TransLine => q.1 + embedX q.2.toE
    exact contMDiff_fst.add (embedX.contMDiff.comp (contMDiff_snd (M := 𝔼2) (N := 𝔼1)))
  proj_eq_proj_iff p q := by
    constructor
    · intro h
      refine ⟨TransLine.ofE (EuclideanSpace.single 0 (q 0 - p 0)), ?_⟩
      have h1 := congrArg (fun b : 𝔼1 => b 0) h
      simp only [projY_apply] at h1
      ext i; fin_cases i <;> simp [trans_smul, h1]
    · rintro ⟨g, rfl⟩
      ext i
      simp [trans_smul]
  free p g h := by
    refine TransLine.ext_toE ?_
    have h0 := congrArg (fun q : 𝔼2 => q 0) h
    simp only [trans_smul, PiLp.add_apply, embedX_apply, add_eq_left] at h0
    ext i; fin_cases i; simpa using h0
  form _ := areaE2
  contDiffWithinAt_form p := (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range (𝓡 2))
    (extChartAt (𝓡 2) p p)) (localTwoForm_self (fun _ => areaE2) p)).mpr contDiffWithinAt_const
  closed_form p := (congrArg (fun f => extDerivWithin f (range (𝓡 2)) (extChartAt (𝓡 2) p p) = 0)
    (localTwoForm_self (fun _ => areaE2) p)).mpr (extDerivWithin_const_eq_zero _ _ _)
  pullbackTwoForm_smul g := pullbackTwoForm_translate (embedX g.toE)

/-- The form of `translationBundle` is `dx ∧ dy`, which is nonzero: `(dx ∧ dy)(e₀, e₁) = 1`. -/
theorem translationBundle_form :
    translationBundle.form = (fun _ => areaE2) ∧
      areaE2 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 :=
  ⟨rfl, by simp [areaE2_apply]⟩

/-- `ℝ² → ℝ` with `ℝ` translating `x` and the invariant form `dx ∧ dy`, as an object of the
category of principal bundles with an invariant closed 2-form. -/
def translationObject : PrincipalBundleWithFormCat.{0} where
  dimP := 2
  dimB := 1
  dimG := 1
  P := 𝔼2
  B := 𝔼1
  G := TransLine
  bundle := translationBundle

end QT.Witnesses.Geometry.Manifold.Symplectic.DualPair
