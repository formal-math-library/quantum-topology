import Canon.RepresentationTheory.GeometricLanglands.Oper.Stack
import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory Polynomial TensorProduct AlgebraicGeometry AddAction

namespace OperStackSanity

/-- The affine line `Spec ℚ[t]` with coordinate `t` and `∂ = d/dt`. -/
def lineCoord : CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := derivation_ext (by simp)

/-- The `SL₂`-oper `∂ + f + q e` (Sturm–Liouville `∂² - q`) on a chart `Spec A`. -/
def canonicalForm {A : Type*} [CommRing A] (q : A) : SlTwoOperForm A where
  form := !![0, q; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- `∂ + M'`,
`M' = [[t, -t² - 1], [1, -t]]`, on the affine line `Spec ℚ[t]`, the gauge transform of `∂ + f` by
`g = [[1, t], [0, 1]]`; `c(∇) = 1 dt` is nowhere vanishing. -/
def shiftedForm : SlTwoOperForm ℚ[X] where
  form := !![X, -X ^ 2 - 1; 1, -X]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- `∂ + 2f` over `ℚ`, whose `c(∇)` is `2`. -/
def slopeTwoForm : SlTwoOperForm ℚ where
  form := !![0, 0; 2, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- Non-instance: `∂ + t f` is not an `SL₂`-oper on the line: `c(∇) = t dt` vanishes at `t = 0`. -/
theorem not_exists_vanishing_c :
    ¬ ∃ F : SlTwoOperForm ℚ[X], F.form = !![0, 0; X, 0] := by
  rintro ⟨F, hF⟩
  have h := F.isUnit_form
  rw [hF] at h
  exact not_isUnit_X (by simpa using h)

/-- `∂ + 2f`, with constant nonzero `c(∇) = 2`, is an `SL₂`-oper on the line. -/
theorem exists_c_two : ∃ F : SlTwoOperForm ℚ[X], F.form = !![0, 0; 2, 0] :=
  ⟨⟨!![0, 0; 2, 0], by simp [Matrix.trace_fin_two],
    by
      have h : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
      rw [map_ofNat] at h
      exact h⟩, rfl⟩

/-- Test (gauge action `g M g⁻¹ - (∂g) g⁻¹`): `g = [[1, t], [0, 1]]` is an isomorphism of
`SL₂`-opers `∂ + f → ∂ + [[t, -t² - 1], [1, -t]]`. -/
theorem nonempty_gauge_unipotent :
    Nonempty (SlTwoOperForm.Gauge lineCoord (canonicalForm 0) shiftedForm) :=
  ⟨{ mat := !![1, X; 0, 1]
     mat_one_zero := by simp
     det_mat := by simp [Matrix.det_fin_two]
     conj := by
       ext i j : 1
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, shiftedForm, lineCoord]
       ring }⟩

/-- `∂ + M'`, `M' = [[t, -t² + t - 1], [1, -t]]`, the gauge transform of the Airy oper
`∂ + f + t e` (`∂² - t`) by `g = [[1, t], [0, 1]]`. -/
def airyShiftedForm : SlTwoOperForm ℚ[X] where
  form := !![X, -X ^ 2 + X - 1; 1, -X]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- The unipotent gauge map
`g = [[1, t], [0, 1]] ∈ B(ℚ[t])` from the Airy `SL₂`-oper `∂ + f + t e` on the affine line to
`∂ + [[t, -t² + t - 1], [1, -t]]`, i.e. `M' g = g M - ∂g`. -/
def airyGauge : SlTwoOperForm.Gauge lineCoord (canonicalForm X) airyShiftedForm where
  mat := !![1, X; 0, 1]
  mat_one_zero := by simp
  det_mat := by simp [Matrix.det_fin_two]
  conj := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, airyShiftedForm, lineCoord]
    ring

/-- Test (Deligne–Mumford, BD Prop. 3.1.4): the automorphisms of the `SL₂`-oper `∂ + f` on the
line are the centre `{±1}`, a finite group. -/
theorem gauge_canonical_eq (g : SlTwoOperForm.Gauge lineCoord (canonicalForm 0) (canonicalForm 0)) :
    g.mat = 1 ∨ g.mat = -1 := by
  obtain ⟨m, h10, hdet, hconj⟩ := g
  have e : ∀ i j, ((canonicalForm (0 : ℚ[X])).form * m) i j =
      (m * (canonicalForm (0 : ℚ[X])).form - m.map lineCoord.deriv) i j := fun i j => by
    rw [hconj]
  have e00 := e 0 0
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, lineCoord, h10] at e00 e10 e11
  have hd : m 1 1 = m 0 0 := e10.symm
  rw [hd] at e11
  have h2 : (2 : ℚ[X]) * m 0 1 = 0 := by linear_combination -e00 + e11
  have hb : m 0 1 = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, hd] at hdet
  show m = 1 ∨ m = -1
  rcases mul_self_eq_one_iff.mp hdet with ha | ha
  · left
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hd, h10]
  · right
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hd, h10]

/-- Characterisation (groupoid law): `g'' = g' g` composes gauge isomorphisms, and `g g⁻¹ = 1`. -/
theorem gauge_comp_symm_mat {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {c : CurveCoordinate k A} {F F' F'' : SlTwoOperForm A} (g : SlTwoOperForm.Gauge c F F')
    (g' : SlTwoOperForm.Gauge c F' F'') :
    (g.comp g').mat = g'.mat * g.mat ∧ (g.comp g.symm).mat = (SlTwoOperForm.Gauge.id c F).mat := by
  refine ⟨rfl, ?_⟩
  show g.mat⁻¹ * g.mat = 1
  exact Matrix.nonsing_inv_mul _ (by rw [g.det_mat]; exact isUnit_one)

/-- Test (base change along `ℚ → ℚ[s]`, `X_ℚ → X_{ℚ[s]}`): the pullback of `∂ + f` over
`ℚ[t] ⊗ ℚ` has connection form `[[0, 0], [1, 0]]` over `ℚ[t] ⊗ ℚ[s]`. -/
theorem map_curveMap_canonicalForm :
    ((canonicalForm (0 : (DAlgCat.curve lineCoord ℚ).ring)).map
      (DAlgCat.curveMap (c := lineCoord) (R := ℚ) (Algebra.ofId ℚ ℚ[X])).toRingHom).form =
      !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SlTwoOperForm.map, canonicalForm]

/-- Test (base change with non-constant entries): restricting `∂ + [[t, -t² - 1], [1, -t]]` to
`t = 1` along `ℚ[t] → ℚ` gives `[[1, -2], [1, -1]]`. -/
theorem map_eval_shiftedForm :
    (shiftedForm.map (Polynomial.evalRingHom 1)).form = !![1, -2; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [SlTwoOperForm.map, shiftedForm]

/-- `∂ + [[a, -a² - 1], [1, -a]]` over a `D`-algebra `D`, the gauge transform of `∂ + f`
by `[[1, a], [0, 1]]` when `∇ a = 1`. -/
def unipotentForm {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}
    (D : DAlgCat c) (a : D.ring) : SlTwoOperForm D.ring where
  form := !![a, -a ^ 2 - 1; 1, -a]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- `g = [[1, a], [0, 1]] ∈ B(D)` is an isomorphism `∂ + f → unipotentForm D a` in the
family over `D`, whenever `∇ a = 1`. -/
def unipotentRelGauge {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {c : CurveCoordinate k A} (D : DAlgCat c) (a : D.ring) (ha : D.deriv a = 1) :
    SlTwoOperForm.RelGauge D (canonicalForm 0) (unipotentForm D a) where
  mat := !![1, a; 0, 1]
  mat_one_zero := by simp
  det_mat := by simp [Matrix.det_fin_two]
  conj := by
    have h1 : D.deriv 1 = 0 := by
      have h := D.deriv_mul 1 1
      simp only [mul_one, one_mul] at h
      linear_combination -h
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, unipotentForm, h1, ha]
    ring

/-- On `X_R = Spec (ℚ[t] ⊗ ℚ[s])`, the family of points `a = t + s` has `(∂ ⊗ 1) a = 1`. -/
theorem curve_deriv_shift :
    (DAlgCat.curve lineCoord ℚ[X]).deriv ((X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ[ℚ] X :
      ℚ[X] ⊗[ℚ] ℚ[X])) = 1 := by
  change lineCoord.deriv.toLinearMap.rTensor ℚ[X] (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ[ℚ] X) = 1
  simp [lineCoord, Algebra.TensorProduct.one_def]

/-- A morphism of
`Op_G(U)(R)`, `G = SL₂`, `U = Spec ℚ[t]`, `R = ℚ[s]`: the family over the
`s`-line of unipotent gauge isomorphisms `g = [[1, t + s], [0, 1]] ∈ B(ℚ[t] ⊗ ℚ[s])` from the
constant oper `∂ + f` (Sturm–Liouville `∂²`) to `∂ + [[t + s, -(t + s)² - 1], [1, -(t + s)]]`,
i.e. `M' g = g M - (∂ ⊗ 1) g` (BD §3.1.11, `g (∂ + M) g⁻¹`). -/
def lineFamilyRelGauge :
    SlTwoOperForm.RelGauge (DAlgCat.curve lineCoord ℚ[X]) (canonicalForm 0)
      (unipotentForm (DAlgCat.curve lineCoord ℚ[X])
        (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ[ℚ] X)) :=
  unipotentRelGauge _ _ curve_deriv_shift

/-- Non-degenerate: the gauge matrix of `lineFamilyRelGauge` is not the identity. -/
theorem lineFamilyRelGauge_mat_ne_one : lineFamilyRelGauge.mat ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  change (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ[ℚ] X : ℚ[X] ⊗[ℚ] ℚ[X]) = 0 at h01
  have hm := congrArg (Algebra.TensorProduct.lmul' ℚ (S := ℚ[X])) h01
  rw [map_add, map_zero, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, ← two_mul] at hm
  exact X_ne_zero ((mul_eq_zero.mp hm).resolve_left two_ne_zero)

section SLOperAgreement

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

/-- On a chart with coordinate `t`, `Θ_U = Derivation k A A` is free on `∂`: `ξ ↦ ξ t`. -/
def derivationEquiv (c : CurveCoordinate k A) : Derivation k A A ≃ₗ[A] A where
  toFun ξ := ξ c.coord
  map_add' _ _ := rfl
  map_smul' a ξ := by rw [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
  invFun a := a • c.deriv
  left_inv ξ := (c.eq_smul_deriv ξ).symm
  right_inv a := by
    change (a • c.deriv) c.coord = a
    rw [Derivation.smul_apply, c.deriv_coord, smul_eq_mul, mul_one]

/-- A coordinate makes `Θ_U` a line bundle, the curve hypothesis of `…Oper.Basic`. -/
theorem invertible_derivation (c : CurveCoordinate k A) :
    Module.Invertible A (Derivation k A A) :=
  .congr (derivationEquiv c).symm

variable [Module.Invertible A (Derivation k A A)]

/-- The connection `∇_ξ = ξ + ξ(t) M` of `∂ + M` on `𝒪² = Fin 2 → A`. -/
def operConnection (c : CurveCoordinate k A) (F : SlTwoOperForm A) :
    ModuleConnection k A (Fin 2 → A) where
  toFun ξ m i := ξ (m i) + ξ c.coord * (F.form.mulVec m) i
  add_left ξ η m := by
    funext i
    simp only [Derivation.add_apply, Pi.add_apply]
    ring
  smul_left a ξ m := by
    funext i
    simp only [Derivation.smul_apply, smul_eq_mul, Pi.smul_apply]
    ring
  add_right ξ m m' := by
    funext i
    simp only [Pi.add_apply, map_add, Matrix.mulVec_add]
    ring
  leibniz ξ a m := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Matrix.mulVec_smul]
    ring

/-- The line `L = A e₀ = {m | m₁ = 0} ⊂ 𝒪²` stabilised by `B` (upper triangular). -/
def operLine : Submodule A (Fin 2 → A) :=
  LinearMap.ker (LinearMap.proj (R := A) (φ := fun _ => A) 1)

theorem mem_operLine {m : Fin 2 → A} : m ∈ operLine ↔ m 1 = 0 := Iff.rfl

/-- The flag `0 ⊂ L ⊂ 𝒪²` of the `B`-reduction. -/
def operFilt : ℕ → Submodule A (Fin 2 → A)
  | 0 => ⊥
  | 1 => operLine
  | _ + 2 => ⊤

theorem operFilt_mono : Monotone (operFilt (A := A)) :=
  monotone_nat_of_le_succ fun n => match n with
    | 0 => bot_le
    | 1 => le_top
    | _ + 2 => le_rfl

/-- `gr₁ = L ≅ 𝒪`. -/
def grZeroEquiv :
    (operFilt (A := A) 1 ⧸ (operFilt (A := A) 0).comap (operFilt (A := A) 1).subtype) ≃ₗ[A] A := by
  let f : operFilt (A := A) 1 →ₗ[A] A := (LinearMap.proj 0).comp (operFilt (A := A) 1).subtype
  have hf : Function.Surjective f := fun a => ⟨⟨(Pi.single (0 : Fin 2) a : Fin 2 → A), by
    change (Pi.single (0 : Fin 2) a : Fin 2 → A) 1 = 0
    simp⟩, by simp [f]⟩
  have hk : LinearMap.ker f = (operFilt (A := A) 0).comap (operFilt (A := A) 1).subtype := by
    ext ⟨m, hm⟩
    change m 1 = 0 at hm
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, f,
      LinearMap.comp_apply, LinearMap.proj_apply]
    change m 0 = 0 ↔ m ∈ (⊥ : Submodule A (Fin 2 → A))
    rw [Submodule.mem_bot]
    constructor
    · intro h0
      funext i
      fin_cases i
      exacts [h0, hm]
    · intro h
      rw [h, Pi.zero_apply]
  exact (Submodule.quotEquivOfEq _ _ hk).symm.trans (f.quotKerEquivOfSurjective hf)

/-- `gr₂ = 𝒪² / L ≅ 𝒪`. -/
def grOneEquiv :
    (operFilt (A := A) 2 ⧸ (operFilt (A := A) 1).comap (operFilt (A := A) 2).subtype) ≃ₗ[A] A := by
  let f : operFilt (A := A) 2 →ₗ[A] A := (LinearMap.proj 1).comp (operFilt (A := A) 2).subtype
  have hf : Function.Surjective f := fun a =>
    ⟨⟨(Pi.single (1 : Fin 2) a : Fin 2 → A), Submodule.mem_top⟩, by simp [f]⟩
  have hk : LinearMap.ker f = (operFilt (A := A) 1).comap (operFilt (A := A) 2).subtype := by
    ext ⟨m, hm⟩
    rfl
  exact (Submodule.quotEquivOfEq _ _ hk).symm.trans (f.quotKerEquivOfSurjective hf)

theorem operConnection_deriv_one (c : CurveCoordinate k A) (F : SlTwoOperForm A)
    (m : Fin 2 → A) (hm : m 1 = 0) :
    (operConnection c F).toFun c.deriv m 1 = F.form 1 0 * m 0 := by
  change c.deriv (m 1) + c.deriv c.coord * (F.form.mulVec m) 1 = _
  rw [hm, map_zero, c.deriv_coord, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm,
    mul_zero, add_zero, zero_add]

/-- Agreement (`…Oper.Basic`): the `SL₂`-oper `∂ + M` of a chart with coordinate `t` is an
`SLOper k A 2` on `𝒪²`. -/
def toSLOper (c : CurveCoordinate k A) (F : SlTwoOperForm A) : SLOper k A 2 (Fin 2 → A) where
  toModuleConnection := operConnection c F
  filt := operFilt
  monotone := operFilt_mono
  filt_zero := rfl
  filt_of_le i hi := match i, hi with
    | _ + 2, _ => rfl
  gr_invertible i hi := match i, hi with
    | 0, _ => .congr grZeroEquiv.symm
    | 1, _ => .congr grOneEquiv.symm
  transversal i ξ m hm := match i, hm with
    | 0, hm => by
      rw [show m = 0 from hm]
      change (fun j => ξ ((0 : Fin 2 → A) j) + ξ c.coord * (F.form.mulVec 0) j) 1 = 0
      simp
    | 1, _ => Submodule.mem_top
    | _ + 2, _ => Submodule.mem_top
  nondeg_inj i hi m hm h := match i, hi with
    | 0, _ => by
      have hm1 : m 1 = 0 := hm
      have h1 : (operConnection c F).toFun c.deriv m 1 = 0 := h c.deriv
      rw [operConnection_deriv_one c F m hm1] at h1
      have h0 : m 0 = 0 := (F.isUnit_form.mul_right_eq_zero).mp h1
      change m = 0
      funext j
      fin_cases j
      exacts [h0, hm1]
  nondeg_surj i hi φ := match i, hi with
    | 0, _ => by
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (φ c.deriv)
      have hinv := Ring.mul_inverse_cancel _ F.isUnit_form
      refine ⟨(Pi.single (0 : Fin 2) (Ring.inverse (F.form 1 0) * w.1 1) : Fin 2 → A), ?_,
        fun ξ => ⟨Submodule.mem_top, ?_⟩⟩
      · change (Pi.single (0 : Fin 2) (Ring.inverse (F.form 1 0) * w.1 1) : Fin 2 → A) 1 = 0
        exact Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) _
      rw [show φ ξ = ξ c.coord • φ c.deriv by rw [← map_smul, ← c.eq_smul_deriv ξ], ← hw,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      change ξ c.coord * w.1 1 - (ξ ((Pi.single (0 : Fin 2) (Ring.inverse (F.form 1 0) * w.1 1) :
        Fin 2 → A) 1) + ξ c.coord * F.form.mulVec (Pi.single (0 : Fin 2)
          (Ring.inverse (F.form 1 0) * w.1 1)) 1) = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), map_zero, mul_zero, add_zero,
        zero_add]
      linear_combination (-(ξ c.coord * w.1 1)) * hinv
  vol := Matrix.detRowAlternating
  vol_generates φ := by
    refine ⟨φ (Pi.basisFun A (Fin 2)), ?_, fun a ha => ?_⟩
    · rw [← Pi.basisFun_det]
      exact φ.eq_smul_basis_det _
    · rw [ha, AlternatingMap.smul_apply, ← Pi.basisFun_det, Module.Basis.det_self, smul_eq_mul,
        mul_one]
  vol_horizontal ξ m := by
    have htr : F.form 0 0 + F.form 1 1 = 0 := by
      simpa only [Matrix.trace_fin_two] using F.trace_form
    change ξ (Matrix.det (Matrix.of m)) =
      ∑ j, Matrix.det (Matrix.of (Function.update m j ((operConnection c F).toFun ξ (m j))))
    simp only [Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    change _ = (ξ (m 0 0) + ξ c.coord * (F.form.mulVec (m 0)) 0) * m 1 1 -
      (ξ (m 0 1) + ξ c.coord * (F.form.mulVec (m 0)) 1) * m 1 0 +
      (m 0 0 * (ξ (m 1 1) + ξ c.coord * (F.form.mulVec (m 1)) 1) -
        m 0 1 * (ξ (m 1 0) + ξ c.coord * (F.form.mulVec (m 1)) 0))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_sub, Derivation.leibniz,
      smul_eq_mul]
    linear_combination (-(ξ c.coord * (m 0 0 * m 1 1 - m 0 1 * m 1 0))) * htr

/-- Agreement (gauge): a gauge transformation `g : ∂ + M → ∂ + M'` is an isomorphism `m ↦ g m` of
the two `SLOper`s: it intertwines the connections, preserves the flag and the volume form. -/
theorem toSLOper_gauge (c : CurveCoordinate k A) {F F' : SlTwoOperForm A}
    (g : SlTwoOperForm.Gauge c F F') :
    (∀ ξ m, (toSLOper c F').toFun ξ (g.mat.mulVec m) =
      g.mat.mulVec ((toSLOper c F).toFun ξ m)) ∧
    (∀ i m, m ∈ (toSLOper c F).filt i → g.mat.mulVec m ∈ (toSLOper c F').filt i) ∧
    ∀ m, (toSLOper c F').vol (fun j => g.mat.mulVec (m j)) = (toSLOper c F).vol m := by
  refine ⟨fun ξ m => ?_, fun i m hm => ?_, fun m => ?_⟩
  · have e : ∀ i j, (F'.form * g.mat) i j = (g.mat * F.form - g.mat.map c.deriv) i j :=
      fun i j => by rw [g.conj]
    have hξ : ∀ a, ξ a = ξ c.coord * c.deriv a := fun a => by
      conv_lhs => rw [c.eq_smul_deriv ξ]
      rfl
    funext i
    change ξ (g.mat.mulVec m i) + ξ c.coord * F'.form.mulVec (g.mat.mulVec m) i =
      g.mat.mulVec (fun l => ξ (m l) + ξ c.coord * F.form.mulVec m l) i
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply, Fin.sum_univ_two] at e
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, Derivation.leibniz,
      smul_eq_mul]
    linear_combination m 0 * hξ (g.mat i 0) + m 1 * hξ (g.mat i 1) +
      ξ c.coord * m 0 * e i 0 + ξ c.coord * m 1 * e i 1
  · match i, hm with
    | 0, hm =>
      rw [show m = 0 from hm, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    | 1, hm =>
      have hm1 : m 1 = 0 := hm
      change g.mat.mulVec m 1 = 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g.mat_one_zero, hm1, zero_mul, mul_zero,
        add_zero]
    | _ + 2, _ => exact Submodule.mem_top
  · have hdet := g.det_mat
    rw [Matrix.det_fin_two] at hdet
    change Matrix.det (Matrix.of fun j => g.mat.mulVec (m j)) = Matrix.det (Matrix.of m)
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (m 0 0 * m 1 1 - m 0 1 * m 1 0) * hdet

end SLOperAgreement

/-- The line `Spec ℚ[t]` with coordinate `t`: `Θ` is a line bundle. -/
instance lineCoordInvertible : Module.Invertible ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  invertible_derivation lineCoord

/-- Test (agreement on the model): in `toSLOper` of `shiftedForm`, `∇_∂ e₀ = (t, 1)`, leaving the
line `A e₀` of the flag (`c(∇) = 1`). -/
theorem toSLOper_shiftedForm :
    (toSLOper lineCoord shiftedForm).toFun lineCoord.deriv (Pi.single 0 1) = ![X, 1] := by
  funext i
  change lineCoord.deriv ((Pi.single 0 1 : Fin 2 → ℚ[X]) i) + lineCoord.deriv X *
    shiftedForm.form.mulVec (Pi.single 0 1) i = _
  fin_cases i <;> simp [shiftedForm, lineCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Translating `∂ + f + q e` by `μ dt²` gives `∂ + f + (q + μ) e` (`q ↦ q + μ`). -/
theorem translate_canonicalForm (q μ : ℚ[X]) :
    ((canonicalForm q).translate μ).form = (canonicalForm (q + μ)).form := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SlTwoOperForm.translate, canonicalForm]

/-- Test (trace-form normalisation `n_{F_B} ≅ ω` through `c(∇)`): translating `∂ + 2f` by `dt²`
adds `(1/2) e`, not `2 e`. -/
theorem translate_slopeTwoForm : (slopeTwoForm.translate 1).form 0 1 = 1 / 2 := by
  simp [SlTwoOperForm.translate, slopeTwoForm, Ring.inverse_eq_inv']

/-- Characterisation (action law): `(F + μ) + μ' = F + (μ + μ')`. -/
theorem translate_translate {A : Type*} [CommRing A] (F : SlTwoOperForm A) (μ μ' : A) :
    ((F.translate μ).translate μ').form = (F.translate (μ + μ')).form := by
  simp [SlTwoOperForm.translate, add_assoc, add_mul, Matrix.single_add]

/-- Degenerate (zero section): `F + 0 = F`. -/
theorem translate_zero {A : Type*} [CommRing A] (F : SlTwoOperForm A) : F.translate 0 = F :=
  SlTwoOperForm.ext <| by
    simp only [SlTwoOperForm.translate, zero_mul, Matrix.single_zero, add_zero]

/-- `(∂ + f + q e) + μ = ∂ + f + (q + μ)` as opers over any chart. -/
theorem translate_canonicalForm_eq {A : Type*} [CommRing A] (q μ : A) :
    (canonicalForm q).translate μ = canonicalForm (q + μ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SlTwoOperForm.translate, canonicalForm]

section Adjoint

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (c : CurveCoordinate k A)

/-- Characterisation (descent): translation commutes with `B_ad`-gauge, `g : F → G` is also an
isomorphism `F + μ → G + μ`. -/
theorem translate_adGauge {F G : SlTwoOperForm A} (g : SlTwoOperForm.AdGauge c F G) (μ : A) :
    Nonempty (SlTwoOperForm.AdGauge c (F.translate μ) (G.translate μ)) := by
  have h10 := congrFun (congrFun g.conj 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, g.mat_one_zero] at h10
  have ha := Ring.inverse_mul_cancel _ G.isUnit_form
  have hb := Ring.mul_inverse_cancel _ F.isUnit_form
  have key : Matrix.single 0 1 (μ * Ring.inverse (G.form 1 0)) * g.mat =
      g.mat * Matrix.single 0 1 (μ * Ring.inverse (F.form 1 0)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single_apply, g.mat_one_zero]
    linear_combination (-(μ * Ring.inverse (G.form 1 0) * Ring.inverse (F.form 1 0))) * h10 -
      (μ * Ring.inverse (G.form 1 0) * g.mat 1 1) * hb + (μ * g.mat 0 0 *
        Ring.inverse (F.form 1 0)) * ha
  refine ⟨⟨g.mat, g.mat_one_zero, g.isUnit_det, g.scal, ?_⟩⟩
  simp only [SlTwoOperForm.translate]
  rw [Matrix.add_mul, Matrix.mul_add, g.conj, key]
  abel

/-- Characterisation (Drinfeld–Sokolov, `2` invertible): every `𝔰𝔩₂`-oper is `B_ad`-isomorphic to
some `∂ + f + q e`. -/
theorem exists_adGauge_canonicalForm (h2 : IsUnit (2 : A)) (F : SlTwoOperForm A) :
    ∃ q : A, Nonempty (SlTwoOperForm.AdGauge c F (canonicalForm q)) := by
  obtain ⟨M, htr, hu⟩ := F
  have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
  have he := Ring.mul_inverse_cancel _ hu
  have h2' := Ring.mul_inverse_cancel _ h2
  refine ⟨M 1 0 * M 0 1 + (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2) *
      M 1 1 - c.deriv (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2) +
      c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2 *
        (M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2),
    ⟨⟨!![M 1 0, M 1 1 + c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2; 0, 1], rfl, ?_,
      -(c.deriv (M 1 0) * Ring.inverse (M 1 0) * Ring.inverse 2), ?_⟩⟩⟩
  · simpa [Matrix.det_fin_two] using hu
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul] <;>
      simp [canonicalForm]
    all_goals first
      | ring1
      | linear_combination (-(M 1 0)) * htr' - (c.deriv (M 1 0) * 2 * Ring.inverse 2) * he -
          c.deriv (M 1 0) * h2'

/-- Characterisation (freeness on classes): `∂ + f + q e ≅ ∂ + f + q' e` in `Op_{𝔰𝔩₂}` forces
`q = q'` (`2` invertible). -/
theorem canonicalForm_eq_of_adGauge (h2 : IsUnit (2 : A)) {q q' : A}
    (g : SlTwoOperForm.AdGauge c (canonicalForm q) (canonicalForm q')) : q = q' := by
  obtain ⟨m, h10, hdet, s, hconj⟩ := g
  have e : ∀ i j, ((canonicalForm q').form * m) i j =
      (m * (canonicalForm q).form - m.map c.deriv - s • m) i j := fun i j => by rw [hconj]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, h10] at e00 e01 e10 e11
  have hb : m 0 1 = 0 := by
    rw [e10] at e00
    have : (2 : A) * m 0 1 = 2 * 0 := by linear_combination e11 - e00
    exact h2.mul_left_cancel this
  rw [hb] at e01
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have hu : IsUnit (m 1 1) := isUnit_of_mul_isUnit_right hdet
  refine (hu.mul_right_cancel ?_).symm
  simp at e01
  linear_combination e01 + q * e10

/-- Characterisation (torsor, BD §3.1.7): on the chart, `Γ(U, ω^{⊗2})` acts freely and
transitively on `B_ad`-isomorphism classes of `𝔰𝔩₂`-opers (`2` invertible): for all `F, F'` there
is exactly one `μ` with `F + μ ≅ F'`. -/
theorem existsUnique_translate_adGauge (h2 : IsUnit (2 : A)) (F F' : SlTwoOperForm A) :
    ∃! μ : A, Nonempty (SlTwoOperForm.AdGauge c (F.translate μ) F') := by
  obtain ⟨q, ⟨g⟩⟩ := exists_adGauge_canonicalForm c h2 F
  obtain ⟨q', ⟨g'⟩⟩ := exists_adGauge_canonicalForm c h2 F'
  refine ⟨q' - q, ?_, fun μ ⟨h⟩ => ?_⟩
  · obtain ⟨t⟩ := translate_adGauge c g (q' - q)
    rw [translate_canonicalForm_eq, add_sub_cancel] at t
    exact ⟨t.comp g'.symm⟩
  · obtain ⟨t⟩ := translate_adGauge c g μ
    rw [translate_canonicalForm_eq] at t
    have := canonicalForm_eq_of_adGauge c h2 ((t.symm.comp h).comp g')
    linear_combination this

end Adjoint

/-- `∂ + 2f` on the line, `c(∇) = 2 dt`. -/
def slopeTwoLine : SlTwoOperForm ℚ[X] where
  form := !![0, 0; 2, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by
    have h : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
    rw [map_ofNat] at h
    exact h

theorem exists_translate_adGauge_slopeTwoLine :
    ∃ μ : ℚ[X], Nonempty (SlTwoOperForm.AdGauge lineCoord ((canonicalForm 0).translate μ)
      slopeTwoLine) := by
  have h2 : IsUnit (2 : ℚ[X]) := by
    have h : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
    rwa [map_ofNat] at h
  refine ⟨0, ⟨⟨!![1, 0; 0, 2], rfl, ?_, 0, ?_⟩⟩⟩
  · simpa [Matrix.det_fin_two] using h2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, slopeTwoLine,
        SlTwoOperForm.translate, lineCoord]

/-- A morphism of `Op_{𝔰𝔩₂} = Op_{PGL₂}` on the
line `Spec ℚ[t]`: the `B_ad`-gauge transformation `g = diag(1, 2) ∈ B(GL₂)(ℚ[t])`, scalar
`s = 0`, from `∂ + f` to `∂ + 2f` (BD §3.1.7). It has `det g = 2`, and it is not in the image of
`B(SL₂)`: no `SL₂`-gauge joins the two opers. -/
def slopeTwoAdGauge : SlTwoOperForm.AdGauge lineCoord (canonicalForm 0) slopeTwoLine where
  mat := !![1, 0; 0, 2]
  mat_one_zero := rfl
  isUnit_det := by
    have h : IsUnit (C (2 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr two_ne_zero)
    rw [map_ofNat] at h
    simpa [Matrix.det_fin_two] using h
  scal := 0
  conj := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, canonicalForm, slopeTwoLine, lineCoord]

/-- Characterisation (the source's identification): `(F₀ + μ, ν) = (F₀, μ + ν)` in `P ×^W V`. -/
theorem induced_mk_vadd {W V P : Type*} [AddCommGroup W] [AddCommGroup V] [AddAction W P]
    (j : W →+ V) (w : W) (p : P) (v : V) :
    Induced.mk j (w +ᵥ p) v = Induced.mk j p (j w + v) :=
  Quotient.sound ⟨w, Prod.ext rfl (add_sub_cancel_left _ _).symm⟩

/-- `p ↦ (p, 0)`, equivariant along `inl : ℤ → ℤ × ℤ`. -/
def pushInl : ℤ → ℤ × ℤ := fun p => (p, 0)

/-- `pushInl` is `inl`-equivariant. -/
theorem pushInl_vadd (w p : ℤ) :
    pushInl (w +ᵥ p) = AddMonoidHom.id (ℤ × ℤ) (AddMonoidHom.inl ℤ ℤ w) +ᵥ pushInl p := by
  simp [pushInl]

/-- For `ℤ` acting on itself, `V = ℤ²`, `j = inl` and `push p = (p, 0)`, (43) sends
`[3, (1, 2)]` to `(1, 2) + (3, 0) = (4, 2)`. -/
theorem operMap_test :
    Induced.operMap (AddMonoidHom.id (ℤ × ℤ)) pushInl pushInl_vadd
      (Induced.mk (AddMonoidHom.inl ℤ ℤ) (3 : ℤ) ((1, 2) : ℤ × ℤ)) = (4, 2) := rfl

/-- Characterisation: (43) is `V`-equivariant, `i F₀ + (ν + ν') = (i F₀ + ν) + ν'`. -/
theorem operMap_vadd {W V P V' Y : Type*} [AddCommGroup W] [AddCommGroup V] [AddAction W P]
    [AddCommGroup V'] [AddAction V' Y] {j : W →+ V} (φ : V →+ V') (push : P → Y)
    (hpush : ∀ w p, push (w +ᵥ p) = φ (j w) +ᵥ push p) (v : V) (x : Induced j P) :
    Induced.operMap φ push hpush (v +ᵥ x) = φ v +ᵥ Induced.operMap φ push hpush x := by
  refine Quotient.ind (motive := fun x : Induced j P =>
    Induced.operMap φ push hpush (v +ᵥ x) = φ v +ᵥ Induced.operMap φ push hpush x) (fun a => ?_) x
  obtain ⟨p, v₀⟩ := a
  show φ (v₀ + v) +ᵥ push p = φ v +ᵥ (φ v₀ +ᵥ push p)
  rw [vadd_vadd, map_add, add_comm]

/-- Degenerate: the contracted product of the empty `W`-set is empty. -/
theorem isEmpty_induced {W V P : Type*} [AddCommGroup W] [AddCommGroup V] [AddAction W P]
    [IsEmpty P] (j : W →+ V) : IsEmpty (Induced j P) :=
  ⟨fun x => Quotient.ind (motive := fun _ : Induced j P => False) (fun a => isEmptyElim a.1) x⟩

/-- Characterisation (BD §3.1.9): if `P` is a `W`-torsor, `P ×^W V` is a `V`-torsor. -/
theorem existsUnique_vadd_induced {W V P : Type*} [AddCommGroup W] [AddCommGroup V]
    [AddTorsor W P] (j : W →+ V) (x y : Induced j P) : ∃! v : V, v +ᵥ x = y := by
  refine Quotient.ind (motive := fun x : Induced j P => ∃! v : V, v +ᵥ x = y)
    (fun ⟨p, v⟩ => ?_) x
  refine Quotient.ind (motive := fun y : Induced j P => ∃! u : V, u +ᵥ Induced.mk j p v = y)
    (fun ⟨p', v'⟩ => ?_) y
  have hpush : ∀ (w : W) (q : P),
      j ((w +ᵥ q) -ᵥ p) = AddMonoidHom.id V (j w) +ᵥ j (q -ᵥ p) := fun w q => by
    rw [vadd_vsub_assoc, map_add]
    rfl
  have hmk : Induced.mk j p' v' = Induced.mk j p (j (p' -ᵥ p) + v') := by
    rw [← induced_mk_vadd, vsub_vadd]
  refine ⟨j (p' -ᵥ p) + v' - v, ?_, fun u hu => ?_⟩
  · change Induced.mk j p (v + (j (p' -ᵥ p) + v' - v)) = Induced.mk j p' v'
    rw [hmk]
    congr 1
    abel
  · have := congrArg (Induced.operMap (AddMonoidHom.id V) (fun q => j (q -ᵥ p)) hpush) hu
    change (v + u) +ᵥ j (p -ᵥ p) = v' +ᵥ j (p' -ᵥ p) at this
    rw [vsub_self, map_zero, vadd_eq_add, vadd_eq_add, add_zero] at this
    rw [eq_sub_iff_add_eq, add_comm u v, this, add_comm]

section Twist

variable {W V P : Type*} [AddCommGroup W] [AddCommGroup V] [AddAction W P] (j : W →+ V)

/-- `P` as a right `Multiplicative W`-set, `p · w = w +ᵥ p`. -/
def twistRightAction : MulAction (Multiplicative W)ᵐᵒᵖ P where
  smul g p := Multiplicative.toAdd g.unop +ᵥ p
  one_smul p := zero_vadd W p
  mul_smul g g' p := by
    change Multiplicative.toAdd (g'.unop * g.unop) +ᵥ p =
      Multiplicative.toAdd g.unop +ᵥ Multiplicative.toAdd g'.unop +ᵥ p
    rw [toAdd_mul, add_comm, add_vadd]

/-- `V` as a left `Multiplicative W`-set through `j`, `w · v = j w + v`. -/
def twistLeftAction : MulAction (Multiplicative W) V where
  smul g v := j (Multiplicative.toAdd g) + v
  one_smul v := by
    change j (Multiplicative.toAdd 1) + v = v
    rw [toAdd_one, map_zero, zero_add]
  mul_smul g g' v := by
    change j (Multiplicative.toAdd (g * g')) + v = j (Multiplicative.toAdd g) +
      (j (Multiplicative.toAdd g') + v)
    rw [toAdd_mul, map_add, add_assoc]

/-- The library's contracted product `P ×^{Multiplicative W} V` (`MulAction.Twist`). -/
abbrev twistSetoidModel : Setoid (P × V) :=
  @MulAction.twistSetoid (Multiplicative W) _ P V twistRightAction (twistLeftAction j)

/-- Agreement (reuse of `MulAction.Twist`, `…Oper.FeiginFrenkel`): `P ×^W V` is
`MulAction.Twist (Multiplicative W) P V`, compatibly with `Induced.mk`. -/
theorem exists_induced_equiv_twist :
    ∃ e : Induced j P ≃ @MulAction.Twist (Multiplicative W) _ P V twistRightAction
        (twistLeftAction j),
      ∀ p v, e (Induced.mk j p v) = Quotient.mk (twistSetoidModel j) (p, v) := by
  refine ⟨Quotient.congr (Equiv.refl _) fun a b => ?_, fun _ _ => rfl⟩
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Multiplicative.ofAdd w, rfl, ?_⟩
    change b.2 = j w + (b.2 - j w)
    abel
  · rintro ⟨g, h1, h2⟩
    refine ⟨Multiplicative.toAdd g, Prod.ext h1 ?_⟩
    change b.2 = j (Multiplicative.toAdd g) + a.2 at h2
    change a.2 = b.2 - j (Multiplicative.toAdd g)
    rw [h2]
    abel

end Twist

/-- Degenerate: if `push` collapses `Op̄_𝔤(X)` to the point `0`, `Op_{𝔤,D}(X)` is the whole orbit
of `Γ(V_ω(D)) = ℤ` through it, all of `ℤ`. -/
theorem operImage_point :
    Induced.operImage (j := (0 : ℤ →+ ℤ)) (P := ℤ) (AddMonoidHom.id ℤ) (fun _ => (0 : ℤ))
      (fun _ _ => by simp) = Set.univ :=
  Set.eq_univ_of_forall fun y => ⟨Induced.mk (0 : ℤ →+ ℤ) (0 : ℤ) y, by
    show y +ᵥ (0 : ℤ) = y
    simp⟩

/-- Characterisation: `D ⊆ D'` (`V_ω(D) → V_ω(D')`, `e`) gives `Op_{𝔤,D}(X) ⊆ Op_{𝔤,D'}(X)`. -/
theorem operImage_mono {W V V₁ V' Y P : Type*} [AddCommGroup W] [AddCommGroup V] [AddCommGroup V₁]
    [AddAction W P] [AddGroup V'] [AddAction V' Y] (j : W →+ V) (e : V →+ V₁) (ρ : V₁ →+ V')
    (push : P → Y) (hpush : ∀ w p, push (w +ᵥ p) = (ρ.comp e) (j w) +ᵥ push p) :
    Induced.operImage (ρ.comp e) push hpush ⊆ Induced.operImage (j := e.comp j) ρ push hpush := by
  rintro _ ⟨x, rfl⟩
  refine Quotient.ind (motive := fun x : Induced j P => Induced.operMap (ρ.comp e) push hpush x ∈
    Induced.operImage (j := e.comp j) ρ push hpush) (fun a => ?_) x
  exact ⟨Induced.mk (e.comp j) a.1 (e a.2), rfl⟩

/-- Degenerate (exclusion): without opers (`P` empty), `Op_{𝔤,D}(X)` is empty. -/
theorem operImage_eq_empty {W V V' Y P : Type*} [AddCommGroup W] [AddCommGroup V]
    [AddAction W P] [IsEmpty P] [AddGroup V'] [AddAction V' Y] (j : W →+ V) (φ : V →+ V')
    (push : P → Y) (hpush : ∀ w p, push (w +ᵥ p) = φ (j w) +ᵥ push p) :
    Induced.operImage φ push hpush = ∅ := by
  have := isEmpty_induced (P := P) (V := V) j
  exact Set.range_eq_empty _

/-- On the trivial bundle `Z = R⟦t⟧`, the coordinate `t` restricts to `0` at the closed
point. -/
theorem closedPointRestriction_X :
    Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries ℚ) =
      (0 : closedPointRestriction ℚ (PowerSeries ℚ)) :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl))

/-- Non-degenerate: the restriction of the trivial bundle `R⟦t⟧` is not the zero ring. -/
theorem closedPointRestriction_one_ne_zero :
    (1 : closedPointRestriction ℚ (PowerSeries ℚ)) ≠ 0 := by
  intro h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk
    (Ideal.span {algebraMap (PowerSeries ℚ) (PowerSeries ℚ) PowerSeries.X}) (1 : PowerSeries ℚ) = 0
    from h)
  have hle : Ideal.span {algebraMap (PowerSeries ℚ) (PowerSeries ℚ) PowerSeries.X} ≤
      RingHom.ker (PowerSeries.constantCoeff (R := ℚ)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp
  simpa using hle hmem

/-- The trivial `G`-torsor `R⟦t⟧ ⊗ O(G)` over `Op_𝔤(D) × D̂`, `ρ = 1 ⊗ Δ`. -/
def trivialCoaction (k R H : Type) [CommRing k] [CommRing R] [Algebra k R] [CommRing H]
    [Bialgebra k H] :
    PowerSeries R ⊗[k] H →ₐ[PowerSeries R] (PowerSeries R ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k (PowerSeries R) (PowerSeries R) H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id (PowerSeries R) (PowerSeries R))
      (Bialgebra.comulAlgHom k H))

/-- Test (trivial torsor): the restriction of `R⟦t⟧ ⊗ O(G)` to the closed point carries the
coaction of `R ⊗ O(G)`: a group-like coordinate function `h` (`Δ h = h ⊗ h`) has
`[1 ⊗ h] ↦ [1 ⊗ h] ⊗ h`. -/
theorem closedPointCoaction_trivial {k R H : Type} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing H] [Bialgebra k H] (h : H) (hh : Coalgebra.comul (R := k) h = h ⊗ₜ h) :
    closedPointCoaction (trivialCoaction k R H)
        (Ideal.Quotient.mk (Ideal.span {algebraMap (PowerSeries R) (PowerSeries R ⊗[k] H)
          PowerSeries.X}) ((1 : PowerSeries R) ⊗ₜ[k] h)) =
      Ideal.Quotient.mk (Ideal.span {algebraMap (PowerSeries R) (PowerSeries R ⊗[k] H)
          PowerSeries.X}) ((1 : PowerSeries R) ⊗ₜ[k] h) ⊗ₜ[k] h := by
  change Algebra.TensorProduct.map (Ideal.Quotient.mkₐ (PowerSeries R) _) (AlgHom.id k H)
    (trivialCoaction k R H (1 ⊗ₜ h)) = _
  simp only [trivialCoaction, Bialgebra.comulAlgHom, AlgHom.comp_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.ofLinearMap_apply, hh]
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- Agreement: for the tautological horizontal section of `X × Spec C` (`h = id`), the image is
all of `C = ℚ[t]`. -/
theorem horizontalImage_id :
    DAlgCat.horizontalImage (c := lineCoord) (C := ℚ[X])
      ((DAlgCat.sectionsEquivHom _ _).symm (𝟙 (DAlgCat.curve lineCoord ℚ[X]))) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => Algebra.subset_adjoin
    ⟨lcoeff ℚ 0, ((1 : ℚ[X]) ⊗ₜ[ℚ] x : ℚ[X] ⊗[ℚ] ℚ[X]), ?_⟩
  show x = TensorProduct.lid ℚ ℚ[X] ((lcoeff ℚ 0).rTensor ℚ[X] ((1 : ℚ[X]) ⊗ₜ[ℚ] x))
  simp

/-- Degenerate: the constant section `X → X × Spec C` (through `ℚ → C`) has image `ℚ`, so
`N_Δ(G)` is a point. -/
theorem horizontalImage_const :
    DAlgCat.horizontalImage (c := lineCoord) (C := ℚ[X])
      ((DAlgCat.sectionsEquivHom _ _).symm
        (DAlgCat.curveMap (c := lineCoord) (Algebra.ofId ℚ ℚ[X]))) = ⊥ := by
  refine eq_bot_iff.mpr (Algebra.adjoin_le ?_)
  rintro _ ⟨l, z, rfl⟩
  have key : ∀ z : ℚ[X] ⊗[ℚ] ℚ, TensorProduct.lid ℚ ℚ[X] (l.rTensor ℚ[X]
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ[X]) (Algebra.ofId ℚ ℚ[X]) z)) ∈
      (⊥ : Subalgebra ℚ ℚ[X]) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, Algebra.ofId_apply]
      exact Subalgebra.smul_mem _ (Subalgebra.algebraMap_mem _ r) _
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact add_mem hx hy
  exact key z

end OperStackSanity
