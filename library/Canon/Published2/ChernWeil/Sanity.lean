/-
Tests for the Chern–Weil and the Chern–Simons form.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Links2.ChernWeil
import Canon.Lemmas.Links2.Gauge.ChernSimonsForm
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Published2.ChernWeil
import Mathlib.Analysis.Quaternion

/-!
# Tests for the Chern–Weil and the Chern–Simons form

* the Chern–Weil form is the exterior derivative of the Chern–Simons form;
* it is the Chern–Weil form of the Lie group of units of the algebra, for the invariant form
  `⟨a, b⟩ = τ (a b)`;
* for matrices the Chern–Simons form is the one whose integral is the Chern–Simons functional;
* on a three-manifold it is the Chern–Simons form of the coefficients in the generators of a Lie
  algebra of matrices;
* the values for a form with values in the quaternions.
-/

namespace Published2.ChernWeilTests

open ChernWeil Gauge.EnergyQuantization
open scoped ContDiff Manifold Matrix.Norms.L2Operator Quaternion

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Chern–Weil form of a smooth one-form on a normed space is the exterior derivative of the
Chern–Simons form. -/
theorem extDeriv_chernSimonsForm (τ : {τ : 𝔸 →L[ℝ] ℝ // ∀ a b, τ (a * b) = τ (b * a)})
    {A : E → E [⋀^Fin 1]→L[ℝ] 𝔸} (hA : ContDiff ℝ ∞ A) :
    Manifold.extDeriv 𝓘(ℝ, E) (chernSimonsForm 𝓘(ℝ, E) τ A) = chernWeilForm 𝓘(ℝ, E) τ A := by
  obtain ⟨τ, hτ⟩ := τ
  have hd : ∀ y, DifferentiableAt ℝ A y := fun y => hA.differentiable (by simp) y
  have hsm : Manifold.IsSmoothForm 𝓘(ℝ, E) A := (Manifold.isSmoothForm_self_iff A).2 hA
  let a : E → E → 𝔸 := fun u y => A y ![u]
  have ha : ∀ u, ContDiff ℝ ∞ (a u) := fun u => by
    exact (ContinuousAlternatingMap.apply ℝ E 𝔸 ![u]).contDiff.comp hA
  let D : E → E → E → 𝔸 := fun u w y => fderiv ℝ (a w) y u
  have hD : ∀ u w, ContDiff ℝ ∞ (D u w) := fun u w =>
    ((ha w).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let c : E → E → E → E → ℝ := fun p q r y =>
    τ (a p y * D q r y) + 2 / 3 * τ (a p y * a q y * a r y)
  let C : E → E [⋀^Fin 3]→L[ℝ] ℝ := chernSimonsForm 𝓘(ℝ, E) ⟨τ, hτ⟩ A
  have hCd : ContDiff ℝ ∞ C := by
    refine (Manifold.isSmoothForm_self_iff C).1
      (Manifold.IsSmoothForm.clm_comp (L := fun _ => τ) contMDiff_const ?_)
    exact (hsm.wedgeOne _ hsm.extDeriv).add ((hsm.wedgeOne _ (hsm.wedgeOne _ hsm)).const_smul _)
  have hCS : ∀ y (w : Fin 3 → E), C y w =
      c (w 0) (w 1) (w 2) y + c (w 1) (w 2) (w 0) y + c (w 2) (w 0) (w 1) y -
        c (w 1) (w 0) (w 2) y - c (w 0) (w 2) (w 1) y - c (w 2) (w 1) (w 0) y := by
    intro y w
    have hw : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
    have h1 := Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, E)) (.mul ℝ 𝔸) A
      (Manifold.extDeriv 𝓘(ℝ, E) A) y (w 0) (w 1) (w 2)
    rw [extDeriv_apply_pair (hd y), extDeriv_apply_pair (hd y), extDeriv_apply_pair (hd y)] at h1
    replace h1 : _ = a (w 0) y * (D (w 1) (w 2) y - D (w 2) (w 1) y) -
      a (w 1) y * (D (w 0) (w 2) y - D (w 2) (w 0) y) +
        a (w 2) y * (D (w 0) (w 1) y - D (w 1) (w 0) y) := h1
    have h2 : _ = a (w 0) y * (a (w 1) y * a (w 2) y - a (w 2) y * a (w 1) y) -
      a (w 1) y * (a (w 0) y * a (w 2) y - a (w 2) y * a (w 0) y) +
        a (w 2) y * (a (w 0) y * a (w 1) y - a (w 1) y * a (w 0) y) :=
      wedgeOne_wedgeOne_apply (I := 𝓘(ℝ, E)) A y (w 0) (w 1) (w 2)
    rw [hw]
    refine (congrArg τ (congrArg₂ (fun p q : 𝔸 => p + (2 / 3 : ℝ) • q) h1 h2)).trans ?_
    simp only [mul_sub, map_add, map_sub, map_smul, smul_eq_mul, ← mul_assoc, c, Matrix.cons_val]
    ring
  funext x
  refine ContinuousAlternatingMap.ext fun (v : Fin 4 → E) => ?_
  have hc : ∀ p q r, Differentiable ℝ (c p q r) := fun p q r => by
    have := (τ.contDiff.comp ((ha p).mul (hD q r))).add (contDiff_const (c := (2 / 3 : ℝ)).mul
      (τ.contDiff.comp (((ha p).mul (ha q)).mul (ha r))))
    exact this.differentiable (by simp)
  have hL : Manifold.extDeriv 𝓘(ℝ, E) C x v =
      alt4 fun i j k l => fderiv ℝ (c (v j) (v k) (v l)) x (v i) := by
    refine (congrArg (fun η : E [⋀^Fin 4]→L[ℝ] ℝ => η v)
      (congrFun (Manifold.extDeriv_self C) x)).trans ?_
    refine (extDeriv_apply (hCd.differentiable (by simp) x) _).trans ?_
    have h6 : ∀ p q r u, fderiv ℝ (fun y => c p q r y + c q r p y + c r p q y - c q p r y -
        c p r q y - c r q p y) x u = fderiv ℝ (c p q r) x u + fderiv ℝ (c q r p) x u +
          fderiv ℝ (c r p q) x u - fderiv ℝ (c q p r) x u - fderiv ℝ (c p r q) x u -
            fderiv ℝ (c r q p) x u := fun p q r u => by
      have hf := fun p q r => (hc p q r x).hasFDerivAt
      exact congrArg (fun L : E →L[ℝ] ℝ => L u) ((((((hf p q r).add (hf q r p)).add (hf r p q)).sub
        (hf q p r)).sub (hf p r q)).sub (hf r q p)).fderiv
    refine (Fin.sum_univ_four _).trans ?_
    simp only [hCS, h6, alt4, alt3]
    have e : ∀ (i : Fin 4) (j : Fin 3), i.removeNth v j = v (i.succAbove j) := fun _ _ => rfl
    simp only [e]
    have s00 : (0 : Fin 4).succAbove 0 = 1 := rfl
    have s01 : (0 : Fin 4).succAbove 1 = 2 := rfl
    have s02 : (0 : Fin 4).succAbove 2 = 3 := rfl
    have s10 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have s11 : (1 : Fin 4).succAbove 1 = 2 := rfl
    have s12 : (1 : Fin 4).succAbove 2 = 3 := rfl
    have s20 : (2 : Fin 4).succAbove 0 = 0 := rfl
    have s21 : (2 : Fin 4).succAbove 1 = 1 := rfl
    have s22 : (2 : Fin 4).succAbove 2 = 3 := rfl
    have s30 : (3 : Fin 4).succAbove 0 = 0 := rfl
    have s31 : (3 : Fin 4).succAbove 1 = 1 := rfl
    have s32 : (3 : Fin 4).succAbove 2 = 2 := rfl
    simp only [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32]
    norm_num
    ring
  have hF : ∀ u w : E, (Manifold.extDeriv 𝓘(ℝ, E) A + Manifold.wedgeOne 𝓘(ℝ, E) (.mul ℝ 𝔸) A A :
      E → E [⋀^Fin 2]→L[ℝ] 𝔸) x ![u, w] =
        D u w x - D w u x + (a u x * a w x - a w x * a u x) := fun u w =>
    congrArg₂ (· + ·) (extDeriv_apply_pair (hd x) u w)
      (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, E)) (.mul ℝ 𝔸) A A x u w)
  have hsymm : ∀ u q r, fderiv ℝ (D q r) x u = fderiv ℝ (D u r) x q := fun u q r => by
    have h1 : ∀ p u, fderiv ℝ (D p r) x u = fderiv ℝ (fderiv ℝ (a r)) x u p := fun p u => by
      have h2 : DifferentiableAt ℝ (fderiv ℝ (a r)) x :=
        ((ha r).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
      change fderiv ℝ (fun y => fderiv ℝ (a r) y p) x u = _
      rw [fderiv_clm_apply h2 (differentiableAt_const _)]
      simp
    rw [h1, h1]
    have h2 : ContDiffAt ℝ 2 (a r) x := ((ha r).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    exact h2.isSymmSndFDerivAt (by simp) u q
  have hder : ∀ u p q r, fderiv ℝ (c p q r) x u =
      τ (D u p x * D q r x) + τ (a p x * fderiv ℝ (D q r) x u) + 2 / 3 *
        (τ (D u p x * (a q x * a r x)) + τ (a p x * (D u q x * a r x)) +
          τ (a p x * (a q x * D u r x))) := fun u p q r => by
    have hda : ∀ p, DifferentiableAt ℝ (a p) x := fun p => (ha p).differentiable (by simp) x
    have hdD : DifferentiableAt ℝ (D q r) x := (hD q r).differentiable (by simp) x
    have h1 := (τ.hasFDerivAt.comp x ((hda p).hasFDerivAt.mul' hdD.hasFDerivAt)).add
      ((τ.hasFDerivAt.comp x (((hda p).hasFDerivAt.mul' (hda q).hasFDerivAt).mul'
        (hda r).hasFDerivAt)).const_mul (2 / 3))
    refine (congrArg (fun L : E →L[ℝ] ℝ => L u) h1.fderiv).trans ?_
    simp [D, mul_assoc]
    ring
  refine hL.trans ?_
  refine Eq.trans ?_ (map_wedgeAt_self τ _ v).symm
  simp only [hder]
  refine (alt4_deriv_csTerm τ hτ (fun i => a (v i) x) (fun i j => D (v i) (v j) x)
    (fun i k l => fderiv ℝ (D (v k) (v l)) x (v i)) fun i k l => hsymm _ _ _).trans ?_
  exact congrArg (1 / 4 * alt4 ·) (funext fun i => funext fun j => funext fun k => funext fun l =>
    congrArg τ (congrArg₂ (· * ·) (hF _ _).symm (hF _ _).symm))

end General

/-- The Chern–Weil form is the one of the Lie group of the units of the algebra. -/
theorem chernWeilForm_eq_lieGroup {E 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
    (pol : LieGroup.invariantForms 𝓘(ℝ, 𝔸) 𝔸ˣ 2)
    (τ : {τ : 𝔸 →L[ℝ] ℝ // ∀ a b, τ (a * b) = τ (b * a)})
    (h : ∀ a b : 𝔸, pol.1 ![a, b] = τ.1 (a * b)) (A : E → E →L[ℝ] 𝔸) (x : E) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, 𝔸) 𝓘(ℝ, E) pol A x =
      chernWeilForm 𝓘(ℝ, E) τ (fun y => .ofSubsingleton ℝ E 𝔸 0 (A y)) x := by
  obtain ⟨τ, hτ⟩ := τ
  let B : E → E [⋀^Fin 1]→L[ℝ] 𝔸 := fun y => .ofSubsingleton ℝ E 𝔸 0 (A y)
  let F : E [⋀^Fin 2]→L[ℝ] 𝔸 :=
    (Manifold.extDeriv 𝓘(ℝ, E) B + Manifold.wedgeOne 𝓘(ℝ, E) (.mul ℝ 𝔸) B B : E → _) x
  have hF : ∀ u w : E,
      @id 𝔸 (LieGroup.curvatureForm 𝓘(ℝ, 𝔸) 𝓘(ℝ, E) (G := 𝔸ˣ) A x u w) = F ![u, w] := by
    intro u w
    have h1 : LieGroup.formInChart 𝓘(ℝ, 𝔸) 𝓘(ℝ, E) (G := 𝔸ˣ) A x = B := by
      funext y
      refine congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 0)
        (ContinuousLinearMap.ext fun u => ?_)
      have e1 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (Set.range 𝓘(ℝ, E)) y =
          ContinuousLinearMap.id ℝ E := by
        simp only [mfld_simps, mfderivWithin_univ]
        exact mfderiv_id
      exact congrArg (fun L : E →L[ℝ] E => A y (L u)) e1
    refine (congrArg (fun a : 𝔸 => _ + a)
      (Units.lie_eq_mul_sub_mul (𝕜 := ℝ) (R := 𝔸) (A x u) (A x w))).trans ?_
    refine congrArg₂ (fun a b : 𝔸 => a + b) ?_
      (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, E)) (.mul ℝ 𝔸) B B x u w).symm
    refine Eq.trans ?_ (congrArg (fun η : E [⋀^Fin 2]→L[ℝ] 𝔸 => η ![u, w])
      (congrFun (Manifold.extDeriv_self B) x)).symm
    rw [h1]
    simp only [mfld_simps, extDerivWithin_univ]
    rfl
  refine ContinuousAlternatingMap.ext fun (v : Fin 4 → E) => ?_
  refine (LieGroup.chernWeilForm_apply_four pol A x v).trans ?_
  refine Eq.trans ?_ (map_wedgeAt_self τ F v).symm
  have hp : ∀ a b c d : E, pol.1 ![LieGroup.curvatureForm 𝓘(ℝ, 𝔸) 𝓘(ℝ, E) (G := 𝔸ˣ) A x a b,
      LieGroup.curvatureForm 𝓘(ℝ, 𝔸) 𝓘(ℝ, E) (G := 𝔸ˣ) A x c d] = τ (F ![a, b] * F ![c, d]) :=
    fun a b c d => (h _ _).trans (congrArg τ (congrArg₂ (· * ·) (hF a b) (hF c d)))
  have hs : ∀ u w, F ![w, u] = -F ![u, w] := fun u w => by
    have := F.toAlternatingMap.map_swap ![u, w] (i := 0) (j := 1) (by decide)
    rw [show (![u, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, u] from by
      funext i; fin_cases i <;> rfl] at this
    exact this
  rw [hp, hp, hp]
  simp only [alt4, alt3, hs (v 0) (v 1), hs (v 0) (v 2), hs (v 0) (v 3), hs (v 1) (v 2),
    hs (v 1) (v 3), hs (v 2) (v 3), neg_mul, mul_neg, map_neg, neg_neg]
  rw [hτ (F ![v 2, v 3]) (F ![v 0, v 1]), hτ (F ![v 1, v 3]) (F ![v 0, v 2]),
    hτ (F ![v 1, v 2]) (F ![v 0, v 3])]
  ring

/-- For matrices the Chern–Simons form is the one whose integral is the Chern–Simons functional. -/
theorem chernSimonsForm_eq_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (A : Gauge.Connection I M G) :
    chernSimonsForm I ⟨(Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap,
      Matrix.trace_mul_comm⟩ A.toFun = Gauge.chernSimons.form A :=
  rfl

section Quaternions

/-- For the one-form `re y • id` on the quaternions and the real part as the trace, the value of the
Chern–Weil form at `1` on the basis `1, i, j, k`. -/
theorem chernWeilForm_quaternion :
    chernWeilForm 𝓘(ℝ, ℍ[ℝ]) quaternionTrace
      (fun y : ℍ[ℝ] => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ])) 1
      (![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] : Fin 4 → ℍ[ℝ]) = -12 := by
  let A : ℍ[ℝ] → ℍ[ℝ] [⋀^Fin 1]→L[ℝ] ℍ[ℝ] :=
    fun y => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ])
  let F : ℍ[ℝ] [⋀^Fin 2]→L[ℝ] ℍ[ℝ] := (Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ]) A +
    Manifold.wedgeOne 𝓘(ℝ, ℍ[ℝ]) (.mul ℝ ℍ[ℝ]) A A : ℍ[ℝ] → ℍ[ℝ] [⋀^Fin 2]→L[ℝ] ℍ[ℝ]) 1
  have hA : ∀ u : ℍ[ℝ], A 1 ![u] = u := fun u => one_smul ℝ u
  have hF : ∀ u w : ℍ[ℝ], F ![u, w] = u.re • w - w.re • u + (u * w - w * u) := fun u w => by
    refine congrArg₂ (· + ·) (extDeriv_re_smul 1 u w)
      ((Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, ℍ[ℝ])) (.mul ℝ ℍ[ℝ]) A A (1 : ℍ[ℝ]) u w).trans ?_)
    exact congrArg₂ (fun a b : ℍ[ℝ] => a * b - b * a) (hA u) (hA w)
  have hτ : ∀ p q u w : ℍ[ℝ], innerSL ℝ (1 : ℍ[ℝ]) (F ![p, q] * F ![u, w]) =
      -((p.re * q.imI - q.re * p.imI + 2 * (p.imJ * q.imK - p.imK * q.imJ)) *
          (u.re * w.imI - w.re * u.imI + 2 * (u.imJ * w.imK - u.imK * w.imJ)) +
        (p.re * q.imJ - q.re * p.imJ + 2 * (p.imK * q.imI - p.imI * q.imK)) *
          (u.re * w.imJ - w.re * u.imJ + 2 * (u.imK * w.imI - u.imI * w.imK)) +
        (p.re * q.imK - q.re * p.imK + 2 * (p.imI * q.imJ - p.imJ * q.imI)) *
          (u.re * w.imK - w.re * u.imK + 2 * (u.imI * w.imJ - u.imJ * w.imI))) := fun p q u w => by
    rw [hF, hF]
    simp [Quaternion.inner_def]
    ring
  refine (map_wedgeAt_self (innerSL ℝ (1 : ℍ[ℝ])) F _).trans ?_
  refine (congrArg (1 / 4 * alt4 ·) (funext fun i => funext fun j => funext fun k => funext fun l =>
    hτ _ _ _ _)).trans ?_
  simp only [alt4, alt3, Matrix.cons_val]
  norm_num

/-- For the same one-form and trace, the value of the Chern–Simons form at `1` on `i, j, k`. -/
theorem chernSimonsForm_quaternion :
    chernSimonsForm 𝓘(ℝ, ℍ[ℝ]) quaternionTrace
      (fun y : ℍ[ℝ] => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ])) 1
      (![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] : Fin 3 → ℍ[ℝ]) = -4 := by
  let A : ℍ[ℝ] → ℍ[ℝ] [⋀^Fin 1]→L[ℝ] ℍ[ℝ] :=
    fun y => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ])
  have hA : ∀ u : ℍ[ℝ], A 1 ![u] = u := fun u => one_smul ℝ u
  have h : ∀ p q r : ℍ[ℝ],
      chernSimonsForm 𝓘(ℝ, ℍ[ℝ]) quaternionTrace A (1 : ℍ[ℝ]) ![p, q, r] =
        -4 * (p.imI * (q.imJ * r.imK - q.imK * r.imJ) - q.imI * (p.imJ * r.imK - p.imK * r.imJ) +
          r.imI * (p.imJ * q.imK - p.imK * q.imJ)) := fun p q r => by
    have h1 := Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, ℍ[ℝ])) (.mul ℝ ℍ[ℝ]) A
      (Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ]) A) (1 : ℍ[ℝ]) p q r
    rw [extDeriv_re_smul, extDeriv_re_smul, extDeriv_re_smul] at h1
    refine (congrArg₂ (fun a b : ℍ[ℝ] => innerSL ℝ (1 : ℍ[ℝ]) (a + (2 / 3 : ℝ) • b)) h1
      (wedgeOne_wedgeOne_apply (I := 𝓘(ℝ, ℍ[ℝ])) A (1 : ℍ[ℝ]) p q r)).trans ?_
    change inner ℝ (1 : ℍ[ℝ]) ((A 1 ![p] * (q.re • r - r.re • q) -
      A 1 ![q] * (p.re • r - r.re • p) + A 1 ![r] * (p.re • q - q.re • p)) + (2 / 3 : ℝ) •
        (A 1 ![p] * (A 1 ![q] * A 1 ![r] - A 1 ![r] * A 1 ![q]) -
          A 1 ![q] * (A 1 ![p] * A 1 ![r] - A 1 ![r] * A 1 ![p]) +
            A 1 ![r] * (A 1 ![p] * A 1 ![q] - A 1 ![q] * A 1 ![p]))) = _
    rw [hA, hA, hA, Quaternion.inner_def]
    simp
    ring
  refine (h _ _ _).trans ?_
  norm_num

end Quaternions

section Matrices

attribute [local instance] LieRing.ofAssociativeRing

/-- The Chern–Simons form of the trace of matrices is that of the coefficients of the gauge field,
for a Lie algebra that `ρ` realises by matrices. -/
theorem chernSimonsForm_coeff {𝔤 ι M : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    (tr : ChernSimons.GaugeTrace 𝔤 ι) (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ)
    (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace) {A : ChernSimons.GaugeField ι M}
    (hA : A.IsSmooth) {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : ∀ x u, η x ![u] = ∑ a, A.coeff x u a • ρ (tr.basis a)) (x : M)
    (u v z : TangentSpace (𝓡 3) x) :
    chernSimonsForm (𝓡 3) ⟨Links.Gauge.traceCLM n, Matrix.trace_mul_comm⟩ η x ![u, v, z] =
      ChernSimons.csForm tr A x u v z :=
  Links.Gauge.chernSimonsForm_eq_csForm tr ρ hρ hA hη x u v z

end Matrices

end Published2.ChernWeilTests
