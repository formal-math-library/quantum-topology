/-
Tests for multicurves.
-/
import Canon.Knot.Basic
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Published3.Surface.Multicurve

/-!
# Multicurves, tested

A multicurve is a family of closed curves of class `C^n` whose derivative vanishes nowhere and which
take no value twice.  The smooth multicurves are the parametrised links, and on a Riemann surface
those of class `C¹` are the library's families of closed curves.  Concentric circles form a
multicurve; two circles that touch, a circle run through twice and a curve with a cusp do not.
-/

namespace Published3.MulticurveSanity

open scoped Manifold ContDiff
open Function Set HeegaardFloer

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {n : ℕ∞ω} {d : ℕ} {γ : Fin d → Circle → M}

/-- Curves form a multicurve exactly when, as periodic curves of a real parameter, they are of class
`C^n` with a derivative that vanishes nowhere, and no two points of the circles have the same image.
-/
theorem isMulticurve_iff [IsManifold 𝓘(ℝ, E) n M] (hn : n ≠ 0) :
    IsMulticurve n 𝓘(ℝ, E) γ ↔
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n fun t : ℝ => γ k (Circle.exp t)) ∧
      (∀ k t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ k (Circle.exp t)) t ≠ 0) ∧
      Injective fun p : Fin d × Circle => γ p.1 p.2 := by
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨fun k => ((h k).comp_circleExp hn).1, fun k => ((h k).comp_circleExp hn).2.2.1,
      fun ⟨k, u⟩ ⟨l, v⟩ huv => ?_⟩
    obtain rfl : k = l := by_contra fun hkl =>
      Set.disjoint_left.1 (hd hkl) ⟨u, rfl⟩ ⟨v, huv.symm⟩
    exact congrArg (Prod.mk k) ((h k).isEmbedding.injective huv)
  · rintro ⟨hs, hv, hi⟩
    refine ⟨fun k => ?_, fun k l hkl => Set.disjoint_left.2 ?_⟩
    · have h := Manifold.isSmoothEmbedding_circleDescent hn (hs k)
        (Circle.periodic_exp.comp (γ k)) (hv k) fun s t hst => ?_
      · exact Manifold.circleDescent_comp_exp (γ k) ▸ h
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp
          (congrArg Prod.snd (hi (a₁ := (k, _)) (a₂ := (k, _)) hst))
        exact ⟨m, by linarith⟩
    · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact hkl (congrArg Prod.fst (hi (a₁ := (l, v)) (a₂ := (k, u)) hv)).symm

/-- The smooth multicurves are the parametrised links. -/
theorem isMulticurve_iff_exists_link [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsMulticurve ∞ 𝓘(ℝ, E) γ ↔
      ∃ L : Knot.Link 𝓘(ℝ, E) M d, ∀ k t, L k t = γ k (Circle.exp t) := by
  rw [isMulticurve_iff (by simp)]
  constructor
  · rintro ⟨hs, hv, hi⟩
    refine ⟨⟨fun k t => γ k (Circle.exp t), hs, fun k => Circle.periodic_exp.comp (γ k), hv,
      fun k l s t h => ?_⟩, fun _ _ => rfl⟩
    have h' := hi (a₁ := (k, _)) (a₂ := (l, _)) h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd h')
    exact ⟨congrArg Prod.fst h', m, by linarith⟩
  · rintro ⟨L, hL⟩
    have hf : ∀ k, (fun t : ℝ => γ k (Circle.exp t)) = L k := fun k => funext fun t => (hL k t).symm
    refine ⟨fun k => hf k ▸ L.contMDiff' k, fun k t => hf k ▸ L.mfderiv_ne_zero' k t, ?_⟩
    rintro ⟨k, u⟩ ⟨l, v⟩ h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    obtain ⟨rfl, m, hm⟩ := L.injective' k l s t ((hL k s).trans (Eq.trans h (hL l t).symm))
    exact congrArg (Prod.mk k) (Circle.exp_eq_exp.mpr ⟨m, by linarith⟩)

end Manifold

/-- On a Riemann surface the multicurves of class `C¹` are the library's families of closed curves.
-/
theorem isMulticurve_one_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {γ : Fin d → Circle → S} :
    IsMulticurve 1 𝓘(ℝ, ℂ) γ ↔ CurveFamily.IsCurveFamily γ := by
  have := SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by simp)
  rw [isMulticurve_iff one_ne_zero]
  constructor
  · rintro ⟨hs, hv, hi⟩
    refine ⟨fun k u v h => congrArg Prod.snd (hi (a₁ := (k, u)) (a₂ := (k, v)) h),
      fun k l hkl => Set.disjoint_left.2 ?_, hs, fun k u h => ?_⟩
    · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact hkl (congrArg Prod.fst (hi (a₁ := (l, v)) (a₂ := (k, u)) hv)).symm
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact hv k t (SmoothEmbedding.mfderiv_eq_zero_of_deriv_chartAt_eq_zero
        ((hs k t).mdifferentiableAt one_ne_zero) h)
  · rintro ⟨hi, hd, hs, hv⟩
    refine ⟨hs, fun k t h => hv k (Circle.exp t)
      (SmoothEmbedding.deriv_chartAt_eq_zero_of_mfderiv_eq_zero
        ((hs k t).mdifferentiableAt one_ne_zero) h), ?_⟩
    rintro ⟨k, u⟩ ⟨l, v⟩ huv
    obtain rfl : k = l := by_contra fun hkl =>
      Set.disjoint_left.1 (hd hkl) ⟨u, rfl⟩ ⟨v, huv.symm⟩
    exact congrArg (Prod.mk k) (hi k huv)

/-- The empty family of curves is a multicurve. -/
theorem isMulticurve_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω}
    (γ : Fin 0 → Circle → M) : IsMulticurve n I γ :=
  ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- Some of the curves of a multicurve, in any order, form a multicurve. -/
theorem isMulticurve_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω}
    {d e : ℕ} {γ : Fin d → Circle → M} (h : IsMulticurve n I γ) {σ : Fin e → Fin d}
    (hσ : Injective σ) : IsMulticurve n I (γ ∘ σ) :=
  ⟨fun k => h.1 (σ k), fun _ _ hkl => h.2 (hσ.ne hkl)⟩

/-- No curve occurs twice in a multicurve. -/
theorem not_isMulticurve_twice {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} (c : Circle → M) : ¬ IsMulticurve n I ![c, c] := fun h =>
  Set.disjoint_left.1 (h.2 (show (0 : Fin 2) ≠ 1 by decide)) ⟨1, rfl⟩ ⟨1, rfl⟩

/-- Example: the circles of radius `1, …, d` about the origin of the plane. -/
theorem isMulticurve_concentric (d : ℕ) :
    IsMulticurve ∞ 𝓘(ℝ, ℂ) fun (k : Fin d) (u : Circle) => ((k : ℕ) + 1 : ℂ) * u := by
  have hk : ∀ k : ℕ, ((k : ℂ) + 1) ≠ 0 := fun k => by exact_mod_cast k.succ_ne_zero
  have hd : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => ((k : ℂ) + 1) * (Circle.exp t : ℂ))
      (((k : ℂ) + 1) * (Circle.exp t * Complex.I)) t := fun k t => by
    simp only [Circle.coe_exp]
    simpa using (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul ((k : ℂ) + 1)
  refine (isMulticurve_iff (by simp)).2 ⟨fun k => contMDiff_iff_contDiff.2 ?_, fun k t h => ?_, ?_⟩
  · simp only [Circle.coe_exp]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  · rw [mfderiv_eq_fderiv] at h
    have h1 : deriv (fun t : ℝ => ((k : ℕ) + 1 : ℂ) * (Circle.exp t : ℂ)) t = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h
    rw [(hd k t).deriv] at h1
    exact mul_ne_zero (hk k) (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h1
  · rintro ⟨k, u⟩ ⟨l, v⟩ h
    have h' : ((k : ℕ) + 1 : ℂ) * u = ((l : ℕ) + 1 : ℂ) * v := h
    have hn := congrArg norm h'
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one] at hn
    obtain rfl : k = l := Fin.ext (by
      have : ‖((k : ℕ) + 1 : ℂ)‖ = (k : ℕ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
      have h2 : ‖((l : ℕ) + 1 : ℂ)‖ = (l : ℕ) + 1 := by exact_mod_cast Complex.norm_natCast (l + 1)
      rw [this, h2] at hn
      exact_mod_cast add_right_cancel hn)
    exact congrArg (Prod.mk k) (Circle.ext (mul_left_cancel₀ (hk k) h'))

/-- Non-example: two circles of radius `1` about `0` and `2`, which touch. -/
theorem not_isMulticurve_touching (n : ℕ∞ω) :
    ¬ IsMulticurve n 𝓘(ℝ, ℂ) fun (k : Fin 2) (u : Circle) => (2 * (k : ℕ) + u : ℂ) := fun h =>
  Set.disjoint_left.1 (h.2 (show (0 : Fin 2) ≠ 1 by decide))
    (show (1 : ℂ) ∈ _ from ⟨1, by simp⟩) ⟨Circle.exp Real.pi, by simp [Circle.coe_exp]; norm_num⟩

/-- Non-example: the unit circle run through twice. -/
theorem not_isMulticurve_sq (n : ℕ∞ω) :
    ¬ IsMulticurve n 𝓘(ℝ, ℂ) fun (_ : Fin 1) (u : Circle) => (u : ℂ) ^ 2 := fun h => by
  have h1 := (h.1 0).isEmbedding.injective (a₁ := 1) (a₂ := Circle.exp Real.pi)
    (by simp [Circle.coe_exp])
  have h2 := congrArg (fun u : Circle => (u : ℂ).re) h1
  simp [Circle.coe_exp] at h2
  norm_num at h2

/-- Non-example: the astroid, an injective smooth curve with four cusps. -/
theorem not_isMulticurve_astroid {n : ℕ∞ω} (hn : n ≠ 0) :
    ¬ IsMulticurve n 𝓘(ℝ, ℂ) fun (_ : Fin 1) (u : Circle) =>
      (⟨(u : ℂ).re ^ 3, (u : ℂ).im ^ 3⟩ : ℂ) := by
  intro h
  refine ((isMulticurve_iff hn).1 h).2.1 0 0 ?_
  have hd : HasDerivAt (fun t : ℝ => (⟨(Circle.exp t : ℂ).re ^ 3, (Circle.exp t : ℂ).im ^ 3⟩ : ℂ)) 0
      0 := by
    refine ((((Real.hasDerivAt_cos 0).pow 3).ofReal_comp.add
      (((Real.hasDerivAt_sin 0).pow 3).ofReal_comp.mul_const Complex.I)).congr_deriv
        (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    show (⟨(Circle.exp t : ℂ).re ^ 3, (Circle.exp t : ℂ).im ^ 3⟩ : ℂ) =
      ((Real.cos t ^ 3 : ℝ) : ℂ) + ((Real.sin t ^ 3 : ℝ) : ℂ) * Complex.I
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact Complex.mk_eq_add_mul_I _ _
  rw [mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext_ring ?_
  rw [fderiv_apply_one_eq_deriv, hd.deriv]
  rfl

end Published3.MulticurveSanity
