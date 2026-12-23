import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The slope of the height along a parameter of a curve

The slope of a vector is its last coordinate over the length of the others.  Along a parameter of a
curve it is the derivative of the height in the horizontal length, up to the sense of the
parameter: another parameter changes the sign of the slope by that of the change, so the sign of
its derivative and, where this vanishes, the sign of the second derivative times the velocity do
not depend on the parameter.

## Main definitions

* `TangleGeneral.Generation.horizontalCoords u`: the first coordinates.
* `TangleGeneral.Generation.vectorSlope u`, `pathSlope c`: the slopes.

## Main results

* `TangleGeneral.Generation.pathSlope_data_of_comp`: a change of parameter.
* `TangleGeneral.Generation.exists_lineChart`: families of curves as families of parameters.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The coordinates before the last. -/
def horizontalCoords (u : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun i ↦ u i.castSucc

/-- The last coordinate over the length of the others. -/
def vectorSlope (u : Fin (k + 1) → ℝ) : ℝ :=
  u (Fin.last k) / √(horizontalCoords u ⬝ᵥ horizontalCoords u)

/-- The slope along a parameter. -/
def pathSlope (c : ℝ → Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  vectorSlope (deriv c t)

/-- The square of a nonzero horizontal part is positive. -/
theorem horizontalCoords_sq_pos {u : Fin (k + 1) → ℝ} (h : horizontalCoords u ≠ 0) :
    0 < horizontalCoords u ⬝ᵥ horizontalCoords u :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (horizontalCoords u i))
    fun e ↦ h (dotProduct_self_eq_zero.1 e.symm)

/-- The slope of a multiple takes its sign. -/
theorem vectorSlope_smul (a : ℝ) (u : Fin (k + 1) → ℝ) :
    vectorSlope (a • u) = a / |a| * vectorSlope u := by
  have h : horizontalCoords (a • u) = a • horizontalCoords u := rfl
  rw [vectorSlope, vectorSlope, h, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg a),
    Real.sqrt_mul_self_eq_abs, mul_div_mul_comm]

/-- The vectors with nonzero horizontal part form an open set. -/
theorem isOpen_horizontalCoords_ne_zero :
    IsOpen {u : Fin (k + 1) → ℝ | horizontalCoords u ≠ 0} :=
  isOpen_ne_fun (continuous_pi fun _ ↦ continuous_apply _) continuous_const

/-- The slope is smooth where the horizontal part does not vanish. -/
theorem contDiffOn_vectorSlope :
    ContDiffOn ℝ ∞ (vectorSlope (k := k)) {u | horizontalCoords u ≠ 0} := by
  intro u hu
  have hsq : ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ ↦ horizontalCoords u ⬝ᵥ horizontalCoords u := by
    unfold horizontalCoords dotProduct
    fun_prop
  exact ((contDiff_apply ℝ ℝ (Fin.last k)).contDiffAt.div
    (hsq.contDiffAt.sqrt (horizontalCoords_sq_pos hu).ne')
    (Real.sqrt_pos.2 (horizontalCoords_sq_pos hu)).ne').contDiffWithinAt

/-- The slope of a smooth parameter is smooth where it moves horizontally. -/
theorem contDiffAt_pathSlope {c : ℝ → Fin (k + 1) → ℝ} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t)
    (h : horizontalCoords (deriv c t) ≠ 0) : ContDiffAt ℝ ∞ (pathSlope c) t :=
  (contDiffOn_vectorSlope.contDiffAt (isOpen_horizontalCoords_ne_zero.mem_nhds h)).comp t
    (hc.derivWithin (m := ∞) le_rfl)

/-- **A change of parameter**: the slope takes the sign of the change, its derivative the
absolute value, and where this vanishes the second derivative the change times it. -/
theorem pathSlope_data_of_comp {G c : ℝ → Fin (k + 1) → ℝ} {α : ℝ → ℝ} {a : ℝ}
    (hG : ContDiffAt ℝ ∞ G a) (hh : horizontalCoords (deriv G a) ≠ 0) (hα : ContDiffAt ℝ ∞ α 0)
    (hα0 : α 0 = a) (hα1 : deriv α 0 ≠ 0) (he : c =ᶠ[𝓝 0] G ∘ α) :
    deriv c 0 = deriv α 0 • deriv G a ∧
      pathSlope c 0 = deriv α 0 / |deriv α 0| * pathSlope G a ∧
      deriv (pathSlope c) 0 = |deriv α 0| * deriv (pathSlope G) a ∧
      (deriv (pathSlope G) a = 0 → deriv (deriv (pathSlope c)) 0 =
        |deriv α 0| * deriv α 0 * deriv (deriv (pathSlope G)) a) := by
  subst hα0
  set d := deriv α 0
  set σ := d / |d|
  have hGa : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 G (α t) :=
    hα.continuousAt.eventually ((hG.of_le (mod_cast le_top)).eventually (by simp))
  have hαa : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ α t :=
    ((hα.of_le (m := 1) (mod_cast le_top)).eventually (by simp)).mono fun t h ↦
      h.differentiableAt (by simp)
  have hsgn : ∀ᶠ t in 𝓝 (0 : ℝ), deriv α t / |deriv α t| = σ := by
    have hcont : ContinuousAt (fun t ↦ d * deriv α t) 0 :=
      continuousAt_const.mul (hα.derivWithin (m := ∞) le_rfl).continuousAt
    refine (hcont.eventually_const_lt (mul_self_pos.2 hα1)).mono fun t ht ↦ ?_
    change _ = d / |d|
    rcases hα1.lt_or_gt with h | h
    · rw [abs_of_neg (neg_of_mul_pos_right ht h.le), abs_of_neg h, div_neg, div_neg,
        div_self (neg_of_mul_pos_right ht h.le).ne, div_self h.ne]
    · rw [abs_of_pos (pos_of_mul_pos_right ht h.le), abs_of_pos h,
        div_self (pos_of_mul_pos_right ht h.le).ne', div_self h.ne']
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), deriv c t = deriv α t • deriv G (α t) := by
    filter_upwards [he.eventuallyEq_nhds, hGa, hαa] with t ht hG' hα'
    rw [ht.deriv_eq]
    exact ((hG'.differentiableAt (by simp)).hasDerivAt.scomp t hα'.hasDerivAt).deriv
  have hs : pathSlope c =ᶠ[𝓝 0] fun t ↦ σ * pathSlope G (α t) := by
    filter_upwards [hv, hsgn] with t ht ht'
    rw [pathSlope, ht, vectorSlope_smul, ht', pathSlope]
  have hS := contDiffAt_pathSlope hG hh
  have hd₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ σ * pathSlope G (α t))
      (σ * (deriv (pathSlope G) (α t) * deriv α t)) t := by
    filter_upwards [hαa, hα.continuousAt.eventually
      ((hS.of_le (m := 1) (mod_cast le_top)).eventually (by simp))] with t h₁ h₂
    exact ((h₂.differentiableAt (by simp)).hasDerivAt.comp t h₁.hasDerivAt).const_mul σ
  have hd : deriv (pathSlope c) =ᶠ[𝓝 0] fun t ↦ σ * (deriv (pathSlope G) (α t) * deriv α t) :=
    hs.eventuallyEq_nhds.and hd₁ |>.mono fun t ht ↦ by rw [ht.1.deriv_eq, ht.2.deriv]
  have hσd : σ * d = |d| := by
    rw [div_mul_eq_mul_div, ← abs_mul_abs_self d, mul_div_assoc,
      div_self (abs_ne_zero.2 hα1), mul_one]
  refine ⟨hv.self_of_nhds, hs.self_of_nhds, ?_, fun h0 ↦ ?_⟩
  · rw [hd.self_of_nhds, ← hσd]
    ring
  · have h₂ : HasDerivAt (fun t ↦ σ * (deriv (pathSlope G) (α t) * deriv α t))
        (σ * (deriv (deriv (pathSlope G)) (α 0) * d * d +
          deriv (pathSlope G) (α 0) * deriv (deriv α) 0)) 0 :=
      (((((hS.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt.comp 0
        (hα.differentiableAt (by simp)).hasDerivAt)).mul
          ((hα.derivWithin (m := ∞) le_rfl).differentiableAt (by simp)).hasDerivAt).const_mul σ
    rw [hd.deriv_eq, h₂.deriv, h0, ← hσd]
    ring

section Chart

variable {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- **A family of curves as a family of parameters**: near a point the members are the values of
one parameter smooth along fibres, with a continuous inverse, and every parameter of a member
there factors through it. -/
theorem exists_lineChart (hS : IsFibrewiseSubmanifold 1 S) {p₀ : (Fin (k + 1) → ℝ) × P}
    (hp₀ : p₀ ∈ S) :
    ∃ (O : Set (ℝ × P)) (W : Set ((Fin (k + 1) → ℝ) × P)) (g : ℝ × P → Fin (k + 1) → ℝ)
      (τ : (Fin (k + 1) → ℝ) → ℝ),
      IsOpen O ∧ IsOpen W ∧ p₀ ∈ W ∧ IsSmoothAlongFibres g O ∧ Continuous τ ∧
      (∀ q ∈ O, (g q, q.2) ∈ S ∧ fibreDeriv g q 1 ≠ 0) ∧
      (∀ p ∈ W, p ∈ S → (τ p.1, p.2) ∈ O ∧ g (τ p.1, p.2) = p.1) ∧
      ∀ p ∈ W, p ∈ S → ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = p.1 →
        deriv c 0 ≠ 0 → (∀ᶠ t in 𝓝 0, (c t, p.2) ∈ S) →
          ContDiffAt ℝ ∞ (fun t ↦ τ (c t)) 0 ∧ deriv (fun t ↦ τ (c t)) 0 ≠ 0 ∧
            c =ᶠ[𝓝 0] (fun a ↦ g (a, p.2)) ∘ fun t ↦ τ (c t) := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p₀.2) ∈ S} p₀.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin (k + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ := hS.exists_graph hp₀ rfl π hπ
  obtain ⟨d, hd0, hd⟩ :=
    (finrank_eq_one_iff' (K := ℝ)).1 (hS.finrank_span_tangentConeAt hp₀ : Module.finrank ℝ T = 1)
  choose φ hφ using hd
  let φL : T →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := φ
      map_add' := fun y z ↦ smul_left_injective ℝ hd0 <| by simp [add_smul, hφ]
      map_smul' := fun a y ↦ smul_left_injective ℝ hd0 <| by simp [mul_smul, hφ] }
  have hφd : ∀ a : ℝ, φL (a • d) = a := fun a ↦ smul_left_injective ℝ hd0 (hφ _)
  let L : ℝ →L[ℝ] T := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) d
  have hLφ : ∀ y : T, L (φL y) = y := fun y ↦ hφ y
  have hO' : IsOpen {q : ℝ × P | (L q.1, q.2) ∈ O} := hO.preimage (by fun_prop)
  have hg := hsec.comp_right hO L
  refine ⟨{q | (L q.1, q.2) ∈ O}, W, fun q ↦ sec (L q.1, q.2), fun y ↦ φL (π y), hO', hW, hpW,
    hg, φL.continuous.comp π.continuous, fun q hq ↦ ⟨(hval _ hq).1, fun h0 ↦ ?_⟩, ?_, ?_⟩
  · have h := (π.hasFDerivAt.comp q.1 (hg.hasFDerivAt hq)).congr_of_eventuallyEq
      ((eventually_of_mem ((hO'.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun a ha ↦ (hval (L a, q.2) ha).2.symm) : (fun a ↦ L a) =ᶠ[𝓝 q.1] _)
    have e := DFunLike.congr_fun (h.unique L.hasFDerivAt) 1
    simp only [ContinuousLinearMap.comp_apply] at e
    rw [h0, map_zero] at e
    exact hd0 (by simpa [L] using e.symm)
  · intro p hpW hpS
    obtain ⟨h, h'⟩ := huniq p hpW hpS
    exact ⟨show (L (φL (π p.1)), p.2) ∈ O by rwa [hLφ],
      show sec (L (φL (π p.1)), p.2) = p.1 by rwa [hLφ]⟩
  · intro p hpW hpS c hc hc0 hd hA
    have hα : ContDiffAt ℝ ∞ (fun t ↦ φL (π (c t))) 0 :=
      φL.contDiff.contDiffAt.comp (0 : ℝ) (π.contDiff.contDiffAt.comp (0 : ℝ) hc)
    have he : c =ᶠ[𝓝 0] (fun a ↦ sec (L a, p.2)) ∘ fun t ↦ φL (π (c t)) := by
      filter_upwards [hA, (hc.continuousAt.prodMk continuousAt_const).eventually (hW.mem_nhds
        (show (c 0, p.2) ∈ W by rw [hc0]; exact hpW))] with t ht htW
      change c t = sec (L (φL (π (c t))), p.2)
      rw [hLφ]
      exact (huniq (c t, p.2) htW ht).2.symm
    refine ⟨hα, fun h1 ↦ hd ?_, he⟩
    have hmem : (φL (π (c 0)), p.2) ∈ {q : ℝ × P | (L q.1, q.2) ∈ O} := by
      change (L (φL (π (c 0))), p.2) ∈ O
      rw [hLφ, hc0]
      exact (huniq p hpW hpS).1
    rw [he.deriv_eq, (((hg.1 _ hmem).differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
      (hα.differentiableAt (by simp)).hasDerivAt rfl).deriv, h1, zero_smul]

end Chart

end TangleGeneral.Generation
