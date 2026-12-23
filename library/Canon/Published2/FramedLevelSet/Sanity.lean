import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.Published2.FramedLevelSet
import Canon.Published2.FramedLevelSet.NormalFrame.Sanity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for framed level sets

For a real function every homotopy of the normal vectors to a constant vector, through vectors that
do not vanish, gives a framing of the level set. An example is the right half of the unit circle,
for the equation `‖z‖ ^ 2 = 1`.

Two points of the line have one framing in the sense of the library. It is the framing of a level
set of a function that increases at both points, but not of one that increases at one point and
decreases at the other.
-/

namespace Published2.FramedLevelSet.Sanity

open HigherBord HigherTangle NormalFrameSanity

open scoped ContDiff

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f : V → Fin 1 → ℝ} {U : Set V}

/-- A homotopy of the normal vectors of a hypersurface to a constant vector gives a framing. -/
theorem exists_isLevelFraming (hf : ContDiff ℝ ∞ f) (hU : IsOpen U)
    (h : ∀ x ∈ {x | x ∈ U ∧ f x = 0}, Function.Surjective (fderiv ℝ f x))
    (w : C({x | x ∈ U ∧ f x = 0} × unitInterval, V)) (hw : ∀ p, w p ≠ 0)
    (h₀ : ∀ x, w (x, 0) = normalFrame f x (h x x.2) (Pi.single 0 1)) {b : V}
    (h₁ : ∀ x, w (x, 1) = b) :
    ∃ Φ : Framing (StableFraming.self V) 1 {x | x ∈ U ∧ f x = 0} (ℝ ∙ b), IsLevelFraming f U Φ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hl (x : V) (hx : x ∈ {x | x ∈ U ∧ f x = 0}) : IsLocalEquation {x | x ∈ U ∧ f x = 0} x f :=
    ⟨hf, h x hx, U, hU, hx.1, by ext y; simp; tauto⟩
  have hP (p : {x | x ∈ U ∧ f x = 0} × unitInterval) : (spanProj (w p)).range = ℝ ∙ w p := by
    rw [spanProj_eq, Submodule.range_starProjection]
  refine ⟨Framing.ofEuclidean (fun x hx => ⟨f, hl x hx⟩)
    (fun x t => ⟨spanProj (w (x, t)), ?_, ?_⟩) ?_ (fun x => ?_) fun x => ?_, hU, hf.contDiffOn,
    fun x => Iff.rfl, h, ⟨fun p _ => w p, by fun_prop⟩, fun x i => ?_, fun x y => ?_, fun x t => ?_⟩
  · rw [spanProj_eq]
    exact isStarProjection_starProjection
  · rw [spanProj_eq, Submodule.range_starProjection]
    exact finrank_span_singleton (hw _)
  · exact Continuous.subtype_mk (continuous_spanProj w.continuous hw) _
  · rw [tangentSpace_eq_ker (hl x x.2) x.2, ← span_normalFrame (h x x.2) (Pi.basisFun ℝ (Fin 1)),
      Set.range_unique]
    refine (hP _).trans ?_
    rw [h₀, Pi.basisFun_apply]
    rfl
  · rw [← h₁ x]
    exact hP _
  · rw [Subsingleton.elim i 0]
    exact h₀ x
  · exact funext fun _ => (h₁ x).trans (h₁ y).symm
  · refine (hP _).trans ?_
    exact congrArg (Submodule.span ℝ) Set.range_const.symm

end

/-- The right half of the unit circle is framed by its equation `‖z‖ ^ 2 = 1`. -/
theorem exists_isLevelFraming_halfCircle :
    ∃ Φ : Framing (StableFraming.self ℂ) 1 {z | z ∈ {z : ℂ | 0 < z.re} ∧ circleEq z = 0}
      (ℝ ∙ (1 : ℂ)), IsLevelFraming circleEq {z | 0 < z.re} Φ := by
  have hn (z : ℂ) (hz : circleEq z = 0) : ‖z‖ ^ 2 = 1 := sub_eq_zero.1 (congrFun hz 0)
  have hd (z : ℂ) (hz : circleEq z = 0) : fderiv ℝ circleEq z ((2 : ℝ)⁻¹ • z) = Pi.single 0 1 := by
    rw [fderiv_circleEq_apply, inner_smul_right, real_inner_self_eq_norm_sq, hn z hz]
    ext i
    simp [Subsingleton.elim i 0]
  have hs (z : ℂ) (hz : z ∈ {z | z ∈ {z : ℂ | 0 < z.re} ∧ circleEq z = 0}) :
      Function.Surjective (fderiv ℝ circleEq z) := fun y => ⟨y 0 • (2 : ℝ)⁻¹ • z, by
    rw [map_smul, hd z hz.2]
    ext i
    simp [Subsingleton.elim i 0]⟩
  refine exists_isLevelFraming contDiff_circleEq
    (isOpen_lt continuous_const Complex.continuous_re) hs
    ⟨fun p => (1 - (p.2 : ℝ)) • (2 : ℝ)⁻¹ • (p.1 : ℂ) + (p.2 : ℝ) • 1, by fun_prop⟩ (fun p => ?_)
    (fun z => ?_) fun z => ?_
  · have h₁ : 0 < (p.1 : ℂ).re := p.1.2.1
    have h₂ : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.2 p.2.2.2
    refine fun h => (?_ : (0 : ℝ) < _).ne' (congrArg Complex.re h)
    rcases p.2.2.1.eq_or_lt with h₃ | h₃
    · simpa [← h₃] using h₁
    · have h₄ : 0 ≤ (1 - (p.2 : ℝ)) * (2⁻¹ * (p.1 : ℂ).re) := by positivity
      simp
      linarith
  · have hz : (2 : ℝ)⁻¹ • (z : ℂ) ∈ (fderiv ℝ circleEq z).kerᗮ := fun v hv => by
      have h₁ : 2 * inner ℝ (z : ℂ) v = 0 := by
        have h₂ : fderiv ℝ circleEq z v = 0 := hv
        rw [fderiv_circleEq_apply] at h₂
        exact congrFun h₂ 0
      rw [inner_smul_right, real_inner_comm]
      linarith
    rw [← hd z z.2.2, normalFrame_fderiv _ hz]
    simp
  · simp

/-- If a pair of points of the line is framed by a function, then the derivatives of the function at
the two points have the same sign. -/
theorem fderiv_mul_fderiv_pos {P₀ : Submodule ℝ ℝ}
    {Φ : Framing (StableFraming.self ℝ) 1 {x : ℝ | x ^ 2 = 1} P₀} {f : ℝ → Fin 1 → ℝ} {U : Set ℝ}
    (h : IsLevelFraming f U Φ) : 0 < fderiv ℝ f 1 1 0 * fderiv ℝ f (-1) 1 0 := by
  obtain ⟨w, h₀, h₁, h₂⟩ := h.exists_homotopy
  let a : {x : ℝ | x ^ 2 = 1} := ⟨1, one_pow 2⟩
  let b : {x : ℝ | x ^ 2 = 1} := ⟨-1, neg_one_sq⟩
  have hw (x) (t) : w (x, t) 0 ≠ 0 := by
    intro h₃
    have h₄ := h₂ x t
    rw [Set.range_unique, Fin.default_eq_zero, h₃, Submodule.span_zero_singleton] at h₄
    have h₅ : Module.finrank ℝ (Φ.toFun x t).toSubmodule = 1 := (Φ.toFun x t).2.2
    rw [h₄, finrank_bot] at h₅
    exact zero_ne_one h₅
  have hd (x : {x : ℝ | x ^ 2 = 1}) : fderiv ℝ f x 1 0 * w (x, 0) 0 = 1 := by
    have h₃ := congrFun (fderiv_normalFrame (h.surjective x x.2) (Pi.single 0 1)) 0
    rw [← h₀, Pi.single_eq_same] at h₃
    have h₄ : fderiv ℝ f x (w (x, 0) 0) = w (x, 0) 0 • fderiv ℝ f x 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h₄, Pi.smul_apply, smul_eq_mul, mul_comm] at h₃
    exact h₃
  have hp : 0 < w (a, 0) 0 * w (b, 0) 0 := by
    by_contra h₃
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun t : unitInterval => w (a, t) 0 * w (b, t) 0) (by fun_prop) ⟨0, not_lt.1 h₃⟩
      ⟨1, by rw [h₁ a b]; exact mul_self_nonneg _⟩
    exact mul_ne_zero (hw a t) (hw b t) ht
  refine pos_of_mul_pos_left (b := w (a, 0) 0 * w (b, 0) 0) ?_ hp.le
  rw [mul_mul_mul_comm, hd a, hd b, mul_one]
  exact one_pos

/-- The function `x ^ 2 - 1` increases at one of the two points and decreases at the other, so it
does not frame the pair. -/
theorem not_isLevelFraming_sq {P₀ : Submodule ℝ ℝ}
    (Φ : Framing (StableFraming.self ℝ) 1 {x : ℝ | x ^ 2 = 1} P₀) :
    ¬ IsLevelFraming (fun (x : ℝ) (_ : Fin 1) => x ^ 2 - 1) Set.univ Φ := by
  intro h
  have h₁ := fderiv_mul_fderiv_pos h
  rw [fderiv_fin_one ((hasDerivAt_pow 2 _).sub_const 1),
    fderiv_fin_one ((hasDerivAt_pow 2 _).sub_const 1)] at h₁
  norm_num at h₁

/-- A function on the line that frames a set of points is smooth near them. -/
theorem contDiffAt {M₀ : Set ℝ} {P₀ : Submodule ℝ ℝ}
    {Φ : Framing (StableFraming.self ℝ) 1 M₀ P₀} {f : ℝ → Fin 1 → ℝ} {U : Set ℝ}
    (h : IsLevelFraming f U Φ) {x : ℝ} (hx : x ∈ M₀) : ContDiffAt ℝ ∞ f x :=
  h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ((h.mem_iff x).1 hx).1)

/-- The function `x ^ 3 - x` away from `0` increases at both points, and it frames the pair. -/
theorem isLevelFraming_cube {P₀ : Submodule ℝ ℝ}
    (Φ : Framing (StableFraming.self ℝ) 1 {x : ℝ | x ^ 2 = 1} P₀) :
    IsLevelFraming (fun (x : ℝ) (_ : Fin 1) => x ^ 3 - x) {0}ᶜ Φ := by
  have hd (x : ℝ) (hx : x ^ 2 = 1) : HasDerivAt (fun x => x ^ 3 - x) 2 x :=
    ((hasDerivAt_pow 3 x).sub (hasDerivAt_id x)).congr_deriv (by norm_num [hx])
  refine ⟨isOpen_compl_singleton, (contDiff_pi.2 fun _ => by fun_prop).contDiffOn, fun x => ?_,
    fun x hx => surjective_fderiv_fin_one (hd x hx) two_ne_zero,
    ContinuousMap.const _ fun _ => 2⁻¹,
    fun x i => (normalFrame_fin_one (hd x x.2) two_ne_zero _ i).symm,
    fun x y => rfl, fun x t => ?_⟩
  · rw [Set.mem_ofPred_eq, funext_iff]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Pi.zero_apply, forall_const]
    constructor
    · intro h
      exact ⟨by rintro rfl; norm_num at h, by linear_combination x * h⟩
    · rintro ⟨h, h'⟩
      exact mul_left_cancel₀ h (by linear_combination h')
  · refine (Submodule.eq_top_of_finrank_eq ?_).trans (Submodule.eq_top_of_finrank_eq ?_).symm
    · exact (Φ.toFun x t).2.2.trans (Module.finrank_self ℝ).symm
    · rw [Set.range_unique, finrank_span_singleton, Module.finrank_self]
      exact inv_ne_zero two_ne_zero

/-- On the whole line the function `x ^ 3 - x` has a third zero, so it does not frame the pair. -/
theorem not_isLevelFraming_cube {P₀ : Submodule ℝ ℝ}
    (Φ : Framing (StableFraming.self ℝ) 1 {x : ℝ | x ^ 2 = 1} P₀) :
    ¬ IsLevelFraming (fun (x : ℝ) (_ : Fin 1) => x ^ 3 - x) Set.univ Φ := by
  intro h
  have h₁ := (h.mem_iff 0).2 ⟨trivial, by simp [funext_iff]⟩
  norm_num at h₁

end Published2.FramedLevelSet.Sanity
