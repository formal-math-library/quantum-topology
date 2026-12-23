/-
Tests for `Canon.Published2.ClosedCurve.Simple`.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Published2.ClosedCurve.Simple
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for parametrised simple closed curves

* A simple closed curve of period `T` is an injective continuous map of the circle `ℝ / Tℤ`.
* In a Hausdorff space the subsets `C` with `Surface.IsSimpleClosedCurve C` are the images of the
  simple closed curves.
* In the plane, with the period `2π`, the notion is `Diagram.IsSimpleClosedCurve`.
* The unit circle is simple.  The same circle run through twice, a constant map, the figure eight
  and the closed curves on a line are not.
-/

namespace Published2.ClosedCurve.SimpleSanity

open Published2.ClosedCurve Real Set

variable {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {T : ℝ}

/-- A simple closed curve is periodic. -/
theorem periodic (h : IsSimple γ T) : Function.Periodic γ T := fun t =>
  (h.eq_iff _ _).2 ⟨1, by simp⟩

/-- A simple closed curve passes through different points within one period. -/
theorem injOn_Ico (h : IsSimple γ T) (a : ℝ) : InjOn γ (Ico a (a + T)) := by
  intro s hs t ht hst
  obtain ⟨n, rfl⟩ := (h.eq_iff s t).1 hst
  have hT := h.period_pos
  have h₁ : n < 1 := by
    by_contra! hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hs.2, ht.1]
  have h₂ : -1 < n := by
    by_contra! hn
    have : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    nlinarith [hs.1, ht.2]
  obtain rfl : n = 0 := by omega
  simp

/-- A continuous periodic map is a simple closed curve when it passes through different points
within one period. -/
theorem isSimple_iff_injOn (hT : 0 < T) :
    IsSimple γ T ↔ Continuous γ ∧ Function.Periodic γ T ∧ InjOn γ (Ico 0 T) := by
  refine ⟨fun h => ⟨h.continuous, periodic h, by simpa using injOn_Ico h 0⟩, ?_⟩
  rintro ⟨hc, hp, hi⟩
  refine ⟨hT, hc, fun s t => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hT s 0
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    rw [zero_add] at hm hn
    have := hi hm hn (by rw [hp.zsmul m s, hp.zsmul n t, h])
    refine ⟨n - m, ?_⟩
    simp only [zsmul_eq_mul] at this
    push_cast
    linarith
  · rintro ⟨n, rfl⟩
    exact hp.int_mul n t

/-- The simple closed curves are the injective continuous maps of a circle. -/
theorem isSimple_iff_addCircle (hT : 0 < T) :
    IsSimple γ T ↔ ∃ f : AddCircle T → X, Continuous f ∧ Function.Injective f ∧ ∀ t, γ t = f t := by
  have key (s t : ℝ) : (s : AddCircle T) = t ↔ ∃ n : ℤ, s = t + n * T := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact exists_congr fun n => by
      rw [zsmul_eq_mul]
      constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨(periodic h).lift, continuous_coinduced_dom.2 h.continuous, fun a b => ?_, fun t => rfl⟩
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact fun hst => (key _ _).2 ((h.eq_iff _ _).1 hst)
  · rintro ⟨f, hf, hi, hγ⟩
    refine ⟨hT, ?_, fun s t => ?_⟩
    · rw [funext hγ]
      exact hf.comp continuous_quotient_mk'
    · rw [hγ, hγ, hi.eq_iff, key]

/-- In a Hausdorff space, a subset is a simple closed curve when it is the image of a parametrised
one. -/
theorem isSimpleClosedCurve_iff [T2Space X] {C : Set X} :
    Surface.IsSimpleClosedCurve C ↔ ∃ γ, IsSimple γ (2 * π) ∧ range γ = C := by
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨e ∘ Circle.exp, ⟨two_pi_pos, he.continuous.comp Circle.exp.continuous, fun s t => ?_⟩, ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, he.injective.eq_iff, Circle.exp_eq_exp]
    · rw [range_comp, Circle.exp_surjective.range_eq, image_univ]
  · rintro ⟨γ, h, rfl⟩
    have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
    obtain ⟨f, hf, hi, hγ⟩ := (isSimple_iff_addCircle two_pi_pos).1 h
    refine ⟨f ∘ AddCircle.homeomorphCircle'.symm, ?_, ?_⟩
    · exact (hf.isClosedEmbedding hi).isEmbedding.comp AddCircle.homeomorphCircle'.symm.isEmbedding
    · rw [EquivLike.range_comp, funext hγ]
      exact (QuotientAddGroup.mk_surjective.range_comp f).symm

/-- In the plane, with the period `2π`, this is the notion used for nested curves. -/
theorem isSimple_iff_diagram {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsSimple γ (2 * π) ↔ Diagram.IsSimpleClosedCurve γ :=
  isSimple_iff_injOn two_pi_pos

/-! ### Examples -/

/-- The unit circle is a simple closed curve. -/
theorem isSimple_exp : IsSimple (fun t => Circle.exp (2 * π * t)) 1 := by
  refine ⟨one_pos, by fun_prop, fun s t => ?_⟩
  rw [Circle.exp_eq_exp]
  refine exists_congr fun n => ?_
  have := pi_pos
  constructor
  · intro h
    have h' : 2 * π * s = 2 * π * (t + n * 1) := by linarith
    exact mul_left_cancel₀ (by positivity) h'
  · rintro rfl
    ring

/-- The unit circle run through twice is not simple. -/
theorem not_isSimple_twice : ¬ IsSimple (fun t => Circle.exp (2 * π * t)) 2 := by
  intro h
  obtain ⟨n, hn⟩ := (h.eq_iff 1 0).1 (by simp)
  have : (1 : ℤ) = n * 2 := by exact_mod_cast hn.trans (zero_add _)
  omega

/-- A constant map is not a simple closed curve. -/
theorem not_isSimple_const (x : X) : ¬ IsSimple (fun _ => x) T := by
  intro h
  have hT := h.period_pos
  have := injOn_Ico h 0 (show 0 ∈ Ico 0 (0 + T) by simpa) (show T / 2 ∈ Ico 0 (0 + T) by
    constructor <;> linarith) rfl
  linarith

/-- The figure eight is not simple. -/
theorem not_isSimple_eight : ¬ IsSimple (fun t => (sin t, sin (2 * t))) (2 * π) := by
  intro h
  have hπ := pi_pos
  have := injOn_Ico h 0 (show 0 ∈ Ico 0 (0 + 2 * π) by simpa) (show π ∈ Ico 0 (0 + 2 * π) by
    constructor <;> linarith) (by simp)
  linarith

/-- There is no simple closed curve on a line. -/
theorem not_isSimple_real (γ : ℝ → ℝ) : ¬ IsSimple γ T := by
  intro h
  have hT := h.period_pos
  -- the difference of two opposite points changes its sign within half a period
  have hc : ContinuousOn (fun t => γ (t + T / 2) - γ t) (Icc 0 (T / 2)) :=
    ((h.continuous.comp (continuous_add_const _)).sub h.continuous).continuousOn
  have hT' : γ T = γ 0 := by simpa using periodic h 0
  obtain ⟨t, ht, h₀⟩ : ∃ t ∈ Icc 0 (T / 2), γ (t + T / 2) - γ t = 0 := by
    obtain h₁ | h₁ := le_total (γ (T / 2)) (γ 0)
    · exact intermediate_value_Icc (by positivity) hc
        ⟨by simpa using h₁, by simpa [hT'] using h₁⟩
    · exact intermediate_value_Icc' (by positivity) hc
        ⟨by simpa [hT'] using h₁, by simpa using h₁⟩
  have := injOn_Ico h t (show t + T / 2 ∈ Ico t (t + T) by constructor <;> linarith)
    (show t ∈ Ico t (t + T) by constructor <;> linarith) (sub_eq_zero.1 h₀)
  linarith

end Published2.ClosedCurve.SimpleSanity
