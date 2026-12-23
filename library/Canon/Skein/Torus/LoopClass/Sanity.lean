import Canon.Skein.Torus.LoopClass
import Canon.Skein.Torus.LoopClass.Widening.CheckMathlibTie

/-!
# Tests for free homotopy of loops

A loop is a continuous map `ℝ → X` of period `1`, and `FreelyHomotopicLoops c c'` asks for a
homotopy from `c` to `c'` through loops, with no base point held fixed.

* The two ends of a free homotopy are loops, and a map is freely homotopic to itself exactly when
  it is a loop. Free homotopy is symmetric and transitive, and is kept by continuous maps.
* No base point is held fixed: a loop is freely homotopic to the same loop started at another of
  its points, and two constant loops are freely homotopic exactly when a path joins their points.
* In a normed space any two loops are freely homotopic; in a space with two points and the
  discrete topology the two constant loops are not.
* For maps of the circle, free homotopy of the loops `s ↦ f (e^{2πis})` is homotopy of the maps.
-/

namespace FreelyHomotopicLoopsSanity

open Set Function

variable {X : Type*} [TopologicalSpace X]

/-- The two ends of a free homotopy are loops: continuous maps of period `1`. -/
theorem continuous_and_periodic {c c' : ℝ → X} (h : FreelyHomotopicLoops c c') :
    (Continuous c ∧ Periodic c 1) ∧ Continuous c' ∧ Periodic c' 1 := by
  obtain ⟨F, hF, h0, h1, hp⟩ := h
  refine ⟨⟨?_, fun s => ?_⟩, ?_, fun s => ?_⟩
  · exact (hF.comp (continuous_const.prodMk continuous_id)).congr h0
  · rw [← h0, ← h0]
    exact hp 0 s
  · exact (hF.comp (continuous_const.prodMk continuous_id)).congr h1
  · rw [← h1, ← h1]
    exact hp 1 s

/-- A map is freely homotopic to itself exactly when it is a loop. -/
theorem freelyHomotopicLoops_self_iff {c : ℝ → X} :
    FreelyHomotopicLoops c c ↔ Continuous c ∧ Periodic c 1 :=
  ⟨fun h => (continuous_and_periodic h).1, fun h =>
    ⟨fun p => c p.2, h.1.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun _ => h.2⟩⟩

/-- The identity of the line is not a loop, so it is freely homotopic to nothing. -/
theorem not_freelyHomotopicLoops_id (c' : ℝ → ℝ) : ¬ FreelyHomotopicLoops id c' := fun h => by
  have h1 := (continuous_and_periodic h).1.2 0
  simp at h1

/-- Free homotopy is symmetric: run the homotopy backwards. -/
theorem symm {c c' : ℝ → X} (h : FreelyHomotopicLoops c c') : FreelyHomotopicLoops c' c := by
  obtain ⟨F, hF, h0, h1, hp⟩ := h
  refine ⟨fun p => F (1 - p.1, p.2), by fun_prop, fun s => ?_, fun s => ?_, fun t => hp (1 - t)⟩
  · simpa using h1 s
  · simpa using h0 s

/-- Free homotopy is transitive: run the two homotopies one after the other. -/
theorem trans {c c' c'' : ℝ → X} (h : FreelyHomotopicLoops c c')
    (h' : FreelyHomotopicLoops c' c'') : FreelyHomotopicLoops c c'' := by
  obtain ⟨F, hF, h0, h1, hp⟩ := h
  obtain ⟨G, hG, g0, g1, gp⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then F (2 * p.1, p.2) else G (2 * p.1 - 1, p.2), ?_,
    fun s => ?_, fun s => ?_, fun t s => ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const ?_
    rintro ⟨t, s⟩ (ht : t = 1 / 2)
    subst ht
    simp only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
    rw [h1, g0]
  · change (if (0 : ℝ) ≤ 1 / 2 then F (2 * 0, s) else G (2 * 0 - 1, s)) = c s
    rw [if_pos (by norm_num), mul_zero, h0]
  · change (if (1 : ℝ) ≤ 1 / 2 then F (2 * 1, s) else G (2 * 1 - 1, s)) = c'' s
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, g1]
  · change (if t ≤ 1 / 2 then F (2 * t, s + 1) else G (2 * t - 1, s + 1)) =
      if t ≤ 1 / 2 then F (2 * t, s) else G (2 * t - 1, s)
    by_cases ht : t ≤ 1 / 2
    · rw [if_pos ht, if_pos ht]
      exact hp (2 * t) s
    · rw [if_neg ht, if_neg ht]
      exact gp (2 * t - 1) s

/-- A continuous map carries freely homotopic loops to freely homotopic loops. -/
theorem comp {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {c c' : ℝ → X}
    (h : FreelyHomotopicLoops c c') : FreelyHomotopicLoops (f ∘ c) (f ∘ c') := by
  obtain ⟨F, hF, h0, h1, hp⟩ := h
  exact ⟨f ∘ F, hf.comp hF, fun s => congrArg f (h0 s), fun s => congrArg f (h1 s),
    fun t s => congrArg f (hp t s)⟩

/-- No base point is held fixed: a loop is freely homotopic to the same loop started at another
of its points. -/
theorem rotate {c : ℝ → X} (hc : Continuous c) (hp : Periodic c 1) (a : ℝ) :
    FreelyHomotopicLoops c fun s => c (s + a) := by
  refine ⟨fun p => c (p.2 + p.1 * a), by fun_prop, fun s => ?_, fun s => ?_, fun t s => ?_⟩
  · simp
  · simp
  · change c (s + 1 + t * a) = c (s + t * a)
    rw [add_right_comm]
    exact hp _

/-- Two constant loops are freely homotopic exactly when a path joins their points: the base
point runs along the path. -/
theorem const_iff_joined {x y : X} :
    FreelyHomotopicLoops (fun _ : ℝ => x) (fun _ => y) ↔ Joined x y := by
  constructor
  · rintro ⟨F, hF, h0, h1, -⟩
    exact ⟨⟨⟨fun t => F (t, 0), by fun_prop⟩, by simpa using h0 0, by simpa using h1 0⟩⟩
  · rintro ⟨γ⟩
    exact ⟨fun p => γ.extend p.1, γ.continuous_extend.comp continuous_fst,
      fun _ => γ.extend_zero, fun _ => γ.extend_one, fun _ _ => rfl⟩

/-- In a space with two points and the discrete topology, the two constant loops are not freely
homotopic. -/
theorem not_freelyHomotopicLoops_const_bool :
    ¬ FreelyHomotopicLoops (fun _ : ℝ => true) (fun _ => false) := fun h => by
  obtain ⟨γ⟩ := const_iff_joined.1 h
  have h2 : γ.extend 0 = γ.extend 1 :=
    (IsLocallyConstant.iff_continuous _).2 γ.continuous_extend |>.apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ _)
  rw [γ.extend_zero, γ.extend_one] at h2
  exact Bool.noConfusion h2

/-- In a normed space any two loops are freely homotopic, along the segments that join their
points. -/
theorem of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c c' : ℝ → E}
    (hc : Continuous c) (hp : Periodic c 1) (hc' : Continuous c') (hp' : Periodic c' 1) :
    FreelyHomotopicLoops c c' := by
  refine ⟨fun p => (1 - p.1) • c p.2 + p.1 • c' p.2, by fun_prop, fun s => ?_, fun s => ?_,
    fun t s => ?_⟩
  · simp
  · simp
  · change (1 - t) • c (s + 1) + t • c' (s + 1) = (1 - t) • c s + t • c' s
    rw [hp s, hp' s]

/-- The unit circle of the complex plane, run once, is freely homotopic to the constant loop at
the origin. -/
theorem circle_freelyHomotopicLoops_const :
    FreelyHomotopicLoops (fun s : ℝ => Complex.exp (2 * Real.pi * s * Complex.I))
      (fun _ => (0 : ℂ)) := by
  refine of_normedSpace (by fun_prop) (fun s => ?_) continuous_const fun _ => rfl
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, add_mul, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- For maps of the circle, the loops `s ↦ f (e^{2πis})` and `s ↦ g (e^{2πis})` are freely
homotopic exactly when `f` and `g` are homotopic maps. -/
theorem freelyHomotopicLoops_circle_iff_homotopic (f g : C(Circle, X)) :
    FreelyHomotopicLoops (fun s => f (Circle.exp (2 * Real.pi * s)))
      (fun s => g (Circle.exp (2 * Real.pi * s))) ↔ ContinuousMap.Homotopic f g :=
  LoopClass.Sanity.freelyHomotopicLoops_iff_homotopic f g

end FreelyHomotopicLoopsSanity
