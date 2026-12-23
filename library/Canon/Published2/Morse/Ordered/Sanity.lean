/-
Tests for ordered Morse functions and separating levels.
-/
import Canon.Published2.Morse.Ordered
import Canon.Published2.Morse.GradientLike
import Canon.Lemmas.Links2.MorseOnLine
import Canon.Manifold.Morse.Sanity
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Tests for ordered Morse functions

* A self-indexing Morse function is ordered, and every level strictly between `k` and `k + 1`
  separates its critical points at the index `k`.
* On a closed manifold a Morse function is ordered exactly when there is a separating level at every
  index.
* Turned upside down, a separating level at the index `k` of a manifold of dimension `n` is one at
  the index `n - 1 - k`.
* On the line `3t⁴ - 4t³ - 12t²` is ordered, and the levels between its higher minimum and its
  maximum separate the two minima from the maximum.
* On the line the Morse function `t / 2 + sin t` has minima above some maxima and is not ordered;
  `t³` is not ordered because its critical point is degenerate.
-/

namespace Published2.Morse.OrderedSanity

open scoped Manifold ContDiff
open Manifold

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {k : ℕ} {a : ℝ}

/-- Property. A self-indexing Morse function is ordered. -/
theorem isOrdered_of_isSelfIndexing (h : IsSelfIndexing I f) : IsOrdered I f := by
  refine ⟨h.contMDiff, h.nondegenerate, fun p q hp hq hpq => ?_⟩
  rw [h.apply_eq p hp, h.apply_eq q hq]
  exact_mod_cast hpq

/-- Property. A level strictly between `k` and `k + 1` of a self-indexing Morse function separates
the critical points at the index `k`. -/
theorem isSeparatingLevel_of_isSelfIndexing (h : IsSelfIndexing I f) (ha : (k : ℝ) < a)
    (ha' : a < k + 1) : IsSeparatingLevel I f k a := by
  refine ⟨h.contMDiff, h.nondegenerate, fun p hp hk => ?_, fun p hp hk => ?_⟩
  · rw [h.apply_eq p hp]
    exact lt_of_le_of_lt (by exact_mod_cast hk) ha
  · rw [h.apply_eq p hp]
    exact lt_of_lt_of_le ha' (by exact_mod_cast hk)

/-- Property. On a closed manifold a Morse function is ordered exactly when some level separates the
critical points at every index. -/
theorem isOrdered_iff_forall_exists_isSeparatingLevel [CompactSpace M] [BoundarylessManifold I M] :
    IsOrdered I f ↔ ∀ k, ∃ a, IsSeparatingLevel I f k a := by
  constructor
  · intro h k
    have hfin := MorseSanity.finite_setOf_isCriticalPoint I h.contMDiff h.nondegenerate
    obtain ⟨a, hlo, hhi⟩ := Order.exists_between_finsets
      ((hfin.subset (Set.sep_subset _ fun p => morseIndexB I f p ≤ k)).image f).toFinset
      ((hfin.subset (Set.sep_subset _ fun p => k < morseIndexB I f p)).image f).toFinset (by
        simp only [Set.Finite.mem_toFinset]
        rintro _ ⟨p, ⟨hp, hpk⟩, rfl⟩ _ ⟨q, ⟨hq, hqk⟩, rfl⟩
        exact h.lt p q hp hq (lt_of_le_of_lt hpk hqk))
    simp only [Set.Finite.mem_toFinset] at hlo hhi
    exact ⟨a, h.contMDiff, h.nondegenerate, fun p hp hk => hlo _ ⟨p, ⟨hp, hk⟩, rfl⟩,
      fun p hp hk => hhi _ ⟨p, ⟨hp, hk⟩, rfl⟩⟩
  · intro h
    obtain ⟨a, h0⟩ := h 0
    refine ⟨h0.contMDiff, h0.nondegenerate, fun p q hp hq hpq => ?_⟩
    obtain ⟨a, ha⟩ := h (morseIndexB I f p)
    exact (ha.lt_of_le p hp le_rfl).trans (ha.lt_of_lt q hq hpq)

/-- Property. Turned upside down, a separating level at the index `k` of a manifold of dimension `n`
is one at the index `n - 1 - k`. -/
theorem isSeparatingLevel_const_sub (h : IsSeparatingLevel I f k a) {l : ℕ}
    (hl : k + l + 1 = Module.finrank ℝ E) (c : ℝ) :
    IsSeparatingLevel I (fun x => c - f x) l (c - a) := by
  have hind : ∀ p, IsCriticalPoint I f p →
      morseIndexB I (fun x => c - f x) p + morseIndexB I f p = k + l + 1 := fun p hp => by
    have hnd := h.nondegenerate p hp
    rw [hl]
    exact MorseSanity.morseIndex_const_sub_add_morseIndex I (hnd.isInteriorPoint hp)
      (h.contMDiff.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hnd c
  refine ⟨(contDiff_const.sub contDiff_id).contMDiff.comp h.contMDiff, fun p hp => ?_,
    fun p hp hk => ?_, fun p hp hk => ?_⟩
  · rw [isCriticalPoint_const_sub_iff] at hp
    exact (isNondegenerateCriticalPoint_const_sub_iff c).2 (h.nondegenerate p hp)
  · rw [isCriticalPoint_const_sub_iff] at hp
    have := hind p hp
    exact sub_lt_sub_left (h.lt_of_lt p hp (by omega)) c
  · rw [isCriticalPoint_const_sub_iff] at hp
    have := hind p hp
    exact sub_lt_sub_left (h.lt_of_le p hp (by omega)) c

end General

section Line

/-- Example. On the line the Morse function `3t⁴ - 4t³ - 12t²` is ordered: its minima at `-1` and
`2` have the values `-5` and `-32`, below the value `0` of its maximum at `0`. -/
theorem isOrdered_quartic :
    IsOrdered 𝓘(ℝ, ℝ) fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2 := by
  refine ⟨ContDiff.contMDiff (by fun_prop), fun _ => Line.isNondegenerateCriticalPointB_quartic,
    fun p q hp hq hpq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Line.morseIndexB_quartic
  rcases Line.isCriticalPoint_quartic_iff.1 hp with rfl | rfl | rfl <;>
    rcases Line.isCriticalPoint_quartic_iff.1 hq with rfl | rfl | rfl <;>
      first
      | (exfalso; omega)
      | norm_num

/-- Values. The levels that separate the two minima of `3t⁴ - 4t³ - 12t²` from its maximum are those
strictly between `-5` and `0`. -/
theorem isSeparatingLevel_quartic_iff (a : ℝ) :
    IsSeparatingLevel 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) 0 a ↔
      a ∈ Set.Ioo (-5) 0 := by
  obtain ⟨h1, h2, h3⟩ := Line.morseIndexB_quartic
  constructor
  · intro h
    have h4 := h.lt_of_le (-1) (Line.isCriticalPoint_quartic_iff.2 (.inl rfl)) h1.le
    have h5 := h.lt_of_lt 0 (Line.isCriticalPoint_quartic_iff.2 (.inr (.inl rfl))) (by omega)
    norm_num at h4 h5
    exact ⟨h4, h5⟩
  · rintro ⟨h4, h5⟩
    refine ⟨isOrdered_quartic.contMDiff, isOrdered_quartic.nondegenerate, fun p hp hk => ?_,
      fun p hp hk => ?_⟩ <;>
    rcases Line.isCriticalPoint_quartic_iff.1 hp with rfl | rfl | rfl <;>
      first
      | (exfalso; omega)
      | (norm_num; linarith)

/-- Non-example. The function `t³` on the line has a single critical point, but a degenerate one. -/
theorem not_isOrdered_cube : ¬IsOrdered 𝓘(ℝ, ℝ) fun t : ℝ => t ^ 3 := fun h =>
  MorseSanity.not_isNondegenerateCriticalPoint_cube.2
    (h.nondegenerate 0 MorseSanity.not_isNondegenerateCriticalPoint_cube.1)

/-- Non-example. On the line the Morse function `t / 2 + sin t` has a minimum at `10π/3` above its
maximum at `2π/3`, so it is not ordered. -/
theorem not_isOrdered_half_add_sin : ¬IsOrdered 𝓘(ℝ, ℝ) fun t : ℝ => t / 2 + Real.sin t := by
  intro h
  have h1 : deriv (fun t : ℝ => t / 2 + Real.sin t) = fun t => 1 / 2 + Real.cos t := funext fun t =>
    (((hasDerivAt_id t).div_const 2).add (Real.hasDerivAt_sin t)).deriv
  have h2 : ∀ t : ℝ, deriv (deriv fun t : ℝ => t / 2 + Real.sin t) t = -Real.sin t := fun t => by
    rw [h1]
    exact ((Real.hasDerivAt_cos t).const_add (1 / 2)).deriv
  have hd : Differentiable ℝ fun t : ℝ => t / 2 + Real.sin t := by fun_prop
  have h3 : Real.cos (Real.pi / 3 + Real.pi + 2 * Real.pi) = -1 / 2 := by
    rw [Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have h4 : Real.sin (Real.pi / 3 + Real.pi + 2 * Real.pi) = -(√3 / 2) := by
    rw [Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
  have h5 : Real.cos (Real.pi - Real.pi / 3) = -1 / 2 := by
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h6 : Real.sin (Real.pi - Real.pi / 3) = √3 / 2 := by
    rw [Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs : 0 < √3 / 2 := by positivity
  have key := h.lt (Real.pi / 3 + Real.pi + 2 * Real.pi) (Real.pi - Real.pi / 3)
    ((Line.isCriticalPoint_iff hd _).2 (by rw [h1]; simp only [h3]; norm_num))
    ((Line.isCriticalPoint_iff hd _).2 (by rw [h1]; simp only [h5]; norm_num)) (by
      rw [Line.morseIndexB_eq_zero (by rw [h2, h4]; linarith),
        Line.morseIndexB_eq_one (by rw [h2, h6]; linarith)]
      exact one_pos)
  simp only [h4, h6] at key
  have h7 : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [Real.two_le_pi]

end Line

end Published2.Morse.OrderedSanity
