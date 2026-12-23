import Canon.Lemmas.Links2.ThinPosition.Extrema
import Canon.Published2.ThinPosition.Sanity
import Canon.Published2.ThinPosition.ThickLevel

/-!
# Tests for thick levels

For the round circle every level between the lowest and the highest point is thick. The wavy circle
has the critical values `-237/13 < 1 < 21/5 < 15`, the first two at minima and the last two at
maxima; its thick levels are those between `1` and `21/5`. The hump, with two maxima at the same
height, is not in general position and has no thick levels.
-/

namespace Published2.ThinPosition.Sanity

open Set
open scoped Manifold ContDiff

theorem isThickLevel_roundUnknot_iff (t : ℝ) :
    IsThickLevel Kontsevich.roundUnknot height t ↔ t ∈ Ioo (-1 : ℝ) 1 := by
  have hh : (fun s => height (Kontsevich.roundUnknot 0 s)) = Real.sin := rfl
  have hval : ∀ s, height (Kontsevich.roundUnknot 0 s) = Real.sin s := fun _ => rfl
  constructor
  · rintro ⟨-, a, b, -, -, ht, -⟩
    exact ⟨(Real.neg_one_le_sin a).trans_lt ht.1, ht.2.trans_le (Real.sin_le_one b)⟩
  · intro ht
    refine ⟨isGeneric_roundUnknot, -(Real.pi / 2), Real.pi / 2, ?_, ?_, ?_, ?_⟩
    · rw [hh]
      exact Filter.Eventually.of_forall fun s => by
        rw [Real.sin_neg, Real.sin_pi_div_two]
        exact Real.neg_one_le_sin s
    · rw [hh]
      exact Filter.Eventually.of_forall fun s => by
        rw [Real.sin_pi_div_two]
        exact Real.sin_le_one s
    · rwa [hval, hval, Real.sin_neg, Real.sin_pi_div_two]
    · rw [criticalPoints_roundUnknot, hval, hval, Real.sin_neg, Real.sin_pi_div_two]
      rintro x (rfl | rfl)
      · exact fun h => lt_irrefl _ h.1
      · exact fun h => lt_irrefl _ h.2

theorem isThickLevel_wavyCircle_iff (t : ℝ) :
    IsThickLevel wavyCircle height t ↔ t ∈ Ioo (1 : ℝ) (21 / 5) := by
  have hval : ∀ s, height (wavyCircle 0 s) = wave s := congrFun height_wavyCircle
  have hcrit : ∀ i : Fin 4,
      wavyCircle 0 (waveCritical i.castSucc) ∈ criticalPoints wavyCircle height :=
    fun i => criticalPoints_wavyCircle ▸ mem_range_self i
  have h1 : height (wavyCircle 0 (waveCritical (1 : Fin 4).castSucc)) = 21 / 5 :=
    (hval _).trans (wave_waveCritical _)
  have h2 : height (wavyCircle 0 (waveCritical (2 : Fin 4).castSucc)) = 1 :=
    (hval _).trans (wave_waveCritical _)
  constructor
  · rintro ⟨-, a, b, ha, hb, ht, hx⟩
    rw [height_wavyCircle] at ha hb
    have hx1 := hx _ (hcrit 1)
    have hx2 := hx _ (hcrit 2)
    rw [h1] at hx1
    rw [h2] at hx2
    rw [hval, hval] at hx1 hx2 ht
    rcases (wave_extrema a).1 ha with ha | ha <;> rcases (wave_extrema b).2 hb with hb | hb <;>
      rw [ha, hb] at hx1 hx2 ht
    · exact (hx2 (by constructor <;> norm_num)).elim
    · exact (hx2 (by constructor <;> norm_num)).elim
    · exact ht
    · exact (hx1 (by constructor <;> norm_num)).elim
  · intro ht
    have hd := deriv_wave_waveCritical
    refine ⟨isGeneric_wavyCircle, waveCritical 2, waveCritical 1, ?_, ?_, ?_, ?_⟩
    · rw [height_wavyCircle]
      refine isLocalMin_of_deriv_deriv_pos ?_ (hd 2) (hasDerivAt_wave _).continuousAt
      rw [(hasDerivAt_deriv_wave _).deriv]
      change 0 < 2 * (-Real.sin (Real.pi / 2) - Real.cos (Real.pi / 2)) *
        (11 * Real.cos (Real.pi / 2) - 3 * Real.sin (Real.pi / 2) - 7) +
          2 * (Real.cos (Real.pi / 2) - Real.sin (Real.pi / 2) + 1) *
            (-11 * Real.sin (Real.pi / 2) - 3 * Real.cos (Real.pi / 2))
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · rw [height_wavyCircle]
      refine isLocalMax_of_deriv_deriv_neg ?_ (hd 1) (hasDerivAt_wave _).continuousAt
      rw [(hasDerivAt_deriv_wave _).deriv]
      change 2 * (-Real.sin (Real.arcsin (3 / 5)) - Real.cos (Real.arcsin (3 / 5))) *
        (11 * Real.cos (Real.arcsin (3 / 5)) - 3 * Real.sin (Real.arcsin (3 / 5)) - 7) +
          2 * (Real.cos (Real.arcsin (3 / 5)) - Real.sin (Real.arcsin (3 / 5)) + 1) *
            (-11 * Real.sin (Real.arcsin (3 / 5)) - 3 * Real.cos (Real.arcsin (3 / 5))) < 0
      rw [cos_sin_waveCritical_one.1, cos_sin_waveCritical_one.2]
      norm_num
    · rw [hval, hval, wave_waveCritical, wave_waveCritical]
      exact ht
    · rw [hval, hval, wave_waveCritical, wave_waveCritical, criticalPoints_wavyCircle]
      rintro _ ⟨i, rfl⟩
      rw [hval, wave_waveCritical]
      fin_cases i <;> simp [waveValue] <;> norm_num

/-- The wavy circle has thick levels, but not every level is thick. -/
theorem exists_isThickLevel :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsThickLevel K height 2 ∧ ¬ IsThickLevel K height 0 :=
  ⟨wavyCircle, (isThickLevel_wavyCircle_iff 2).2 (by constructor <;> norm_num), fun h => by
      have := ((isThickLevel_wavyCircle_iff 0).1 h).1
      norm_num at this⟩

/-- The hump has no thick levels, although one of its minima lies below its two maxima and no
critical value between them. -/
theorem not_isThickLevel_hump (t : ℝ) : ¬ IsThickLevel Kontsevich.hump height t :=
  fun h => not_isGeneric_hump h.1

end Published2.ThinPosition.Sanity
