import Canon.TangleGeneral.Higher.Proofs.Pairs.Configuration
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedSlide

/-!
# The bending cap is placed on the corner in every dimension

While the cuts over the corner slide from those of the configuration of a pair to those of the
mirrored one, the standard cubic about its minimum bends over.  On the faces of the corner this
profile and these intervals are placed as a pair, so flat birth members with this height are.  The
profile has there one critical point, a minimum.

## Main results

* `TangleGeneral.Higher.alignedSlideHeight_mem`: the bound of the profile.
* `TangleGeneral.Higher.isPairPlaced_cornerSlide`: **the slide is placed.**
-/

open CategoryTheory Opposite Set HigherBord
open CobordismGeneral.Generation (cubePairIndex cubeFaces lastFace prefixGrid)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Values (alignedSlideHeight cornerSlide cornerSlide_cut cornerStations
  cornerStations_time capHeight slideWeight labelledFace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- The bending cap is bounded over the axis. -/
theorem alignedSlideHeight_mem (s : ExtSimplex 1) :
    ∀ X ∈ Icc (-4 : ℝ) 4, alignedSlideHeight (X, s.1) ∈ Icc (-61 : ℝ) 61 := fun X hX ↦ by
  have h₀ := Real.smoothTransition.nonneg (3 * s.1 1 - 1)
  have h₁ := Real.smoothTransition.le_one (3 * s.1 1 - 1)
  simp only [alignedSlideHeight, capHeight, slideWeight]
  generalize Real.smoothTransition (3 * s.1 1 - 1) = w at h₀ h₁
  obtain ⟨hX₀, hX₁⟩ := hX
  have hb : (1 - 2 * w) ^ 2 ≤ 1 := by nlinarith
  have hbX : |(1 - 2 * w) * X| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨hX₀, hX₁⟩) (abs_nonneg X)
      zero_le_one).trans (by norm_num)
  obtain ⟨hbX₀, hbX₁⟩ := abs_le.1 hbX
  have hx : (X - (1 - 2 * w)) ^ 2 ≤ 25 := by nlinarith
  have e : (1 - 2 * w) * (X - (1 - 2 * w)) ^ 3 + 3 * (X - (1 - 2 * w)) ^ 2 =
      (X - (1 - 2 * w)) ^ 2 * ((1 - 2 * w) * X - (1 - 2 * w) ^ 2 + 3) := by ring
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (X - (1 - 2 * w))) (show (0 : ℝ) ≤ (1 - 2 * w) * X -
      (1 - 2 * w) ^ 2 + 3 + 2 by linarith [sq_nonneg (1 - 2 * w)])]
  · nlinarith [mul_nonneg (sq_nonneg (X - (1 - 2 * w))) (show (0 : ℝ) ≤ 7 - ((1 - 2 * w) * X -
      (1 - 2 * w) ^ 2 + 3) by nlinarith [sq_nonneg (1 - 2 * w)])]

/-- The derivative of the bending cap along the axis. -/
theorem deriv_alignedSlideHeight (σ : Fin 2 → ℝ) (X : ℝ) :
    deriv (fun x ↦ alignedSlideHeight (x, σ)) X =
      ((1 - 2 * slideWeight σ) * (3 * (X - (1 - 2 * slideWeight σ)) ^ 2) +
        6 * (X - (1 - 2 * slideWeight σ))) / 2 := by
  have h₀ := (hasDerivAt_id X).sub_const (1 - 2 * slideWeight σ)
  have h₁ := ((((h₀.pow 3).const_mul (1 - 2 * slideWeight σ)).add
    ((h₀.pow 2).const_mul 3)).sub_const 2).div_const 2
  exact (h₁.congr_deriv (by simp; ring)).deriv

/-- The cuts of space of the slide are within four. -/
theorem cornerStations_space_mem (c : Fin 4) (y : Fin 4) :
    (cornerStations c).lo 0 y PUnit.unit ∈ Icc (-4 : ℝ) 4 ∧
      (cornerStations c).hi 0 y PUnit.unit ∈ Icc (-4 : ℝ) 4 := by
  fin_cases c <;> fin_cases y <;>
    simp [cornerStations, Values.stationGrid, CobordismLow.Sites.pairGrid,
      CobordismLow.Sites.Exchange.boxGrid] <;> norm_num

variable {j : ℕ} {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)

/-- Before the plane the slide has the intervals of the configuration of a pair. -/
theorem cornerSlide_eq_pairIntervals {i : Fin (j + 2)} (hi : (i : ℕ) < j)
    (x : Fin ((K i).len + 1)) (s : ExtSimplex 1) :
    ((cornerSlide j i).reindex (g i).toOrderHom).a x s = (pairIntervals g 1 i).a x s ∧
      ((cornerSlide j i).reindex (g i).toOrderHom).b x s = (pairIntervals g 1 i).b x s := by
  have key := fun c ↦ Values.prefixGrid_congr_outside j i hi ((g i).toOrderHom x)
    (cornerStations c) (CobordismLow.Sites.pairGrid PUnit.{1})
  simp only [cornerSlide, Values.stationIntervals, IntSimplex.conv, IntSimplex.reindex,
    Generation.gridIntervals, (key 0).1, (key 0).2, (key 1).1, (key 1).2, (key 2).1, (key 2).2,
    (key 3).1, (key 3).2]
  constructor
  · ring_nf
    rfl
  · ring_nf
    rfl

/-- **The slide is placed on the faces of the corner.** -/
theorem isPairPlaced_cornerSlide
    (hg : labelledFace g.op ∈ cubeFaces j CobordismLow.Local.pairCorner) :
    IsPairPlaced (fun i ↦ (cornerSlide j i).reindex (g i).toOrderHom) alignedSlideHeight := by
  have w := fun s ↦ pairIntervals_walls (l := 1) g s
  have htime : ∀ (y : Fin ((K (Fin.last (j + 1))).len + 1)), ∃ u ∈ (lastFace j
      (labelledFace g.op)).1 1, ∀ s,
        ((cornerSlide j (Fin.last (j + 1))).reindex (g _).toOrderHom).a y s =
            (![-3, 1 / 16, 2] : Fin 3 → ℝ) u ∧
          ((cornerSlide j (Fin.last (j + 1))).reindex (g _).toOrderHom).b y s =
            (![-2, 1 / 8, 3] : Fin 3 → ℝ) u := fun y ↦ by
    obtain ⟨u, hu, hyu⟩ := cornerSlide_cut g (Fin.last (j + 1)) 1 rfl y
    refine ⟨u, hu, fun s ↦ ⟨?_, ?_⟩⟩
    · rw [(hyu s).1]
      simp only [fun c ↦ (cornerStations_time c u).1]
      ring
    · rw [(hyu s).2]
      simp only [fun c ↦ (cornerStations_time c u).2]
      ring
  refine ⟨fun i hi x s ↦ ?_, fun i hi x s ↦ ?_, fun x y s ↦ ⟨?_, ?_⟩,
    alignedSlideHeight_mem, fun s X hX hh x ↦ ?_, fun s X _ _ hd y ↦ ?_⟩
  · rw [(cornerSlide_eq_pairIntervals g hi x s).1, (cornerSlide_eq_pairIntervals g hi x s).2]
    exact ((w s).1 i hi x).1
  · rw [(cornerSlide_eq_pairIntervals g hi x s).1, (cornerSlide_eq_pairIntervals g hi x s).2]
    exact ((w s).1 i hi x).2
  · obtain ⟨u, -, hxu⟩ := cornerSlide_cut g (Fin.last j).castSucc 0 rfl x
    have hc : ∀ {a b t : ℝ}, a ∈ Icc (-4 : ℝ) 4 → b ∈ Icc (-4 : ℝ) 4 →
        (1 - Real.smoothTransition t) * a + Real.smoothTransition t * b ∈ Icc (-4 : ℝ) 4 :=
      fun {a b t} ha hb ↦ (convex_Icc (-4 : ℝ) 4) ha hb
        (sub_nonneg.2 (Real.smoothTransition.le_one t)) (Real.smoothTransition.nonneg t) (by ring)
    rw [(hxu s).1, (hxu s).2]
    exact ⟨(hc (hc (hc (cornerStations_space_mem 0 u).1 (cornerStations_space_mem 1 u).1)
      (cornerStations_space_mem 2 u).1) (cornerStations_space_mem 3 u).1).1,
      (hc (hc (hc (cornerStations_space_mem 0 u).2 (cornerStations_space_mem 1 u).2)
      (cornerStations_space_mem 2 u).2) (cornerStations_space_mem 3 u).2).2⟩
  · obtain ⟨u, -, hyu⟩ := htime y
    rw [(hyu s).1, (hyu s).2]
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) u with rfl | rfl | rfl <;>
      simp <;> norm_num
  · obtain ⟨u, hu, hu'⟩ := htime 0
    obtain ⟨v, hv, hv'⟩ := htime (Fin.last _)
    obtain ⟨c, hc, hxc⟩ := cornerSlide_cut g (Fin.last j).castSucc 0 rfl x
    rw [(hu' s).1, (hv' s).2] at hh
    rw [(hxc s).1, (hxc s).2]
    exact Values.not_mem_cut g hg hc hu hv s hh
  · obtain ⟨u, hu, hyu⟩ := htime y
    have hw : 0 ≤ slideWeight s.1 ∧ slideWeight s.1 ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [(hyu s).1, (hyu s).2]
    rw [deriv_alignedSlideHeight, div_eq_zero_iff, or_iff_left two_ne_zero] at hd
    simp only [alignedSlideHeight]
    rcases Values.capHeight_of_deriv hw hd with e | e <;>
      rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) u
        (Values.lastTime_ne_top hg hu) with rfl | rfl <;> norm_num <;>
      first
        | (left; linarith)
        | (right; linarith)

end TangleGeneral.Higher
