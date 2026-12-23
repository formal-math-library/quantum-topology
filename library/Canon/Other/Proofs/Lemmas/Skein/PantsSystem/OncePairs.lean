import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Loops
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles

/-!
# The pairs of curves of the pants system that meet once

For each hole of the standard surface less chosen points of the rim, the circle round the hole and
the double of the section over its centre above the axis cross transversely in one point, and
values on the paths of the surface show that neither bounds a disc.

## Main results

* `Canon.StandardSurface.exists_oncePair`.
-/

noncomputable section

open Set TopologicalSpace Equiv
open scoped unitInterval Manifold
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ}

/-- A point no further right than the last hole is none of the chosen points. -/
theorem mem_of_abscissa_le {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ)
    {x : Surface g} (h : incl x 0 ≤ 3 * (g : ℝ) + 1) : x ∈ U := by
  rw [← SetLike.mem_coe, hU]
  rintro ⟨j, rfl⟩
  have hm := markAbscissa_mem (g := g) j
  have hb : |markAbscissa g p j| ≤ 3 * (g : ℝ) + 2 := abs_le.2
    ⟨by linarith [hm.1, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)], hm.2.le⟩
  rw [incl_rimPoint hb] at h
  simp at h
  linarith [hm.1]

/-- Centres of holes at distance at most one are those of one hole. -/
theorem hole_eq_of_abs_sub_le {i l : Fin g}
    (h : |3 * (((l : ℕ) : ℝ) + 1) - 3 * (((i : ℕ) : ℝ) + 1)| ≤ 1) : l = i := by
  have h3 : |((l : ℕ) : ℤ) - (i : ℕ)| < 1 := by
    have : |((l : ℕ) : ℝ) - (i : ℕ)| < 1 := by
      rw [show 3 * (((l : ℕ) : ℝ) + 1) - 3 * (((i : ℕ) : ℝ) + 1) =
        3 * (((l : ℕ) : ℝ) - (i : ℕ)) by ring, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)] at h
      linarith
    exact_mod_cast this
  exact Fin.ext (by rw [abs_lt] at h3; omega)

/-- The circle round a hole consists of the points of the equator on that circle. -/
theorem range_eq_of_holeCircle {i : Fin g} {a : SimpleClosedCurve (𝓡 2) (Surface g)}
    (ha : ∀ t, incl (a t) = !₂[3 * (((i : ℕ) : ℝ) + 1) + Real.cos (2 * Real.pi * t),
      Real.sin (2 * Real.pi * t), 0]) :
    a.range = {x | incl x 2 = 0 ∧ factor g (some i) (incl x) = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp [ha], ?_⟩
    simp [ha, factor]
  · rintro ⟨hz, hf⟩
    set w : ℂ := ⟨incl x 0 - 3 * (((i : ℕ) : ℝ) + 1), incl x 1⟩ with hw
    have hn : ‖w‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [factor] at hf
      rw [show w.re ^ 2 + w.im ^ 2 = 1 by simp only [hw]; linarith, Real.sqrt_one]
    refine ⟨Complex.arg w / (2 * Real.pi), isEmbedding_incl.injective ?_⟩
    have h2 : 2 * Real.pi * (Complex.arg w / (2 * Real.pi)) = Complex.arg w := by field_simp
    rw [ha, h2]
    have hw0 : w ≠ 0 := fun h => by simp [h] at hn
    ext k
    fin_cases k
    · rw [show Real.cos (Complex.arg w) = w.re by rw [Complex.cos_arg hw0, hn, div_one]]
      simp [hw]
    · rw [show Real.sin (Complex.arg w) = w.im by rw [Complex.sin_arg, hn, div_one]]
      simp [hw]
    · simp [hz]

/-- The curve across a hole above the axis is the double of the section over its centre. -/
theorem range_arcCurve (i : Fin g) :
    (arcCurve g true i.2).range = plane ⁻¹' holeSection g i true := by
  ext x
  constructor
  · intro hx
    obtain ⟨h0, h1⟩ := arcCurve_coord i.2 hx
    exact ⟨by simpa [plane, holeAbscissa] using h0, inRegion_plane x, by simpa [plane] using h1⟩
  · rintro ⟨h0, hreg, h1⟩
    set c : ℝ := 3 * (((i : ℕ) : ℝ) + 1)
    set y := (plane x).2
    have hy : 0 < y := by simpa [sign] using h1
    have hx0 : arcAbscissa (i : ℕ) 0 = c := by simp [arcAbscissa, holeAbscissa, c]
    have hA : holeEdge (i : ℕ) c = 1 := by simp [holeEdge, holeAbscissa, c]
    obtain ⟨-, hAB, -, -⟩ := holeEdge_lt_rim i.2 (abs_arcAbscissa (k := (i : ℕ)) 0)
    rw [hx0, hA] at hAB
    have hle : 1 ≤ y := by
      have := hreg (some i)
      simp [factor, h0] at this
      nlinarith [this, hy]
    have hge : y ≤ rim g c := by
      have := hreg none
      simp [factor, h0] at this
      exact Real.le_sqrt_of_sq_le (by nlinarith [this])
    have hrad : 0 < arcRadius g i c := by rw [arcRadius, hA]; linarith
    set v := (y - arcMiddle g i c) / arcRadius g i c
    have hv : v ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hrad, arcMiddle, arcRadius, hA]; linarith
      · rw [div_le_one hrad, arcMiddle, arcRadius, hA]; linarith
    obtain ⟨τ, hτ⟩ : ∃ τ : Bool, 0 ≤ sign τ * incl x 2 := by
      rcases le_total 0 (incl x 2) with h | h
      exacts [⟨true, by simpa [sign] using h⟩, ⟨false, by simpa [sign] using h⟩]
    set t := sign τ * Real.arccos v / (2 * Real.pi) with ht
    have h2 : 2 * Real.pi * t = sign τ * Real.arccos v := by rw [ht]; field_simp
    have hcos : Real.cos (2 * Real.pi * t) = v := by
      rw [h2]; cases τ <;> simp [sign, Real.cos_arccos hv.1 hv.2]
    have hsin : 0 ≤ sign τ * Real.sin (2 * Real.pi * t) := by
      rw [h2]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg v) (Real.arccos_le_pi v)
      cases τ <;> simp [sign, this]
    have hplane : plane (arcCurve g true i.2 t) = plane x := by
      show plane (arcBand g i true (t, 0)) = _
      refine Prod.ext ?_ ?_
      · rw [h0]
        exact (arcBand_coord i.2 true (t, 0)).1.trans hx0
      · show incl (arcBand g i true (t, 0)) 1 = y
        simp [incl_arcBand i.2, arcPoint, arcPlane, hx0, sign, hcos, v]
        field_simp
        ring
    refine ⟨t, ?_⟩
    rw [← lift_plane hτ, ← hplane]
    exact (lift_plane (arcCurve_mem_quarter i.2 true hsin).2).symm

/-- **The pairs meeting once.** The circle round a hole and the section above the axis over its
centre cross transversely in one point off the chosen points, and neither bounds a disc. -/
theorem exists_oncePair (i : Fin g) {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ) :
    ∃ (a b : SimpleClosedCurve (𝓡 2) (Surface g)) (ha : a.range ⊆ U) (hb : b.range ⊆ U),
      a.range = {x | incl x 2 = 0 ∧ factor g (some i) (incl x) = 0} ∧
      b.range = plane ⁻¹' holeSection g i true ∧ b.IsTransverse a ∧
      (b.range ∩ a.range).ncard = 1 ∧
      (∃ Ψ : ∀ x y : U, Quotient x y → Perm (Fin 5), IsPathValue Ψ ∧
        ∃ s, curveValue Ψ (a.curveIn U ha) s (s + 1) ≠ 1) ∧
      ∃ Ψ : ∀ x y : U, Quotient x y → Perm (Fin 5), IsPathValue Ψ ∧
        ∃ s, curveValue Ψ (b.curveIn U hb) s (s + 1) ≠ 1 := by
  classical
  set c : ℝ := 3 * (((i : ℕ) : ℝ) + 1) with hc
  have hig : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  obtain ⟨a, -, hac⟩ := exists_holeCircle i.2
  set b := arcCurve g true i.2
  have hbr : b.range = plane ⁻¹' holeSection g i true := range_arcCurve i
  have hbm : ∀ t, incl (b t) 0 = c ∧ 1 ≤ incl (b t) 1 := fun t => by
    obtain ⟨h0, hreg, h1⟩ := hbr.le (mem_range_self t)
    have h2 := hreg (some i)
    simp [factor, h0] at h2
    simp [plane, sign] at h0 h1 h2
    exact ⟨h0, by rwa [abs_of_pos h1] at h2⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, incl (b t) = !₂[c, 1, 0] := by
    have hf : factor g (some i) !₂[c, 1, 0] = 0 := by simp [factor, hc]
    have hreg : InRegion g (c, 1) := fun l =>
      factor_nonneg (profile_eq_zero hf).ge l
    obtain ⟨t, ht⟩ := hbr.ge (show lift g true (c, 1) ∈ plane ⁻¹' holeSection g i true from by
      refine ⟨?_, inRegion_plane _, ?_⟩ <;> simp only [plane, incl_lift true hreg] <;>
        simp [sign, hc])
    exact ⟨t, by rw [ht, incl_lift true hreg, profile_eq_zero hf]; simp⟩
  obtain ⟨htr, hcard⟩ := isTransverse_and_ncard_of_circles hac hbm ht₁
  have haU : a.range ⊆ U := by
    rintro _ ⟨t, rfl⟩
    refine mem_of_abscissa_le hU ?_
    rw [hac]
    simp
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  have hbU : b.range ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact mem_of_abscissa_le hU (by rw [(hbm t).1, hc]; linarith)
  refine ⟨a, b, haU, hbU, range_eq_of_holeCircle hac, hbr,
    fun s t h => by rw [pair_comm]; exact htr t s h.symm, by rwa [inter_comm], ?_, ?_⟩
  · -- the circle: its halves cross the two rays at the hole
    let Q : ℕ → Perm (Fin 5) := fun n => if n = (i : ℕ) + 1 then swap 0 1 else 1
    obtain ⟨Φ, K, hΦ, -, -, hu, -⟩ := exists_itemValue (g := g) (p := p) Q (fun _ => 1) 1
      (if_neg (by omega)) (fun _ _ => Commute.one_left _) (Commute.one_left _) U hU
    refine ⟨Φ, hΦ, 0, ?_⟩
    have hmem : ∀ {u v : ℝ} (t : I), (Path.segment u v) t ∈ uIcc u v := fun t => by
      rw [← segment_eq_uIcc, ← Path.range_segment]; exact mem_range_self t
    have hsin : ∀ t l, (plane (a t)).1 = 3 * (((l : Fin g) : ℕ) : ℝ) + 3 →
        Real.sin (2 * Real.pi * t) ≠ 0 := fun t l h hs => by
      simp [plane, hac] at h
      have hl : l = i := hole_eq_of_abs_sub_le (by
        rw [show 3 * (((l : ℕ) : ℝ) + 1) - 3 * (((i : ℕ) : ℝ) + 1) = Real.cos (2 * Real.pi * t)
          by linarith]
        exact Real.abs_cos_le_one _)
      have hc0 : Real.cos (2 * Real.pi * t) = 0 := by subst hl; linarith
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hs, hc0] at this
      norm_num at this
    have h2 : curveValue Φ (a.curveIn U haU) (1 / 2) 1 = 1 := by
      refine ((hu _ _ _) fun t => ?_).1 fun t l h => ?_
      · show 0 ≤ incl (a _) 2
        simp [hac]
      · set u := (Path.segment (1 / 2 : ℝ) 1) t
        have h0 : u ∈ Icc (1 / 2 : ℝ) 1 := by
          rw [← uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; exact hmem t
        change (plane (a u)).1 = _ at h
        show (plane (a u)).2 < 0
        simpa [plane, hac] using lt_of_le_of_ne (sin_turn_nonpos h0) (hsin u l (by rw [h]; ring))
    have h1 : curveValue Φ (a.curveIn U haU) 0 (1 / 2) =
        Q (leftCount g (c - 1)) * (Q (leftCount g (c + 1)))⁻¹ := by
      refine (((hu _ _ _) fun t => ?_).2 fun t l h => ?_).trans ?_
      · show 0 ≤ incl (a _) 2
        simp [hac]
      · set u := (Path.segment (0 : ℝ) (1 / 2)) t
        have h0 : u ∈ Icc (0 : ℝ) (1 / 2) := by
          rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact hmem t
        change (plane (a u)).1 = _ at h
        show 0 < (plane (a u)).2
        simpa [plane, hac] using
          lt_of_le_of_ne (sin_turn_nonneg h0) (hsin u l (by rw [h]; ring)).symm
      · simp [SimpleClosedCurve.curveIn, plane, hac, hc,
          show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring, sub_eq_add_neg]
    have hl : leftCount g (c - 1) = i ∧ leftCount g (c + 1) = (i : ℕ) + 1 := by
      constructor <;>
        rw [leftCount_near_hole i (by rw [hc]; norm_num [abs_lt])] <;> simp [hc]
    rw [zero_add, ← hΦ.curveValue_mul _ 0 (1 / 2) 1, h2, h1, hl.1, hl.2, one_mul]
    simp [Q]
  · -- the section: its halves lie on the two sheets
    obtain ⟨Φ, K, hΦ, hKh, hKr, hu, hd⟩ := exists_itemValue (g := g) (p := p)
      (fun _ => (1 : Perm (Fin 5))) (fun _ => 1) (swap 0 1) rfl (fun _ _ => Commute.one_left _)
      (Commute.one_right _) U hU
    refine ⟨Φ, hΦ, 0, ?_⟩
    have hco : ∀ t, incl (b t) 2 = arcRadius g i c * Real.sin (2 * Real.pi * t) *
        √(arcStretch g i (arcPlane g i (t, 0))) := fun t => by
      simp [b, arcCurve, incl_arcBand i.2, arcPoint, arcAbscissa, holeAbscissa, hc]
    have hr : 0 < arcRadius g (i : ℕ) c := by
      simpa [arcAbscissa, holeAbscissa, hc] using (arcPlane_mem i.2 (0, 0)).2.2.1
    have hdom : ∀ t : ℝ, 0 < (plane (b t)).2 := fun t => zero_lt_one.trans_le (hbm t).2
    have hx : ∀ t : ℝ, (plane (b t)).1 = c := fun t => (hbm t).1
    have h1 : curveValue Φ (b.curveIn U hbU) 0 (1 / 2) = 1 := by
      refine curveValue_upper (Q := fun _ => (1 : Perm (Fin 5))) _ hu
        (Or.inr ⟨fun t l _ => hdom t, fun t t' => ?_⟩) fun t ht => ?_
      · exact (hx t).trans (hx t').symm
      · rw [uIcc_of_le (by norm_num)] at ht
        show 0 ≤ incl (b t) 2
        rw [hco]
        exact mul_nonneg (mul_nonneg hr.le (sin_turn_nonneg ht)) (Real.sqrt_nonneg _)
    have h2 : curveValue Φ (b.curveIn U hbU) (1 / 2) 1 =
        K (b.curveIn U hbU 1) * (K (b.curveIn U hbU (1 / 2)))⁻¹ := by
      refine curveValue_lower (Q := fun _ => (1 : Perm (Fin 5))) _ hd
        (Or.inr ⟨fun t l _ => hdom t, fun t t' => ?_⟩) fun t ht => ?_
      · exact (hx t).trans (hx t').symm
      · rw [uIcc_of_le (by norm_num)] at ht
        show incl (b t) 2 ≤ 0
        rw [hco]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hr.le (sin_turn_nonpos ht)) (Real.sqrt_nonneg _)
    have hy : ∀ t, incl (b t) 1 = arcMiddle g i c + arcRadius g i c * Real.cos (2 * Real.pi * t) :=
      fun t => by simp [b, arcCurve, incl_arcBand i.2, arcPoint, arcPlane, arcAbscissa,
        holeAbscissa, sign, hc]
    have hA : holeEdge (i : ℕ) c = 1 := by simp [holeEdge, holeAbscissa, hc]
    have hk1 : K (b.curveIn U hbU 1) = swap 0 1 := by
      rw [hKr _ (by simp [SimpleClosedCurve.curveIn, hco]) ?_,
        if_pos (show 0 < (plane (b.curveIn U hbU 1 : Surface g)).2 from hdom 1)]
      · simp
      · have hR : rim g c ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - c ^ 2 :=
          Real.sq_sqrt (by nlinarith [hig, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
        show factor g none (incl (b 1)) = 0
        simp only [factor]
        rw [hy, (hbm 1).1, mul_one, Real.cos_two_pi, arcMiddle, arcRadius, hA]
        linear_combination -hR
    have hk2 : K (b.curveIn U hbU (1 / 2)) = 1 := by
      refine hKh _ i (by show incl (b (1 / 2)) 2 = 0; rw [hco, sin_turn_half]; simp) ?_
      show factor g (some i) (incl (b (1 / 2))) = 0
      simp only [factor]
      rw [hy, (hbm _).1, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, arcMiddle,
        arcRadius, hA, hc]
      ring
    rw [zero_add, ← hΦ.curveValue_mul _ 0 (1 / 2) 1, h1, h2, hk1, hk2, inv_one, mul_one, mul_one]
    decide

end Canon.StandardSurface

end
