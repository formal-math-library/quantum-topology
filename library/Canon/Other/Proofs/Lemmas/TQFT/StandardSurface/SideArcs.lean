import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding

/-!
# The curves across the first hole on one side of the chord

The curve across a hole on a side is the whole part of that side over the centre of the hole. The
embedding of the surface without its point furthest to the left keeps the sides and carries the
abscissa of the first centre to that of the second, so it carries the curves across the first hole
to those across the second hole of the next surface.

## Main results

* `Canon.StandardSurface.mem_range_arcCurve_iff`;
* `Canon.StandardSurface.sideEmbedding_mem_arcCurve_one_iff`;
* `Canon.StandardSurface.range_arcCurve_one`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g k : ℕ}

/-- The curve across a hole on a side consists of the points of the side over the centre. -/
theorem mem_range_arcCurve_iff (hk : k < g) (s : Bool) {p : Surface g} :
    p ∈ (arcCurve g s hk).range ↔ incl p 0 = holeAbscissa k ∧ 0 < sign s * incl p 1 := by
  refine ⟨fun h => arcCurve_coord hk h, fun ⟨hx, hy⟩ => ?_⟩
  obtain ⟨-, -, hR, hS⟩ := arcPlane_mem hk ((0, 0) : ℝ × ℝ)
  set c := holeAbscissa k with hc
  have ha : arcAbscissa k 0 = c := by simp [arcAbscissa, hc]
  rw [ha] at hR
  set y := sign s * incl p 1
  have hlo : holeEdge k c ≤ y := by
    have h := factor_incl_nonneg p (some ⟨k, hk⟩)
    simp only [factor, hx, hc, holeAbscissa] at h
    have hsq : 1 ≤ y ^ 2 := by
      have e : y ^ 2 = incl p 1 ^ 2 := by simp only [y]; cases s <;> simp [sign]
      rw [sub_self, zero_pow two_ne_zero, zero_add] at h
      linarith
    simp [holeEdge, hc]
    nlinarith
  have hhi : y ≤ rim g c := by
    have h := factor_incl_nonneg p none
    simp only [factor, hx] at h
    refine Real.le_sqrt_of_sq_le ?_
    simp only [y, mul_pow]
    cases s <;> simp [sign] <;> linarith
  set v := (y - arcMiddle g k c) / arcRadius g k c with hv
  have hv' : -1 ≤ v ∧ v ≤ 1 := by
    rw [hv, le_div_iff₀ hR, div_le_one hR, arcRadius, arcMiddle]
    constructor <;> linarith
  obtain ⟨θ, hθc, hθs⟩ : ∃ θ : ℝ, Real.cos (2 * Real.pi * θ) = v ∧
      0 ≤ incl p 2 * Real.sin (2 * Real.pi * θ) := by
    have e : ∀ a : ℝ, 2 * Real.pi * (a / (2 * Real.pi)) = a := fun a =>
      mul_div_cancel₀ a Real.two_pi_pos.ne'
    have hs : 0 ≤ Real.sin (Real.arccos v) := by rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
    rcases le_or_gt 0 (incl p 2) with h | h
    · exact ⟨Real.arccos v / (2 * Real.pi), by rw [e, Real.cos_arccos hv'.1 hv'.2],
        by rw [e]; positivity⟩
    · refine ⟨-Real.arccos v / (2 * Real.pi), by rw [e, Real.cos_neg, Real.cos_arccos hv'.1 hv'.2],
        ?_⟩
      rw [e, Real.sin_neg]
      nlinarith
  refine ⟨θ, isEmbedding_incl.injective ?_⟩
  show incl (arcBand g k s (θ, 0)) = incl p
  have h1 : incl (arcBand g k s (θ, 0)) 1 = incl p 1 := by
    simp only [incl_arcBand hk, arcPoint, arcPlane, ha, hθc, Matrix.cons_val, PiLp.toLp_apply, hv,
      mul_div_cancel₀ _ hR.ne', add_sub_cancel, y, ← mul_assoc, sign_mul_self, one_mul]
  have h0 : incl (arcBand g k s (θ, 0)) 0 = incl p 0 := by
    simp [incl_arcBand hk, arcPoint, arcPlane, ha, hx]
  have h2 : incl (arcBand g k s (θ, 0)) 2 ^ 2 = incl p 2 ^ 2 := by
    rw [sq_height, sq_height]
    exact profile_congr h0 h1
  obtain ⟨-, -, -, hSθ⟩ := arcPlane_mem hk ((θ, 0) : ℝ × ℝ)
  have hK : 0 < arcRadius g k c * √(arcStretch g k (arcPlane g k (θ, 0))) :=
    mul_pos hR (Real.sqrt_pos.2 hSθ)
  have he : incl (arcBand g k s (θ, 0)) 2 = Real.sin (2 * Real.pi * θ) *
      (arcRadius g k c * √(arcStretch g k (arcPlane g k (θ, 0)))) := by
    simp [incl_arcBand hk, arcPoint, ha]
    ring
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h
    · have hn : incl p 2 * incl (arcBand g k s (θ, 0)) 2 ≤ 0 := by rw [h]; nlinarith
      have hp : 0 ≤ incl p 2 * incl (arcBand g k s (θ, 0)) 2 := by
        rw [he, ← mul_assoc]; exact mul_nonneg hθs hK.le
      have := le_antisymm hn hp
      rw [h] at this
      simp at this
      simp [h, this]

/-- The embedding carries the curves across the first hole to those across the second. -/
theorem sideEmbedding_mem_arcCurve_one_iff (hg : 0 < g) (s : Bool)
    (p : puncturedOpens ({base g} : Finset (Surface g))) :
    sideEmbedding g p ∈ (arcCurve (g + 1) s (Nat.succ_lt_succ hg)).range ↔
      p.1 ∈ (arcCurve g s hg).range := by
  rw [mem_range_arcCurve_iff, mem_range_arcCurve_iff]
  have hw := plane_mem_sideDomain hg (ne_base p)
  have hpl := plane_sideEmbedding hg p
  rw [show incl (sideEmbedding g p) 0 = (sidePlane g (plane p.1)).1 from
      congrArg Prod.fst hpl,
    show incl (sideEmbedding g p) 1 = (sidePlane g (plane p.1)).2 from congrArg Prod.snd hpl]
  have hs : 0 < pushScale g (fromCentre (plane p.1)) :=
    zero_lt_one.trans_le (one_le_pushScale hg _)
  have h6 : (-(3 * (g : ℝ) + 5)) < 6 := by linarith [Nat.cast_nonneg (α := ℝ) g]
  have e6 : squeezeLeft g 6 = 6 := squeezeLeft_eq_self (by norm_num)
  have h1 : (sidePlane g (plane p.1)).1 = 6 ↔ incl p.1 0 = 3 := by
    show squeezeLeft g _ = 6 ↔ _
    nth_rw 1 [← e6]
    rw [(strictMonoOn_squeezeLeft g).injOn.eq_iff hw h6]
    show 6 + pushScale g (fromCentre (plane p.1)) * ((plane p.1).1 - 3) = 6 ↔ _
    rw [add_eq_left, mul_eq_zero, or_iff_right hs.ne', sub_eq_zero]
    rfl
  simp only [holeAbscissa, Nat.cast_zero, Nat.cast_one]
  norm_num
  rw [h1]
  refine and_congr_right fun h3 => ?_
  have hr : (radialPush g (plane p.1)).1 = 6 := by simp [radialPush, plane, h3]
  show 0 < sign s * (squeezeScale g _ * _) ↔ _
  rw [hr, show squeezeScale g 6 = 1 by simp [squeezeScale]; norm_num, one_mul]
  show 0 < sign s * (pushScale g (fromCentre (plane p.1)) * incl p.1 1) ↔ _
  rw [mul_left_comm, mul_pos_iff_of_pos_left hs]

/-- The curve across the second hole is the image of that across the first. -/
theorem range_arcCurve_one (hg : 0 < g) (s : Bool)
    (h : ∀ t, arcCurve g s hg t ∈ puncturedOpens ({base g} : Finset (Surface g))) :
    (arcCurve (g + 1) s (Nat.succ_lt_succ hg)).range =
      range fun t => sideEmbedding g ⟨arcCurve g s hg t, h t⟩ := by
  refine Subset.antisymm (fun q hq => ?_) (range_subset_iff.2 fun t =>
    (sideEmbedding_mem_arcCurve_one_iff hg s _).2 ⟨t, rfl⟩)
  have hr : q ∈ range (sideEmbedding g) := by
    rw [range_sideEmbedding hg]
    show 9 / 2 < incl q 0
    rw [(arcCurve_coord _ hq).1, holeAbscissa]
    norm_num
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨t, ht⟩ := (sideEmbedding_mem_arcCurve_one_iff hg s p).1 hq
  exact ⟨t, congrArg (sideEmbedding g) (Subtype.ext ht)⟩

end Canon.StandardSurface

end
