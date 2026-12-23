import Canon.Published3.FourManifold.Meridian
import Canon.Published3.FourManifold.TubeLongitude

/-!
# Tests of the longitudes of a tube

The second sheet is the plane `ℂ × 0` in `ℂ × ℂ`, and the first one is a bent plane, which meets it
in the points `0` and `1`. The loop that runs from `0` to `1` at the distance one from the plane and
comes back through the bent plane is a longitude, and it crosses the circle of the tube over `1/2`
in exactly one point. A vertical plane in the place of the bent one has no longitudes, since it meets
the second sheet in one point only; so its meridian circle is none.
-/

noncomputable section

open Complex

namespace Published3

namespace TubeLongitudeSanity

/-- The bent plane: it runs down to the plane `ℂ × 0` at the point `0`, vertically, and at the
point `1`, and in between it is at the distance two. -/
def bentPlane (z : ℂ) : ℂ × ℂ :=
  (((max 0 (min z.re 1) : ℝ) : ℂ),
    ((2 + min z.re 0 - max (z.re - 1) 0 : ℝ) : ℂ) + z.im * Complex.I)

theorem continuous_bentPlane : Continuous bentPlane := by
  unfold bentPlane
  fun_prop

/-- The arc from `0` to `1`. -/
def arc : Path (0 : ℂ) 1 where
  toFun t := ((t : ℝ) : ℂ)
  source' := by simp
  target' := by simp

/-- The way along the tube of radius one. -/
def alongTube : Path ((0 : ℂ), (1 : ℂ)) (1, 1) where
  toFun t := (((t : ℝ) : ℂ), 1)
  source' := by simp
  target' := by simp

/-- The way back through the bent plane. -/
def wayBack : Path ((1 : ℂ), (1 : ℂ)) (0, 1) where
  toFun t := bentPlane ((2 - 3 * t : ℝ) : ℂ)
  continuous_toFun := continuous_bentPlane.comp (by fun_prop)
  source' := by norm_num [bentPlane]
  target' := by norm_num [bentPlane]

/-- The bent plane over the points of the real line: the first coordinate and the distance from the
plane `ℂ × 0`. -/
theorem bentPlane_ofReal (x : ℝ) : bentPlane x =
    (((max 0 (min x 1) : ℝ) : ℂ), ((2 + min x 0 - max (x - 1) 0 : ℝ) : ℂ)) := by
  simp [bentPlane]

/-- The loop along the tube and back through the bent plane is a longitude. -/
theorem isTubeLongitude_trans :
    IsTubeLongitude (id : ℂ × ℂ → ℂ × ℂ) arc bentPlane (alongTube.trans wayBack) := by
  refine ⟨fun s t h => Subtype.ext (ofReal_injective h), ⟨-2, by norm_num [bentPlane]⟩,
    ⟨3, by norm_num [bentPlane]⟩, ⟨_, alongTube, wayBack, rfl,
      ⟨⟨.id _, rfl, rfl⟩, .const _ 1, fun t => rfl⟩,
      ⟨⟨fun t => ((2 - 3 * t : ℝ) : ℂ), by fun_prop⟩, fun t => rfl⟩⟩, fun t x h => ?_⟩
  rw [Path.trans_apply] at h
  split_ifs at h with ht
  · exact one_ne_zero (congrArg Prod.snd h)
  · have h1 := congrArg Prod.snd ((bentPlane_ofReal _).symm.trans h)
    rw [id, ofReal_eq_zero] at h1
    have h2 := t.2.2
    simp only [min_def, max_def] at h1
    split_ifs at h1 <;> linarith

/-- The arc of a longitude joins two different points. -/
theorem ne_of_isTubeLongitude {S T M : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace M] {F : S × ℂ → M} {x₀ x₁ : S} {α : Path x₀ x₁} {f : T → M} {p : M}
    {γ : Path p p} (h : IsTubeLongitude F α f γ) : x₀ ≠ x₁ := fun hx =>
  zero_ne_one (h.injective (α.source.trans (hx.trans α.target.symm)))

/-- The vertical plane over `0` meets the plane `ℂ × 0` in one point only, so it has no longitude:
its meridian circle, which runs around the constant arc, is none. -/
theorem not_isTubeLongitude_vertical {x₀ x₁ : ℂ} {α : Path x₀ x₁} {p : ℂ × ℂ} {γ : Path p p} :
    ¬ IsTubeLongitude id α (fun z : ℂ => ((0 : ℂ), z)) γ := fun h => by
  obtain ⟨y₀, h₀⟩ := h.source_mem
  obtain ⟨y₁, h₁⟩ := h.target_mem
  exact ne_of_isTubeLongitude h ((congrArg Prod.fst h₀).symm.trans (congrArg Prod.fst h₁))

/-- The arc of a longitude joins the two points in which the bent plane meets the plane `ℂ × 0`. -/
theorem ends_of_isTubeLongitude {x₀ x₁ : ℂ} {α : Path x₀ x₁} {p : ℂ × ℂ} {γ : Path p p}
    (h : IsTubeLongitude id α bentPlane γ) : x₀ = 0 ∧ x₁ = 1 ∨ x₀ = 1 ∧ x₁ = 0 := by
  have key : ∀ x : ℂ, (x, (0 : ℂ)) ∈ Set.range bentPlane → x = 0 ∨ x = 1 := by
    rintro x ⟨z, hz⟩
    have h1 : (((max 0 (min z.re 1) : ℝ) : ℂ)) = x := congrArg Prod.fst hz
    have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hz
    simp only [bentPlane, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
      sub_self, add_zero, zero_re] at h2
    rw [← h1]
    rcases le_total z.re 0 with h3 | h3
    · left
      rw [min_eq_left (h3.trans zero_le_one), max_eq_left h3, ofReal_zero]
    · right
      rw [min_eq_right h3] at h2
      have h4 : 1 ≤ z.re := by
        by_contra h4
        rw [max_eq_right (by linarith)] at h2
        linarith
      rw [min_eq_right h4, max_eq_right zero_le_one, ofReal_one]
  have hne := ne_of_isTubeLongitude h
  rcases key _ h.source_mem with rfl | rfl <;> rcases key _ h.target_mem with rfl | rfl <;>
    simp_all

/-- The longitude crosses the circle of the tube over the point `1/2` in exactly one point. -/
theorem existsUnique_mem_meridian :
    ∃! t, (alongTube.trans wayBack) t ∈
      Set.range (meridianLoop (id : ℂ × ℂ → ℂ × ℂ) (1 / 2) 1) := by
  refine ⟨⟨1 / 4, by norm_num, by norm_num⟩, ⟨0, ?_⟩, ?_⟩
  · rw [Path.trans_apply, dif_pos (by norm_num)]
    simp only [meridianLoop, id, alongTube, Path.coe_mk_mk]
    norm_num
  · rintro t ⟨s, hs⟩
    rw [Path.trans_apply] at hs
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg (fun p : ℂ × ℂ => ‖p.2‖) hs
    split_ifs at h1 h2 with ht
    · refine Subtype.ext ?_
      have h3 : (1 / 2 : ℂ) = ((2 * t : ℝ) : ℂ) := h1
      have h4 := congrArg Complex.re h3
      norm_num at h4
      change (t : ℝ) = 1 / 4
      linarith
    · exfalso
      have h3 : (1 / 2 : ℂ) = (bentPlane ((2 - 3 * (2 * t - 1) : ℝ) : ℂ)).1 := h1
      have h4 : ‖((1 : ℝ) : ℂ) * exp (2 * Real.pi * I * s)‖ =
          ‖(bentPlane ((2 - 3 * (2 * t - 1) : ℝ) : ℂ)).2‖ := h2
      rw [bentPlane_ofReal] at h3 h4
      have h5 := congrArg re h3
      rw [ofReal_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num] at h5
      rw [norm_mul, norm_real, norm_real, norm_one, one_mul,
        show 2 * (Real.pi : ℂ) * I * s = ((2 * Real.pi * s : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, Real.norm_eq_abs] at h4
      simp only [min_def, max_def] at h4 h5
      split_ifs at h4 h5 <;> first | linarith | (rw [abs_of_nonneg (by linarith)] at h4; linarith)

end TubeLongitudeSanity

end Published3

end
