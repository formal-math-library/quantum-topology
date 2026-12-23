import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Orientation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Euler characteristic of the band of the pair of pants

The plane without `1` and `-1` is covered by two half-planes without a point, which meet in a
strip, so its Euler characteristic is `-1`. Scaling `z² - 1` shrinks it onto the band
`e⁻¹ ≤ ‖z² - 1‖ ≤ e`, the pair of pants.

## Main results

* `hasEulerChar_pantsBand`.
-/

noncomputable section

open Set Function Topology Complex Metric
open scoped ContinuousMap unitInterval

namespace Canon.TQFT

/-- A circle of the plane has Euler characteristic zero. -/
theorem hasEulerChar_sphere {a : ℂ} {r : ℝ} (hr : 0 < r) : HasEulerChar ↥(sphere a r) 0 := by
  let φ : Circle ≃ₜ sphere a r :=
    { toFun := fun u ↦ ⟨a + r • (u : ℂ), by
        rw [mem_sphere, dist_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_eq_left₀ hr.ne' |>.2 (mem_sphere_zero_iff_norm.1 u.2)⟩
      invFun := fun z ↦ ⟨r⁻¹ • ((z : ℂ) - a), mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq, mem_sphere.1 z.2,
          inv_mul_cancel₀ hr.ne'])⟩
      left_inv := fun u ↦ Circle.ext (by simp [hr.ne'])
      right_inv := fun z ↦ Subtype.ext (by simp [hr.ne'])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hasEulerChar_circle.of_homeomorph φ

/-- A set of the plane off a point that contains a circle about it and, with each of its points,
the radial segment to that circle has Euler characteristic zero. -/
theorem hasEulerChar_radial {U : Set ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∉ U)
    (hsphere : sphere a r ⊆ U) (hseg : ∀ z ∈ U, ∀ s : I,
      a + ((1 - (s : ℝ)) + s * (r / ‖z - a‖)) • (z - a) ∈ U) : HasEulerChar U 0 := by
  have hne : ∀ x : U, (x : ℂ) - a ≠ 0 := fun x ↦ sub_ne_zero.2 fun h ↦ ha (h ▸ x.2)
  obtain ⟨e⟩ := exists_homotopyEquiv_of_shrink (A := sphere a r) (U := U) hsphere
    ⟨fun p ↦ ⟨_, hseg p.2 p.2.2 p.1⟩, Continuous.subtype_mk (continuous_const.add
      (Continuous.smul (((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
          fun p ↦ norm_ne_zero_iff.2 (hne p.2))))
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))) _⟩
    (fun x ↦ Subtype.ext (by simp)) (fun x ↦ by
      rw [mem_sphere, dist_eq, ContinuousMap.coe_mk, add_sub_cancel_left, norm_smul]
      simp [hr.le, norm_ne_zero_iff.2 (hne x)])
    (fun x hx ↦ Subtype.ext (by
      rw [mem_sphere, dist_eq] at hx
      simp [hx, hr.ne']))
  exact (hasEulerChar_sphere hr).of_homotopyEquiv e

/-- A convex set of the plane without a point, with room for a circle around it, has Euler
characteristic zero. -/
theorem hasEulerChar_punctured {C : Set ℂ} (hC : Convex ℝ C) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a r ⊆ C) : HasEulerChar ↥(C \ {a}) 0 := by
  refine hasEulerChar_radial hr (fun h ↦ h.2 rfl)
    (fun z hz ↦ ⟨hball (sphere_subset_closedBall hz), fun h ↦ ne_of_mem_sphere hz hr.ne' h⟩)
    fun z hz s ↦ ?_
  have hne : z - a ≠ 0 := sub_ne_zero.2 hz.2
  have hpos : 0 < (1 - (s : ℝ)) + s * (r / ‖z - a‖) := by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]; simp
    · have := mul_pos h (div_pos hr (norm_pos_iff.2 hne))
      linarith [s.2.2]
  refine ⟨?_, fun h ↦ (smul_ne_zero hpos.ne' hne) (by simpa using h)⟩
  rw [show a + ((1 - (s : ℝ)) + s * (r / ‖z - a‖)) • (z - a) =
    (1 - (s : ℝ)) • z + (s : ℝ) • (a + (r / ‖z - a‖) • (z - a)) by module]
  refine hC hz.1 (hball ?_) (by linarith [s.2.2]) s.2.1 (by ring)
  rw [mem_closedBall, dist_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]

/-- The plane without `1` and `-1` has Euler characteristic `-1`. -/
theorem hasEulerChar_plane_two_punctures : HasEulerChar ↥({1, -1}ᶜ : Set ℂ) (-1) := by
  let U := {z : ℂ | z.re < 1 / 2} \ {-1}
  let V := {z : ℂ | -1 / 2 < z.re} \ {1}
  have hUs : U ⊆ {1, -1}ᶜ := fun z hz ↦ by
    rintro (rfl | h)
    · exact absurd hz.1 (by norm_num)
    · exact hz.2 h
  have hVs : V ⊆ {1, -1}ᶜ := fun z hz ↦ by
    rintro (h | rfl)
    · exact hz.2 h
    · exact absurd hz.1 (by norm_num)
  have hU : HasEulerChar U 0 :=
    hasEulerChar_punctured (convex_halfSpace_re_lt _) one_pos fun z hz ↦ by
      have := (abs_re_le_norm (z - -1)).trans ((dist_eq _ _).symm.trans_le (mem_closedBall.1 hz))
      rw [abs_le] at this
      simp at this ⊢
      linarith
  have hV : HasEulerChar V 0 :=
    hasEulerChar_punctured (convex_halfSpace_re_gt _) one_pos fun z hz ↦ by
      have := (abs_re_le_norm (z - 1)).trans ((dist_eq _ _).symm.trans_le (mem_closedBall.1 hz))
      rw [abs_le] at this
      simp at this ⊢
      linarith
  have hstrip : U ∩ V = {z : ℂ | z.re < 1 / 2} ∩ {z : ℂ | -1 / 2 < z.re} := by
    refine Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩⟩
    · rintro rfl; exact absurd h.2 (by norm_num)
    · rintro rfl; exact absurd h.1 (by norm_num)
  have hI : HasEulerChar ↥(U ∩ V) 1 := by
    have := ((convex_halfSpace_re_lt (1 / 2 : ℝ)).inter
      (convex_halfSpace_re_gt (-1 / 2 : ℝ))).contractibleSpace ⟨0, by norm_num⟩
    exact hasEulerChar_of_contractible.of_homeomorph (Homeomorph.setCongr hstrip.symm)
  have h := HasEulerChar.of_cover (X := ↥({1, -1}ᶜ : Set ℂ)) (U := Subtype.val ⁻¹' U)
    (V := Subtype.val ⁻¹' V)
    (((isOpen_lt continuous_re continuous_const).sdiff isClosed_singleton).preimage
      continuous_subtype_val)
    (((isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton).preimage
      continuous_subtype_val)
    (eq_univ_of_forall fun ⟨z, hz⟩ ↦ by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      rcases lt_or_ge z.re (1 / 2) with h | h
      · exact Or.inl ⟨h, hz.2⟩
      · exact Or.inr ⟨show -1 / 2 < z.re by linarith, hz.1⟩)
    (hU.of_homeomorph (subsetHomeomorph hUs)) (hV.of_homeomorph (subsetHomeomorph hVs))
    (hI.of_homeomorph (subsetHomeomorph (inter_subset_left.trans hUs)))
  simpa using h

/-- Scaling `w` between `1` and `l` keeps `(1 + l w) / (1 + w)` off the negative real axis, if no
multiple in between is `-1`. -/
theorem ratio_mem_slitPlane {l : ℝ} {w : ℂ}
    (h : ∀ c : ℝ, min 1 l ≤ c → c ≤ max 1 l → 1 + (c : ℂ) * w ≠ 0) :
    (1 + (l : ℂ) * w) / (1 + w) ∈ slitPlane := by
  by_contra hq
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hq
  set q := (1 + (l : ℂ) * w) / (1 + w) with hq'
  have h1 : 1 + w ≠ 0 := by simpa using h 1 (min_le_left _ _) (le_max_left _ _)
  set r := -q.re with hr
  have hqr : q = -(r : ℂ) := Complex.ext (by simp [hr]) (by simp [hq.2])
  have hr0 : 0 ≤ r := by linarith [hq.1]
  rw [hq', div_eq_iff h1] at hqr
  have hden : (1 : ℂ) + r ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]
    linarith
  refine h ((l + r) / (1 + r)) ?_ ?_ ?_
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [min_le_left 1 l, min_le_right 1 l]
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [le_max_left 1 l, le_max_right 1 l]
  · push_cast
    field_simp
    linear_combination hqr

/-- Scaling `z² - 1` shrinks the plane without `1` and `-1` onto the band, fixing it. -/
theorem exists_shrink_pantsBand :
    ∃ H : C(I × ↥({1, -1}ᶜ : Set ℂ), ↥({1, -1}ᶜ : Set ℂ)), (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x) : ℂ) ∈ Manifold.PantsDomain.band) ∧
      ∀ x : ↥({1, -1}ᶜ : Set ℂ), (x : ℂ) ∈ Manifold.PantsDomain.band → H (1, x) = x := by
  set U : Set ℂ := {1, -1}ᶜ
  have hw : ∀ {z : ℂ}, z ∈ U ↔ z ^ 2 - 1 ≠ 0 := fun {z} ↦ by
    rw [sub_ne_zero, Ne, sq_eq_one_iff]; simp [U]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  let cl : ℝ → ℝ := fun x ↦ max (Real.exp (-1)) (min (Real.exp 1) x)
  have hcl : ∀ x, Real.exp (-1) ≤ cl x ∧ cl x ≤ Real.exp 1 := fun x ↦
    ⟨le_max_left _ _, max_le (hlt.trans hgt).le (min_le_left _ _)⟩
  have hfix : ∀ x, Real.exp (-1) ≤ x → x ≤ Real.exp 1 → cl x = x := fun x h₁ h₂ ↦ by
    simp [cl, h₁, h₂]
  let lam : I → ℂ → ℝ := fun s w ↦ (1 - (s : ℝ)) + s * (cl ‖w‖ / ‖w‖)
  have hlam : ∀ s w, w ≠ 0 → 0 < lam s w := fun s w hw ↦ by
    rcases eq_or_lt_of_le s.2.1 with h | h
    · simp [lam, ← h]
    · have := mul_pos h (div_pos ((Real.exp_pos _).trans_le (hcl ‖w‖).1) (norm_pos_iff.2 hw))
      simp only [lam]
      linarith [s.2.2]
  -- no multiple between is `-1`
  have hseg : ∀ s w, w ≠ 0 → 1 + w ≠ 0 → ∀ c : ℝ, min 1 (lam s w) ≤ c → c ≤ max 1 (lam s w) →
      1 + (c : ℂ) * w ≠ 0 := fun s w hw0 hw1 c hc₁ hc₂ h0 ↦ by
    have hn : |c| * ‖w‖ = 1 := by
      rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, eq_neg_of_add_eq_zero_right h0, norm_neg,
        norm_one]
    have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hc : 0 < c := lt_of_lt_of_le (lt_min one_pos (hlam s w hw0)) hc₁
    rw [abs_of_pos hc] at hn
    obtain ⟨R, hR⟩ : ∃ R, R = cl ‖w‖ / ‖w‖ := ⟨_, rfl⟩
    have hRw : R * ‖w‖ = cl ‖w‖ := by rw [hR, div_mul_cancel₀ _ hwp.ne']
    have hl : lam s w = 1 + s * (R - 1) := by simp only [lam, ← hR]; ring
    rw [hl] at hc₁ hc₂
    rcases lt_trichotomy ‖w‖ (cl ‖w‖) with hlt' | heq | hgt'
    · have hR1 : 1 < R := by nlinarith
      have : cl ‖w‖ = Real.exp (-1) := by
        simp only [cl] at hlt' ⊢
        rcases le_total (min (Real.exp 1) ‖w‖) (Real.exp (-1)) with h | h
        · exact max_eq_left h
        · rw [max_eq_right h] at hlt'; linarith [min_le_right (Real.exp 1) ‖w‖]
      have : c ≤ R := hc₂.trans (max_le hR1.le (by nlinarith [s.2.2]))
      nlinarith
    · have hR1 : R = 1 := by rw [hR, ← heq, div_self hwp.ne']
      subst hR1
      simp at hc₁ hc₂
      obtain rfl : c = 1 := le_antisymm hc₂ hc₁
      simp at h0
      exact hw1 h0
    · have hR1 : R < 1 := by nlinarith
      have : cl ‖w‖ = Real.exp 1 := by
        simp only [cl] at hgt' ⊢
        rcases le_total (Real.exp 1) ‖w‖ with h | h
        · rw [min_eq_left h, max_eq_right (hlt.trans hgt).le]
        · rw [min_eq_right h] at hgt'; linarith [le_max_right (Real.exp (-1)) ‖w‖]
      have : R ≤ c := le_trans (le_min hR1.le (by nlinarith [s.2.2])) hc₁
      nlinarith
  let f : I × ℂ → ℂ := fun p ↦
    p.2 * ((1 + (lam p.1 (p.2 ^ 2 - 1) : ℂ) * (p.2 ^ 2 - 1)) / (1 + (p.2 ^ 2 - 1))) ^ (2⁻¹ : ℂ)
  have hone : ∀ {z : ℂ}, z ≠ 0 → 1 + (z ^ 2 - 1) ≠ 0 := fun {z} hz ↦ by simpa using hz
  classical
  let g : I × ℂ → ℂ := fun p ↦ if p.2 = 0 then 0 else f p
  have hband : ∀ s {z : ℂ}, Real.exp (-1) ≤ ‖z ^ 2 - 1‖ → ‖z ^ 2 - 1‖ ≤ Real.exp 1 →
      g (s, z) = z := fun s z h₁ h₂ ↦ by
    by_cases hz : z = 0
    · simp [g, hz]
    · have hn : ‖z ^ 2 - 1‖ ≠ 0 := ((Real.exp_pos _).trans_le h₁).ne'
      have h1 : lam s (z ^ 2 - 1) = 1 := by
        simp only [lam]
        rw [hfix _ h₁ h₂, div_self hn]
        ring
      simp only [g, hz, if_false, f, h1, ofReal_one, one_mul, div_self (hone hz), one_cpow,
        mul_one]
  have hsq : ∀ s {z : ℂ}, z ∈ U →
      g (s, z) ^ 2 - 1 = (lam s (z ^ 2 - 1) : ℂ) * (z ^ 2 - 1) := fun s z hz ↦ by
    by_cases h0 : z = 0
    · subst h0
      simp [g, lam, hfix 1 hlt.le hgt.le]
    · simp only [g, h0, if_false, f, mul_pow]
      have := cpow_nat_inv_pow ((1 + (lam s (z ^ 2 - 1) : ℂ) * (z ^ 2 - 1)) / (1 + (z ^ 2 - 1)))
        two_ne_zero
      push_cast at this
      rw [this]
      field_simp [hone h0]
      ring
  have hmem : ∀ p : I × U, g (p.1, (p.2 : ℂ)) ∈ U := fun ⟨s, z, hz⟩ ↦ hw.2 <| by
    rw [hsq s hz]
    exact mul_ne_zero (ofReal_ne_zero.2 (hlam _ _ (hw.1 hz)).ne') (hw.1 hz)
  have hcont : Continuous fun p : I × U ↦ g (p.1, (p.2 : ℂ)) := by
    refine continuous_iff_continuousAt.2 fun ⟨s, z, hz⟩ ↦ ?_
    by_cases h0 : z = 0
    · subst h0
      have hO : ∀ᶠ p : I × U in 𝓝 (s, ⟨0, hz⟩), ‖(p.2 : ℂ) ^ 2 - 1‖ ∈
          Ioo (Real.exp (-1)) (Real.exp 1) :=
        ((by fun_prop : Continuous fun p : I × U ↦ ‖(p.2 : ℂ) ^ 2 - 1‖).continuousAt).eventually_mem
          (isOpen_Ioo.mem_nhds (by simp [hlt, hgt]))
      exact ContinuousAt.congr (f := fun p : I × U ↦ (p.2 : ℂ)) (by fun_prop)
        (hO.mono fun p hp ↦ (hband p.1 hp.1.le hp.2.le).symm)
    · have hne : ∀ᶠ p : I × U in 𝓝 (s, ⟨z, hz⟩), (p.2 : ℂ) ≠ 0 :=
        ((by fun_prop : Continuous fun p : I × U ↦ (p.2 : ℂ)).continuousAt).eventually_ne h0
      refine ContinuousAt.congr (f := fun p : I × U ↦ f (p.1, (p.2 : ℂ))) ?_
        (hne.mono fun p hp ↦ (if_neg hp).symm)
      have hwp : Continuous fun p : I × U ↦ (p.2 : ℂ) ^ 2 - 1 := by fun_prop
      have hlamc : Continuous fun p : I × U ↦ lam p.1 ((p.2 : ℂ) ^ 2 - 1) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (((continuous_const.max (continuous_const.min hwp.norm))).div hwp.norm
              fun p ↦ norm_ne_zero_iff.2 (hw.1 p.2.2)))
      refine (continuous_subtype_val.comp continuous_snd).continuousAt.mul ?_
      refine ContinuousAt.cpow (ContinuousAt.div ?_ ?_ (hone h0)) continuousAt_const
        (ratio_mem_slitPlane (hseg _ _ (hw.1 hz) (hone h0)))
      · exact (continuous_const.add
          ((continuous_ofReal.comp hlamc).mul hwp)).continuousAt
      · exact (continuous_const.add hwp).continuousAt
  have h0' : ∀ x : U, g (0, (x : ℂ)) = x := fun x ↦ by
    obtain ⟨z, hz⟩ := x
    by_cases h0 : z = 0
    · simp [g, h0]
    · show g (0, z) = z
      simp [g, h0, f, lam]
  have h1' : ∀ x : U, g (1, (x : ℂ)) ∈ Manifold.PantsDomain.band := fun x ↦ by
    show g (1, (x : ℂ)) ∈ Manifold.PantsDomain.band
    have hn : ‖(x : ℂ) ^ 2 - 1‖ ≠ 0 := norm_ne_zero_iff.2 (hw.1 x.2)
    show Real.exp (-1) ≤ _ ∧ _ ≤ Real.exp 1
    rw [hsq 1 x.2, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (hlam 1 _ (hw.1 x.2))]
    simpa [lam, div_mul_cancel₀ _ hn] using hcl _
  exact ⟨⟨fun p ↦ ⟨g (p.1, (p.2 : ℂ)), hmem p⟩, hcont.subtype_mk _⟩, fun x ↦ Subtype.ext (h0' x),
    h1', fun x hx ↦ Subtype.ext (hband 1 hx.1 hx.2)⟩

/-- The pair of pants has Euler characteristic `-1`. -/
theorem hasEulerChar_pantsBand : HasEulerChar Manifold.PantsDomain.band (-1) := by
  obtain ⟨H, h₀, h₁, h⟩ := exists_shrink_pantsBand
  obtain ⟨e⟩ := exists_homotopyEquiv_of_shrink (A := Manifold.PantsDomain.band) (U := {1, -1}ᶜ)
    (fun z hz ↦ by
      rintro (rfl | rfl) <;> · have := hz.1; norm_num at this; linarith [Real.exp_pos (-1)])
    H h₀ h₁ h
  exact hasEulerChar_plane_two_punctures.of_homotopyEquiv e.symm

end Canon.TQFT

end
