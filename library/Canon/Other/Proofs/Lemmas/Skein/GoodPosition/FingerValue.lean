import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slices
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel
import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback

/-!
# The two sides of a finger

A tangle that is straight about one level except for one finger turning at it has the same value at
the levels half the width of the finger to either side: moved to the zero level, the two levels give
the pair of the finger.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The places at the level `x` of straight strands at `τ` and a finger with arms at `p ± ρ (1 - i)`
that turns at the level zero and goes to the side `δ`. -/
def fingerPlaces {N : ℕ} (w ρ : ℝ) (p : ℂ) (δ : ℤˣ) (τ : Fin N → ℂ) (x : ℝ) : Set ℂ :=
  {P | (∃ j, P = τ j) ∨ ∃ s : ℝ, x = (δ : ℤ) * w * (s ^ 2 / 2) ∧
    P = p + (4 * turnWidth (2 * s) * ρ : ℝ) * (1 - Complex.I)}

/-- The framed coordinates of upright points at the levels in `Icc a c` and the places `M`. -/
def uprightPart (a c : ℝ) (M : ℝ → Set ℂ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {z | ∃ x ∈ Icc a c, ∃ P ∈ M x, z = ((x, P), (0, Complex.I))}

/-- Beyond the turn the places of the finger are those of its arms. -/
lemma fingerPlaces_eq {N : ℕ} {w ρ : ℝ} (hw : 0 < w) (p : ℂ) (δ : ℤˣ) (τ : Fin N → ℂ) {x y : ℝ}
    (h : ((δ : ℤ) * x < 0 ∧ (δ : ℤ) * y < 0) ∨
      (w / 8 ≤ (δ : ℤ) * x ∧ w / 8 ≤ (δ : ℤ) * y)) :
    fingerPlaces w ρ p δ τ x = fingerPlaces w ρ p δ τ y := by
  suffices H : ∀ x y : ℝ, ((δ : ℤ) * x < 0 ∧ (δ : ℤ) * y < 0) ∨
      (w / 8 ≤ (δ : ℤ) * x ∧ w / 8 ≤ (δ : ℤ) * y) →
      fingerPlaces w ρ p δ τ x ⊆ fingerPlaces w ρ p δ τ y from
    (H x y h).antisymm (H y x (h.imp And.symm And.symm))
  intro x y h P hP
  rcases hP with hP | ⟨s, hx, hP⟩
  · exact .inl hP
  have hsq : ((δ : ℤ) : ℝ) * (δ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hx' : ((δ : ℤ) : ℝ) * x = w * (s ^ 2 / 2) := by
    rw [hx, ← mul_assoc, ← mul_assoc, hsq, one_mul]
  rcases h with ⟨h, -⟩ | ⟨h, h'⟩
  · nlinarith
  have hs : 1 / 2 ≤ |s| := by
    by_contra hlt
    nlinarith [mul_pos hw (show (0 : ℝ) < 1 / 4 - s ^ 2 by nlinarith [sq_abs s, abs_nonneg s])]
  set t := Real.sqrt (2 * ((δ : ℤ) * y) / w)
  have ht : 1 / 2 ≤ t := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hw).2 (by linarith))
  have ht2 : t ^ 2 = 2 * ((δ : ℤ) * y) / w :=
    Real.sq_sqrt (div_nonneg (by linarith) hw.le)
  have hy : ∀ u : ℝ, u ^ 2 = t ^ 2 → y = (δ : ℤ) * w * (u ^ 2 / 2) := fun u hu => by
    rw [hu, ht2]
    field_simp
    linear_combination -y * hsq
  rcases le_abs.1 hs with hs | hs
  · refine .inr ⟨t, hy t rfl, ?_⟩
    rw [hP, turnWidth_of_ge (by linarith), turnWidth_of_ge (by linarith)]
  · refine .inr ⟨-t, hy _ (neg_sq t), ?_⟩
    rw [hP, turnWidth_of_le (by linarith), turnWidth_of_le (by linarith)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] [DecidableEq ι] {b : ι → LevelBand F}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {e : ι}

variable (hb) in
/-- A shift of one band moves upright points over the band along their levels. -/
lemma framedMap_point_upright (σ : LevelShift) (x : ℝ) (P : ℂ) :
    framedMap (bandsDiffeomorph hb (singleShift e σ)) ((b e).point ((x, P), (0, Complex.I))) =
      (b e).point ((σ.toFun x, P), (0, Complex.I)) := by
  have hr : ((b e).point ((x, P), (0, Complex.I))).proj.1 ∈ (b e).range := ⟨_, rfl⟩
  refine ((b e).point_coords ?_).symm.trans ?_
  · exact (bandsMap_mem_range_iff hb fun i => (singleShift e σ i).toFun).2 hr
  · rw [coords_framedMap hb _ hr, (b e).coords_point]
    simp [singleShift]

variable (hb) in
/-- A shift of one band fixes the framed points off the strip of its moved levels. -/
lemma framedMap_singleShift_eq_self (σ : LevelShift) {p : FramedPoint F}
    (hp : p.proj.1 ∈ (b e).range → (b e).level p.proj.1 ∉ Icc σ.lower σ.upper) :
    framedMap (bandsDiffeomorph hb (singleShift e σ)) p = p := by
  by_cases h : ∃ i, p.proj.1 ∈ (b i).range
  · obtain ⟨i, hi⟩ := h
    refine ((b i).point_coords ?_).symm.trans ?_
    · exact (bandsMap_mem_range_iff hb fun i => (singleShift e σ i).toFun).2 hi
    rw [coords_framedMap hb _ hi]
    refine Eq.trans ?_ ((b i).point_coords hi)
    have hfix : (singleShift e σ i).toFun =ᶠ[𝓝 ((b i).coords p).1.1] id := by
      by_cases hie : i = e
      · subst hie
        simp only [singleShift, update_self]
        exact (isClosed_Icc.isOpen_compl.eventually_mem (hp hi)).mono fun x hx => σ.eq_self x hx
      · rw [singleShift, update_of_ne hie]
        exact .rfl
    rw [hfix.deriv_eq, hfix.self_of_nhds, deriv_id, one_mul]
    rfl
  · exact framedMap_eq_self hb _ fun i hi => h ⟨i, (b i).strip_subset_range _ _ hi⟩

variable (hb) in
/-- The upright points of a strip, moved by a shift, are those of the moved strip. -/
lemma image_uprightPart (σ : LevelShift) {S : Set (FramedPoint F)} {a c a' c' : ℝ} {M : ℝ → Set ℂ}
    (hS : {q ∈ S | q.proj.1 ∈ (b e).strip a c} = (b e).point '' uprightPart a c M)
    (ha : σ.toFun a ≤ a') (hc : c' ≤ σ.toFun c) :
    {q ∈ framedMap (bandsDiffeomorph hb (singleShift e σ)) '' S |
        q.proj.1 ∈ (b e).strip a' c'} =
      (b e).point '' uprightPart a' c' fun z => M (σ.inverse z) := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hm⟩
    obtain ⟨hr', hl'⟩ := (b e).mem_strip.1 hm
    have hr : p.proj.1 ∈ (b e).range :=
      (bandsMap_mem_range_iff hb fun i => (singleShift e σ i).toFun).1 hr'
    have hlev : (b e).level (framedMap (bandsDiffeomorph hb (singleShift e σ)) p).proj.1 =
        σ.toFun ((b e).level p.proj.1) := by
      have := congrArg (fun z => z.1.1) (coords_framedMap hb (singleShift e σ) hr)
      simp only [singleShift, update_self] at this
      exact this
    rw [hlev] at hl'
    have hmem : p ∈ {q ∈ S | q.proj.1 ∈ (b e).strip a c} :=
      ⟨hp, (b e).mem_strip.2 ⟨hr, σ.strictMono.le_iff_le.1 (ha.trans hl'.1),
        σ.strictMono.le_iff_le.1 (hl'.2.trans hc)⟩⟩
    rw [hS] at hmem
    obtain ⟨_, ⟨x, -, P, hP, rfl⟩, rfl⟩ := hmem
    rw [show (b e).level ((b e).point ((x, P), (0, Complex.I))).proj.1 = x from
      (b e).level_toFun _] at hl'
    exact ⟨_, ⟨σ.toFun x, hl', P,
      by show P ∈ M (σ.inverse (σ.toFun x)); rw [σ.inverse_apply]; exact hP, rfl⟩,
      (framedMap_point_upright hb σ x P).symm⟩
  · rintro ⟨_, ⟨z, hz, P, hP, rfl⟩, rfl⟩
    refine ⟨⟨(b e).point ((σ.inverse z, P), (0, Complex.I)), ?_, ?_⟩, ?_⟩
    · refine ((Set.ext_iff.1 hS _).2 ⟨_, ⟨σ.inverse z, ⟨?_, ?_⟩, P, hP, rfl⟩, rfl⟩).1
      · exact σ.strictMono.le_iff_le.1 (by rw [σ.apply_inverse]; exact ha.trans hz.1)
      · exact σ.strictMono.le_iff_le.1 (by rw [σ.apply_inverse]; exact hz.2.trans hc)
    · rw [framedMap_point_upright hb σ, σ.apply_inverse]
    · rw [(b e).proj_point]
      exact (b e).mem_strip.2 ⟨⟨_, rfl⟩, by simpa [LevelBand.thick, LevelBand.level_toFun] using hz⟩

variable {V : Type*} {v : StatedTangle F → V} (hP : IsStepInvariant b v)
  (hS : IsSliceInvariant b v)
include hP hS

/-- **Finger**: there is a constant `c` such that a tangle straight over the levels within `L` of
`m` except for a finger of width at most `c L` turning at `m` has one value at the two levels half
that width away from `m`. -/
theorem exists_levelValue_eq_of_finger : ∃ c > (0 : ℝ), ∀ (α : StatedTangle F) (m L w ρ : ℝ) (p : ℂ)
    (δ : ℤˣ) (N : ℕ) (τ : Fin N → ℂ), 0 < w → w ≤ c * L → IsWindow ρ p τ →
    IsAdmissible b (update (fun _ => 0) e (m - (δ : ℤ) * w / 2)) α.strands →
    IsAdmissible b (update (fun _ => 0) e (m + (δ : ℤ) * w / 2)) α.strands →
    {q ∈ α.support | q.proj.1 ∈ (b e).strip (m - L) (m + L)} = (b e).point ''
      uprightPart (m - L) (m + L) (fun x => fingerPlaces w ρ p δ τ (x - m)) →
    levelValue hb v (update (fun _ => 0) e (m - (δ : ℤ) * w / 2)) α =
      levelValue hb v (update (fun _ => 0) e (m + (δ : ℤ) * w / 2)) α := by
  obtain ⟨C, hC, hshift⟩ := LevelShift.exists_forall_exists_translate
  refine ⟨1 / (16 * (C + 1)), by positivity,
    fun α m L w ρ p δ N τ hw hwL hwin hA₁ hA₂ hlocal => ?_⟩
  have hL : 16 * (C + 1) * w ≤ L := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hwL
    linarith
  have hCw : 0 ≤ C * w := by positivity
  have hd1 : ((δ : ℤ) : ℝ) = 1 ∨ ((δ : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or δ with h | h <;> simp [h]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (δ : ℤ) * w := ⟨_, rfl⟩
  have hdabs : |d| = w := by rcases hd1 with h | h <;> simp [hd, h, abs_of_pos hw]
  obtain ⟨hdl, hdu⟩ := abs_le.1 hdabs.le
  -- the shift to the lower level and the shift between the two levels
  obtain ⟨σ, hσ⟩ := LevelShift.exists_translate (m - d / 2) 0 (W := L) (by linarith)
  obtain ⟨ζ, hζ, hζl, hζu⟩ := hshift 0 (-d) w (2 * w) hw (by linarith)
  simp only [sub_zero, abs_neg, hdabs, zero_sub, zero_add] at hζl hζu hζ
  have hbig : L / 2 ≥ 2 * (2 * (C * w) + w + 2 * w) + w := by linarith
  have hζin : ∀ x ∈ Icc (-(2 * w)) (2 * w), ζ.toFun x = x - d := fun x hx => by
    rw [hζ x hx]; ring
  have hfix : ∀ x, (x < -(2 * (2 * (C * w) + w + 2 * w)) ∨ 2 * (2 * (C * w) + w + 2 * w) < x) →
      ζ.toFun x = x := fun x hx => ζ.eq_self x fun hm => by
    rcases hx with hx | hx <;> linarith [hm.1, hm.2]
  have hfL : ζ.toFun (-(L / 2)) = -(L / 2) ∧ ζ.toFun (L / 2) = L / 2 :=
    ⟨hfix _ (.inl (by linarith)), hfix _ (.inr (by linarith))⟩
  have hσin : ∀ z ∈ Icc (-(L / 2)) (L / 2), σ.inverse z = z + (m - d / 2) := fun z hz => by
    have := hσ (z + (m - d / 2)) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [show z + (m - d / 2) + (0 - (m - d / 2)) = z by ring] at this
    conv_lhs => rw [← this]
    exact σ.inverse_apply _
  set u : ι → LevelShift := fun i => (singleShift e ζ i).comp (singleShift e σ i)
  have hu₁ : ∀ i, (singleShift e σ i).toFun (update (fun _ => (0 : ℝ)) e (m - d / 2) i) = 0 :=
    fun i => by
      by_cases hi : i = e
      · subst hi
        simp [singleShift, hσ (m - d / 2) ⟨by linarith, by linarith⟩]
      · simp [singleShift, hi, LevelShift.refl]
  have hu₂ : ∀ i, (u i).toFun (update (fun _ => (0 : ℝ)) e (m + d / 2) i) = 0 := fun i => by
    by_cases hi : i = e
    · subst hi
      simp [u, singleShift, LevelShift.comp,
        hσ (m + d / 2) ⟨by linarith, by linarith⟩, hζin d ⟨by linarith, by linarith⟩,
        show m + d / 2 + (d / 2 - m) = d by ring]
    · simp [u, singleShift, hi, LevelShift.refl, LevelShift.comp]
  set A₁ := α.map (bandsDiffeomorph hb (singleShift e σ))
  set A₂ := α.map (bandsDiffeomorph hb u)
  have hadm₁ : IsAdmissible b (fun _ => 0) A₁.strands := by
    have := isAdmissible_map hb (singleShift e σ) hA₁
    simpa only [← hd, hu₁] using this
  have hadm₂ : IsAdmissible b (fun _ => 0) A₂.strands := by
    have := isAdmissible_map hb u hA₂
    simpa only [← hd, hu₂] using this
  simp only [← hd] at hA₁ hA₂ ⊢
  rw [levelValue_eq hP hA₁ _ hu₁, levelValue_eq hP hA₂ _ hu₂]
  -- the supports
  set M : ℝ → Set ℂ := fun x => fingerPlaces w ρ p δ τ (x - d / 2)
  have hS₁ : ∀ a c, -(L / 2) ≤ a → c ≤ L / 2 →
      {q ∈ A₁.support | q.proj.1 ∈ (b e).strip a c} = (b e).point '' uprightPart a c M := by
    intro a c ha hc
    rw [StatedTangle.support_map, image_uprightPart hb σ hlocal (a' := a) (c' := c) ?_ ?_]
    · congr 1
      ext z
      refine exists_congr fun x => and_congr_right fun hx => ?_
      dsimp only
      rw [hσin x ⟨ha.trans hx.1, hx.2.trans hc⟩,
        show x + (m - d / 2) - m = x - d / 2 by ring]
    · refine le_trans ?_ ha
      calc σ.toFun (m - L) ≤ σ.toFun (m - d / 2 - L / 2) := σ.strictMono.monotone (by linarith)
        _ = -(L / 2) := by rw [hσ _ ⟨by linarith, by linarith⟩]; ring
    · refine hc.trans ?_
      calc L / 2 = σ.toFun (m - d / 2 + L / 2) := by
            rw [hσ _ ⟨by linarith, by linarith⟩]; ring
        _ ≤ σ.toFun (m + L) := σ.strictMono.monotone (by linarith)
  have hsupp : A₂.support = framedMap (bandsDiffeomorph hb (singleShift e ζ)) '' A₁.support := by
    rw [StatedTangle.support_map, StatedTangle.support_map, image_image]
    simp only [framedMap_comp, u]
  have hS₂ : ∀ a c, -(L / 2) ≤ a → c ≤ L / 2 → {q ∈ A₂.support | q.proj.1 ∈ (b e).strip a c} =
      (b e).point '' uprightPart a c fun z => M (ζ.inverse z) := fun a c ha hc => by
    rw [hsupp]
    exact image_uprightPart hb ζ (hS₁ _ _ le_rfl le_rfl) (hfL.1.trans_le ha) (hc.trans hfL.2.ge)
  have hsame : ∀ z ∈ Icc (-(L / 2)) (L / 2), z ∉ Icc (-w) w → M (ζ.inverse z) = M z := by
    intro z _ hzw
    refine fingerPlaces_eq hw p δ τ ?_
    set x := ζ.inverse z
    have hzx : ζ.toFun x = z := ζ.apply_inverse z
    have hm : ∀ t, t ∈ Icc (-(2 * w)) (2 * w) → (x ≤ t → z ≤ t - d) ∧ (t ≤ x → t - d ≤ z) :=
      fun t ht => ⟨fun h => by rw [← hzx, ← hζin t ht]; exact ζ.strictMono.monotone h,
        fun h => by rw [← hzx, ← hζin t ht]; exact ζ.strictMono.monotone h⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hzw
    rcases hd1 with h | h <;> simp only [hd, h, one_mul, neg_mul, sub_neg_eq_add] at hm ⊢ <;>
      rcases hzw with hz | hz
    · refine .inl ⟨?_, by linarith⟩
      by_contra hge
      linarith [(hm 0 ⟨by linarith, by linarith⟩).2 (by linarith)]
    · refine .inr ⟨?_, by linarith⟩
      by_contra hlt
      linarith [(hm (2 * w) ⟨by linarith, le_rfl⟩).1 (by linarith)]
    · refine .inr ⟨?_, by linarith⟩
      by_contra hlt
      linarith [(hm (-(2 * w)) ⟨le_rfl, by linarith⟩).2 (by linarith)]
    · refine .inl ⟨?_, by linarith⟩
      by_contra hge
      linarith [(hm 0 ⟨by linarith, by linarith⟩).1 (by linarith)]
  have hpart : ∀ (l : ℝ) (K : ℝ → Set ℂ),
      (∀ z ∈ Icc (-w) w, K z = fingerPlaces w ρ p δ τ (z - (δ : ℤ) * w * l)) →
      straightPart w τ ∪ fingerPart w ρ p δ l = uprightPart (-w) w K := by
    intro l K hK
    ext q
    constructor
    · rintro (⟨j, x, hx, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨x, hx, τ j, by rw [hK x hx]; exact .inl ⟨j, rfl⟩, rfl⟩
      · refine ⟨_, hs, _, ?_, rfl⟩
        rw [hK _ hs]
        exact .inr ⟨s, by ring, rfl⟩
    · rintro ⟨x, hx, P, hP', rfl⟩
      rw [hK x hx] at hP'
      rcases hP' with ⟨j, rfl⟩ | ⟨s, hs, rfl⟩
      · exact .inl ⟨j, x, hx, rfl⟩
      · have hx' : x = (δ : ℤ) * w * (l + s ^ 2 / 2) := by linear_combination hs
        exact .inr ⟨s, hx' ▸ hx, by rw [← hx']⟩
  refine (hS.finger e A₂ A₁ w ρ p δ N τ hwin hadm₂ hadm₁ ⟨hw, ?_, ?_, ?_, ?_⟩).symm
  · -- outside
    have key : ∀ q : FramedPoint F, q.proj.1 ∉ (b e).strip (-w) w →
        (q ∈ A₂.support ↔ q ∈ A₁.support) := by
      intro q hq
      by_cases hin : q.proj.1 ∈ (b e).strip (-(L / 2)) (L / 2)
      · have h₁ := Set.ext_iff.1 (hS₁ _ _ le_rfl le_rfl) q
        have h₂ := Set.ext_iff.1 (hS₂ _ _ le_rfl le_rfl) q
        simp only [mem_ofPred_eq, hin, and_true] at h₁ h₂
        rw [h₁, h₂]
        constructor <;> rintro ⟨_, ⟨z, hz, P, hP', rfl⟩, rfl⟩ <;>
          refine ⟨_, ⟨z, hz, P, ?_, rfl⟩, rfl⟩ <;>
          have hzw : z ∉ Icc (-w) w := fun hm => hq ((b e).mem_strip.2 ⟨⟨_, rfl⟩,
            by simpa [LevelBand.proj_point, LevelBand.thick, LevelBand.level_toFun] using hm⟩)
        · show P ∈ M _
          rwa [← hsame z hz hzw]
        · show P ∈ M _
          rwa [hsame z hz hzw]
      · have hfix' : framedMap (bandsDiffeomorph hb (singleShift e ζ)) q = q :=
          framedMap_singleShift_eq_self hb ζ fun hr hm => hin ((b e).mem_strip.2
            ⟨hr, by linarith [hm.1], by linarith [hm.2]⟩)
        rw [hsupp]
        refine ⟨fun ⟨p', hp', he⟩ => ?_, fun hq' => ⟨q, hq', hfix'⟩⟩
        have hinj := congrArg (framedMap (bandsDiffeomorph hb (singleShift e ζ)).symm)
          (he.trans hfix'.symm)
        have hl : ∀ r, framedMap (bandsDiffeomorph hb (singleShift e ζ)).symm
            (framedMap (bandsDiffeomorph hb (singleShift e ζ)) r) = r :=
          fun r => framedMap_symm_apply (bandsDiffeomorph hb (singleShift e ζ)).symm r
        rw [hl, hl] at hinj
        exact hinj ▸ hp'
    exact Set.ext fun q => ⟨fun ⟨h₁, h₂⟩ => ⟨(key q h₂).1 h₁, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨(key q h₂).2 h₁, h₂⟩⟩
  · -- ends
    rw [StatedTangle.statedEnds_map, StatedTangle.statedEnds_map]
    refine image_congr fun q hq => ?_
    obtain ⟨⟨i, u'⟩, rfl⟩ := hq
    have hout : ∀ i', ((α.endPoint (i, u')).proj.1) ∉ (b i').range := fun i' hr =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ((b i').isInteriorPoint hr)
        (α.toTangle.isTangleBand.end_boundary i u')
    exact Prod.ext (Prod.ext ((bandsMap_of_notMem (fun i => (u i).toFun) hout).trans
      (bandsMap_of_notMem (fun i => (singleShift e σ i).toFun) hout).symm) rfl) rfl
  · -- left
    rw [hS₂ _ _ (by linarith) (by linarith),
      hpart (-(1 / 2)) (fun z => M (ζ.inverse z)) fun z hz => ?_]
    have : ζ.inverse z = z + d := by
      conv_lhs => rw [show z = z + d - d by ring,
        ← hζin (z + d) ⟨by linarith [hz.1], by linarith [hz.2]⟩]
      exact ζ.inverse_apply _
    simp only [M, this, ← hd]
    ring_nf
  · -- right
    rw [hS₁ _ _ (by linarith) (by linarith), hpart (1 / 2) M fun z _ => ?_]
    simp only [M, ← hd]
    ring_nf

end Canon.Skein
