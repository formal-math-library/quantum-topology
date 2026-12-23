/-
The twist along the circle over a gap of the standard surface, on the fundamental group.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CrossingStep
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles

/-!
# Twists along the circles over the gaps

The circle over the gap before a hole meets the axis only in the two ends of the segment of that
gap. The twist along a thin band about it fixes all crossings but those of this segment. The
crossing of the segment on the upper sheet gets multiplied by a power of the loop along the
circle, which is the product of the two loops across the neighbouring holes.

## Main result

* `Canon.StandardSurface.exists_gapBand`: a band about the circle with the action of its twists.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold ContDiff Real
open Path.Homotopic.Quotient (mk)
open Surface.DehnLickorish (tiedHom tiedHom_apply tied)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

variable (g) in
/-- The points off the vertical plane over a gap, by the margin `η`. -/
def offGap (k : ℕ) (η : ℝ) : Set (Surface g) :=
  {p | η ≤ |incl p 1| ∨ incl p 0 ≤ 3 * (k : ℝ) ∨ (k < g ∧ 3 * (k : ℝ) + 3 ≤ incl p 0)}

/-- The absolute value of a sign is one. -/
theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> simp [sign]

/-- A point of the planar region is joined to the rim in its vertical line. -/
theorem joinedIn_column {x y : ℝ} {s : Bool} (τ : Bool) (hw : InRegion g (x, y))
    (hy : 0 ≤ sign s * y) :
    JoinedIn (quarter g (s, τ) ∩ {p | incl p 0 = x ∧ |y| ≤ |incl p 1|})
      (lift g true (x, sign s * rim g x)) (lift g τ (x, y)) := by
  have hout : x ^ 2 + y ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by simpa [factor] using hw none
  have hxR : x ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := (le_add_of_nonneg_right (sq_nonneg _)).trans hout
  have h0 : 0 ≤ rim g x := Real.sqrt_nonneg _
  have hyR : |y| ≤ rim g x := Real.abs_le_sqrt (le_sub_iff_add_le'.2 hout)
  have hsy : sign s * y = |y| := by rw [← abs_of_nonneg hy, abs_mul, abs_sign, one_mul]
  let f : I → ℝ := fun t => (1 - (t : ℝ)) * rim g x + t * |y|
  have hf : ∀ t, |y| ≤ f t ∧ f t ≤ rim g x := fun t => by
    constructor <;> simp only [f] <;> nlinarith [t.2.1, t.2.2]
  have habs : ∀ t, |sign s * f t| = f t := fun t => by
    rw [abs_mul, abs_sign, one_mul, abs_of_nonneg ((abs_nonneg y).trans (hf t).1)]
  have hreg : ∀ t, InRegion g (x, sign s * f t) := fun t =>
    inRegion_of_le (w := (x, y)) hw (by simpa [habs] using (hf t).1)
      (by simpa [habs] using (hf t).2)
  refine ⟨{ toFun := fun t => lift g τ (x, sign s * f t)
            continuous_toFun := continuous_lift τ (by fun_prop) hreg
            source' := ?_
            target' := ?_ }, fun t => ?_⟩
  · have hp : profile g !₂[x, sign s * rim g x, 0] = 0 := profile_eq_zero (k := none)
      (by simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 hxR)])
    simp [f, lift, hp]
  · simp only [f, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    rw [← hsy, ← mul_assoc, sign_mul_self, one_mul]
  · refine ⟨lift_mem (q := (s, τ)) (hreg t) ?_, ?_, ?_⟩
    · rw [← mul_assoc, sign_mul_self, one_mul]
      exact (abs_nonneg y).trans (hf t).1
    · simp [incl_lift τ (hreg t)]
    · simpa [incl_lift τ (hreg t), habs] using (hf t).1

/-- A point above or below the axis off the gap is joined to the base point off the gap. -/
theorem joinedIn_offGap {η x y : ℝ} {s : Bool} (τ : Bool) (hw : InRegion g (x, y))
    (hy : 0 ≤ sign s * y) (h : η ≤ |y| ∨ x ≤ 3 * (k : ℝ) ∨ (k < g ∧ 3 * (k : ℝ) + 3 ≤ x))
    (hr : ∀ z, 3 * (k : ℝ) < z → z ≤ x → (k < g → z < 3 * (k : ℝ) + 3) → η ≤ rim g z) :
    JoinedIn (quarter g (s, τ) ∩ offGap g k η) (base g) (lift g τ (x, y)) := by
  have hout : x ^ 2 + y ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by simpa [factor] using hw none
  have hxR : |x| ≤ 3 * (g : ℝ) + 2 := abs_le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hout) (by positivity)
  set R : ℝ := 3 * (g : ℝ) + 2
  let z : I → ℝ := fun t => (1 - (t : ℝ)) * -R + t * x
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hxR
  have hz : ∀ t, -R ≤ z t ∧ z t ≤ x := fun t => by
    constructor <;> simp only [z] <;> nlinarith [t.2.1, t.2.2]
  have hz2 : ∀ t, z t ^ 2 ≤ R ^ 2 := fun t => by
    nlinarith [hz t, hx₂]
  have hrim : JoinedIn (quarter g (s, τ) ∩ offGap g k η) (base g)
      (lift g true (x, sign s * rim g x)) := by
    refine ⟨{ toFun := fun t => lift g true (z t, sign s * rim g (z t))
              continuous_toFun := continuous_lift true (by unfold z rim; fun_prop)
                fun t => inRegion_rim (hz2 t)
              source' := by simpa [z, R] using lift_rim_base (g := g) s
              target' := by simp [z] }, fun t => ?_⟩
    have hreg := inRegion_rim (g := g) (b := s) (hz2 t)
    have hp : profile g !₂[z t, sign s * rim g (z t), 0] = 0 := profile_eq_zero (k := none)
      (by simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 (hz2 t)), R])
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [Path.coe_mk_mk]
    · rw [incl_lift true hreg]
      simp [← mul_assoc, rim, Real.sqrt_nonneg]
    · simp [incl_lift true hreg, hp]
    · simp only [offGap, mem_ofPred_eq, incl_lift true hreg]
      by_cases hk : z t ≤ 3 * (k : ℝ)
      · exact .inr (.inl (by simpa using hk))
      by_cases hk' : k < g ∧ 3 * (k : ℝ) + 3 ≤ z t
      · exact .inr (.inr (by simpa using hk'))
      refine .inl ?_
      have := hr (z t) (not_le.1 hk) (hz t).2 fun hkg => not_le.1 fun e => hk' ⟨hkg, e⟩
      simpa [abs_mul, abs_sign, abs_of_nonneg (show 0 ≤ rim g (z t) from Real.sqrt_nonneg _)]
        using this
  refine hrim.trans ((joinedIn_column τ hw hy).mono fun p hp => ?_)
  · exact ⟨hp.1, by
      rcases h with h | h | h
      · exact .inl (h.trans hp.2.2)
      · exact .inr (.inl (hp.2.1.le.trans h))
      · exact .inr (.inr ⟨h.1, h.2.trans hp.2.1.ge⟩)⟩

/-- A map that fixes a path in each quarter from the base point to a point fixes the switch
there. -/
theorem mapOfEq_switch_of_fixed {f : C(Surface g, Surface g)} (hf : f (base g) = base g)
    {p : Surface g} {q q' : Bool × Bool} (hp : p ∈ quarter g q) (hp' : p ∈ quarter g q')
    {γ γ' : Path (base g) p} (hγ : ∀ t, γ t ∈ quarter g q) (hγ' : ∀ t, γ' t ∈ quarter g q')
    (h : ∀ t, f (γ t) = γ t) (h' : ∀ t, f (γ' t) = γ' t) :
    FundamentalGroup.mapOfEq f hf (switch hp hp') = switch hp hp' := by
  have hfp : f p = p := by simpa using h 1
  have hmove : ∀ (q'' : Bool × Bool) (hq : p ∈ quarter g q'') (δ : Path (base g) p),
      (∀ t, δ t ∈ quarter g q'') → (∀ t, f (δ t) = δ t) →
      mk ((δ.map f.continuous).cast hf.symm hfp.symm) =
        (FundamentalGroup.toPath 1).trans (ray hq) := fun q'' hq δ hδ hδ' => by
    rw [show (δ.map f.continuous).cast hf.symm hfp.symm = δ from Path.ext (funext hδ'),
      mk_eq_ray hq (range_subset_iff.2 hδ)]
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  exact (mapOfEq_switch hf hfp hp hp' (range_subset_iff.2 hγ) (range_subset_iff.2 hγ')
    (hmove q hp γ hγ h) (hmove q' hp' γ' hγ' h')).trans (by rw [inv_one, one_mul, mul_one])

/-- **The gap twist.** The circle over the gap before the `k`-th hole has a thin band whose
twists fix all crossings but that of the segment of the gap on the upper sheet, which they
multiply by powers of the loop along the circle. -/
theorem exists_gapBand (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ (e : ℝ × ℝ → Surface g) (he : IsAnnularBand (𝓡 2) e), range e ⊆ gap g k ∧
      (range fun u : ℝ => e (u, 0)) = gap g k ∩ {p | incl p 1 = 0} ∧
      (∀ u t, SignType.sign (incl (e (u, t)) 1) = SignType.sign t ∧
        SignType.sign (incl (e (u, t)) 2) = SignType.sign (Real.sin (2 * π * u)) ∧
        SignType.sign (gapCentre k - incl (e (u, t)) 0) =
          SignType.sign (Real.cos (2 * π * u))) ∧
      ∀ n : ℤ, ∃ hb : Band.twist e n (base g) = base g,
        (∀ q q' l, l ≠ k ∨ q.1 = q'.1 → FundamentalGroup.mapOfEq (Band.twistMap he n) hb
          (crossing g q q' l) = crossing g q q' l) ∧
        FundamentalGroup.mapOfEq (Band.twistMap he n) hb
            (crossing g (true, true) (false, true) k) =
          (crossing g (true, true) (true, false) (k - 1) *
              crossing g (true, false) (true, true) k) ^ n *
            crossing g (true, true) (false, true) k := by
  obtain ⟨e₀, he₀, hr₀, hs₀⟩ := exists_meridianBand (g := g) hk
  have hkR : (k : ℝ) ≤ g := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hgap : ∀ q, e₀ q ∈ gap g k := fun q => hr₀ ▸ mem_range_self q
  have hsin : Real.sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hx : ∀ t, incl (e₀ (1 / 4, t)) 0 = gapCentre k := fun t => by
    have h := (hs₀ (1 / 4) t).2.2
    rw [hcos, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h
    exact h.symm
  have hz : ∀ t, 0 < incl (e₀ (1 / 4, t)) 2 := fun t => by
    have h := (hs₀ (1 / 4) t).2.1
    rwa [hsin, sign_one, sign_eq_one_iff] at h
  have hy : ∀ (s : Bool) (t : ℝ), 0 ≤ sign s * t →
      0 ≤ sign s * incl (e₀ (1 / 4, t)) 1 := fun s t h => by
    have h1 := (hs₀ (1 / 4) t).1
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h2 := sign_eq_neg_one_iff.1 (h1.trans (sign_neg ht))
      cases s <;> simp only [sign, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> linarith
    · rw [sign_eq_zero_iff.1 (h1.trans sign_zero), mul_zero]
    · have h2 := sign_eq_one_iff.1 (h1.trans (sign_pos ht))
      cases s <;> simp only [sign, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> linarith
  -- the margin
  have hy1 : ∀ s : Bool, incl (e₀ (1 / 4, sign s)) 1 ≠ 0 := fun s h => by
    have h1 := (hs₀ (1 / 4) (sign s)).1
    rw [h, sign_zero] at h1
    cases s <;> simp [sign] at h1
  set η : ℝ := min (1 / 4)
    (min |incl (e₀ (1 / 4, sign true)) 1| |incl (e₀ (1 / 4, sign false)) 1|)
  have hη : 0 < η := lt_min (by norm_num) (lt_min (abs_pos.2 (hy1 _)) (abs_pos.2 (hy1 _)))
  have hηs : ∀ s : Bool, η ≤ |incl (e₀ (1 / 4, sign s)) 1| := fun s => by
    cases s
    exacts [(min_le_right _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _)]
  -- a thin strip about the core lies within the margin
  have hcont : Continuous fun q : ℝ × ℝ => |incl (e₀ q) 1| :=
    (((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
      isEmbedding_incl.continuous).comp he₀.contMDiff.continuous).abs
  obtain ⟨δ, hδ, hδ1, hthin⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ u t, |t| < δ → |incl (e₀ (u, t)) 1| < η := by
    have h := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun t u => |incl (e₀ (u, t)) 1| < η) fun u _ => by
        refine ((hcont.comp (continuous_snd.prodMk continuous_fst)).continuousAt
          (x := ((0 : ℝ), u))).eventually (Iio_mem_nhds ?_)
        have h1 := (hs₀ u 0).1
        rw [sign_zero, sign_eq_zero_iff] at h1
        simpa [h1] using hη
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun u t ht => ?_⟩
    have h' := h (y := t) (by simpa using ht.trans_le (min_le_left _ _)) (Int.fract u)
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    rwa [← he₀.apply_add_int (Int.fract u) t ⌊u⌋, Int.fract_add_floor] at h'
  have hon : IsBandOn (EuclideanSpace ℝ (Fin 2)) e₀ δ :=
    ⟨hδ, fun q _ => he₀.contMDiff q, he₀.periodic, fun p _ q _ => he₀.injective_mod p q,
      fun q _ => he₀.bijective_mfderiv q⟩
  set e : ℝ × ℝ → Surface g := fun q => e₀ (q.1, squeezeLine δ q.2) with he_def
  have he : IsAnnularBand (𝓡 2) e := hon.isBand_squeezeLine.1
  have hsq : ∀ t, SignType.sign (squeezeLine δ t) = SignType.sign t := fun t => by
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [sign_neg h, sign_neg (squeezeLine_zero δ ▸ strictMono_squeezeLine hδ h)]
    · rw [squeezeLine_zero]
    · rw [sign_pos h, sign_pos (squeezeLine_zero δ ▸ strictMono_squeezeLine hδ h)]
  have hs : ∀ u t, SignType.sign (incl (e (u, t)) 1) = SignType.sign t ∧
      SignType.sign (incl (e (u, t)) 2) = SignType.sign (Real.sin (2 * π * u)) ∧
      SignType.sign (gapCentre k - incl (e (u, t)) 0) = SignType.sign (Real.cos (2 * π * u)) :=
    fun u t => ⟨(hs₀ _ _).1.trans (hsq t), (hs₀ _ _).2⟩
  have hfix : ∀ (n : ℤ) p, p ∈ offGap g k η → Band.twist e n p = p := fun n p hp => by
    refine Band.twist_of_notMem (fun ⟨q, hq⟩ => ?_) n
    obtain ⟨-, h2, h3⟩ := hgap (q.1, squeezeLine δ q.2)
    rw [← hq] at hp
    rcases hp with hp | hp | hp
    · exact absurd (hthin _ _ (abs_squeezeLine_lt hδ q.2)) (not_lt.2 hp)
    · exact absurd (h2 (by omega)) (not_lt.2 hp)
    · exact absurd (h3 hp.1) (not_lt.2 hp.2)
  refine ⟨e, he, range_subset_iff.2 fun q => hgap _, ?_, hs, fun n => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun u => ⟨hgap _,
      sign_eq_zero_iff.1 (by rw [(hs u 0).1, sign_zero])⟩) ?_
    rintro p ⟨hp, hp1⟩
    obtain ⟨⟨u, t⟩, rfl⟩ : p ∈ range e₀ := hr₀ ▸ hp
    have ht : t = 0 := sign_eq_zero_iff.1 (by
      rw [← (hs₀ u t).1, show incl (e₀ (u, t)) 1 = 0 from hp1, sign_zero])
    exact ⟨u, by simp [he_def, squeezeLine_zero, ht]⟩
  have hbase : base g ∈ offGap g k η := .inr (.inl (by
    rw [show incl (base g) 0 = -(3 * (g : ℝ) + 2) from rfl]
    linarith [Nat.cast_nonneg (α := ℝ) g]))
  have hb := hfix n _ hbase
  refine ⟨hb, fun q q' l hl => ?_, ?_⟩
  · -- crossings reached off the gap
    obtain ⟨p, hp, hp', hcross, hjoin⟩ : ∃ (p : Surface g) (hp : p ∈ quarter g q)
        (hp' : p ∈ quarter g q'), crossing g q q' l = switch hp hp' ∧
        ∀ q'' ∈ ({q, q'} : Set (Bool × Bool)),
          JoinedIn (quarter g q'' ∩ offGap g k η) (base g) p := by
      rcases Nat.lt_or_ge g l with hgl | hgl
      · refine ⟨_, rightEnd_mem l q, rightEnd_mem l q', rfl, fun q'' _ => ?_⟩
        rw [rightEnd_eq_base hgl]
        exact JoinedIn.refl ⟨base_mem _, hbase⟩
      have hlR : (l : ℝ) ≤ g := by exact_mod_cast hgl
      have hreg : InRegion g (3 * (l : ℝ) + 2, 0) := inRegion_segment hgl
        (by linarith [Nat.cast_nonneg (α := ℝ) l]) (.inr (add_le_add le_rfl one_le_two)) le_rfl
      have hflat : profile g !₂[3 * (l : ℝ) + 2, 0, 0] = 0 :=
        le_antisymm (profile_rightEnd_nonpos l) (profile_nonneg_of_factor_nonneg hreg)
      by_cases hlk : l = k
      swap
      · refine ⟨_, rightEnd_mem l q, rightEnd_mem l q', rfl, fun q'' _ => ?_⟩
        have hrend : rightEnd g l = lift g q''.2 (3 * (l : ℝ) + 2, 0) := by
          simp [rightEnd, lift, hflat]
        rw [hrend, show quarter g q'' = quarter g (q''.1, q''.2) from rfl]
        rcases Nat.lt_or_ge l k with h | h
        · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          exact joinedIn_offGap q''.2 hreg (by simp) (.inr (.inl (by linarith)))
            fun z h1 h2 => absurd h1 (by linarith)
        · have hkl : k < l := lt_of_le_of_ne h (Ne.symm hlk)
          have hkg : k < g := hkl.trans_le hgl
          have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
          refine joinedIn_offGap q''.2 hreg (by simp) (.inr (.inr ⟨hkg, by linarith⟩))
            fun z h1 _ h3 => (min_le_left _ _).trans ?_
          have := h3 hkg
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith
      subst hlk
      have hq := hl.resolve_left fun h => h rfl
      rcases hgl.eq_or_lt with rfl | hlg
      · refine ⟨_, base_mem q, base_mem q', ?_, fun q'' _ => JoinedIn.refl ⟨base_mem _, hbase⟩⟩
        obtain ⟨s, τ⟩ := q
        obtain ⟨s', τ'⟩ := q'
        obtain rfl : s = s' := hq
        rw [switch_base, crossing_eq_one_of_le le_rfl]
      have hl1 : (l : ℝ) + 1 ≤ g := by exact_mod_cast hlg
      set c : ℝ := 3 * ((l : ℕ) + 1)
      have hreg' : InRegion g (c, sign q.1) := by
        have := inRegion_of_le (g := g) (w := (c, sign q.1)) (y := sign q.1)
        intro i
        cases i with
        | none =>
          simp [factor, sq, sign_mul_self]
          nlinarith
        | some i =>
          simp [factor, sq, sign_mul_self]
          exact mul_self_nonneg _
      have hflat' : profile g !₂[c, sign q.1, 0] = 0 :=
        profile_eq_zero (k := some ⟨l, hlg⟩) (by simp [factor, c, sq, sign_mul_self])
      have hmem : ∀ τ, lift g true (c, sign q.1) ∈ quarter g (q.1, τ) := fun τ => by
        rw [show lift g true (c, sign q.1) = lift g τ (c, sign q.1) by simp [lift, hflat']]
        exact lift_mem (q := (q.1, τ)) hreg' (by simp)
      refine ⟨_, hmem q.2, hq ▸ hmem q'.2, ?_, fun q'' hq'' => ?_⟩
      · refine switch_eq_of_joinedIn ?_ _ _ _ _
        have h := joinedIn_arc (g := g) ⟨l, hlg⟩ (x := c) (by simp [c]) q.1 q.2 q'.2
        simpa [c, show (q.1, q'.2) = q' from Prod.ext hq rfl] using h
      · have h1 : q''.1 = q.1 := by rcases hq'' with rfl | rfl; exacts [rfl, hq.symm]
        rw [show lift g true (c, sign q.1) = lift g q''.2 (c, sign q''.1) by
          simp [lift, hflat', h1], show quarter g q'' = quarter g (q''.1, q''.2) from rfl]
        refine joinedIn_offGap q''.2 (h1 ▸ hreg') (by simp) (.inl ?_) fun z hz1 hz2 _ => ?_
        · rw [abs_sign]; exact (min_le_left _ _).trans (by norm_num)
        · refine (min_le_left _ _).trans (Real.le_sqrt_of_sq_le ?_)
          simp only [c] at hz2
          nlinarith
    rw [hcross]
    obtain ⟨γ, hγ⟩ := hjoin q (by simp)
    obtain ⟨γ', hγ'⟩ := hjoin q' (by simp)
    exact mapOfEq_switch_of_fixed (f := Band.twistMap he n) hb hp hp' (fun t => (hγ t).1)
      (fun t => (hγ' t).1) (fun t => hfix n _ (hγ t).2) fun t => hfix n _ (hγ' t).2
  · -- the crossing of the segment
    have h1δ : squeezeLine δ 1 = δ / 2 := by
      rw [squeezeLine, Real.arctan_one]
      field_simp
      ring
    have hsgn : ∀ s : Bool, squeezeLine δ (sign s) = sign s * (δ / 2) := fun s => by
      cases s <;> simp [sign, squeezeLine_neg, h1δ]
    have hfixfib : ∀ (s : Bool) (v : ℝ), δ / 2 ≤ sign s * v →
        Band.twist e n (e₀ (1 / 4, v)) = e₀ (1 / 4, v) := fun s v hv => by
      refine Band.twist_apply_of_forall_ne he n fun u t ht h => ?_
      have h1 : squeezeLine δ t = v := (he₀.injective_mod _ _ h).1
      obtain ⟨a, b⟩ := abs_lt.1 ht
      have m1 := strictMono_squeezeLine hδ (show t < 1 from b.trans_le (by norm_num))
      have m2 := strictMono_squeezeLine hδ (show -1 < t from lt_of_le_of_lt (by norm_num) a)
      rw [squeezeLine_neg] at m2
      cases s <;> simp [sign] at hv <;> linarith
    -- the two ends
    have hend : ∀ s : Bool, ∃ ρ : Path (base g) (e (1 / 4, sign s)),
        range ρ ⊆ quarter g (s, true) ∧ ∀ t, Band.twist e n (ρ t) = ρ t := fun s => by
      have hlift : lift g true (plane (e₀ (1 / 4, sign s))) = e₀ (1 / 4, sign s) :=
        lift_plane (by simpa [sign] using (hz (sign s)).le)
      have hy' : 0 ≤ sign s * (plane (e₀ (1 / 4, sign s))).2 := hy s _ (by simp)
      have h1 : JoinedIn (quarter g (s, true) ∩ offGap g k η) (base g)
          (lift g true (plane (e₀ (1 / 4, sign s)))) :=
        joinedIn_offGap (k := k) (η := η) true (inRegion_plane (e₀ (1 / 4, sign s))) hy'
          (.inl (hηs s)) fun z hz1 hz2 _ => by
            refine (hηs s).trans (Real.abs_le_sqrt ?_)
            have := inRegion_plane (e₀ (1 / 4, sign s)) none
            simp [factor, plane] at this hz2
            nlinarith
      rw [hlift] at h1
      obtain ⟨ρ, hρ⟩ := h1
      let w : I → ℝ := fun t => (1 - (t : ℝ)) * sign s + t * squeezeLine δ (sign s)
      have hw : ∀ t, δ / 2 ≤ sign s * w t := fun t => by
        have e1 : sign s * w t = (1 - (t : ℝ)) + t * (δ / 2) := by
          linear_combination ((1 - (t : ℝ)) + t * (δ / 2)) * sign_mul_self s +
            t * sign s * hsgn s
        rw [e1]
        nlinarith [t.2.1, t.2.2]
      let fib : Path (e₀ (1 / 4, sign s)) (e (1 / 4, sign s)) :=
        { toFun := fun t => e₀ (1 / 4, w t)
          continuous_toFun := he₀.contMDiff.continuous.comp (by fun_prop)
          source' := by simp [w]
          target' := by simp [w, he_def] }
      refine ⟨ρ.trans fib, ?_, fun t => ?_⟩
      · rw [Path.trans_range, union_subset_iff]
        exact ⟨range_subset_iff.2 fun t => (hρ t).1, range_subset_iff.2 fun t =>
          ⟨hy s _ (le_trans (div_nonneg hδ.le zero_le_two) (hw t)), by
            show 0 ≤ sign true * incl (e₀ (1 / 4, w t)) 2
            simpa [sign] using (hz (w t)).le⟩⟩
      · rw [Path.trans_apply]
        split_ifs
        · exact hfix n _ (hρ _).2
        · exact hfixfib s _ (hw _)
    obtain ⟨ρp, hρp, hρp'⟩ := hend true
    obtain ⟨ρm, hρm, hρm'⟩ := hend false
    let F : C(ℝ, Surface g) :=
      ⟨fun t => e (1 / 4, t), he.contMDiff.continuous.comp (by fun_prop)⟩
    have hplus : F 1 = e (1 / 4, sign true) := by simp [F, sign]
    have hminus : F (-1) = e (1 / 4, sign false) := by simp [F, sign]
    have hFq : ∀ (s : Bool) t, 0 ≤ sign s * t → F t ∈ quarter g (s, true) := fun s t h => by
      refine ⟨hy s _ ?_, by simpa [F, he_def, sign] using (hz _).le⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have := strictMono_squeezeLine hδ ht
        cases s <;> simp [sign, squeezeLine_zero] at h this ⊢ <;> linarith
      · simp [squeezeLine_zero]
      · have := strictMono_squeezeLine hδ ht
        cases s <;> simp [sign, squeezeLine_zero] at h this ⊢ <;> linarith
    let L := Surface.DehnLickorish.arc F (-1) 1 hminus hplus
    let L₁ := Surface.DehnLickorish.arc F (-1) 0 hminus rfl
    let L₂ := Surface.DehnLickorish.arc F 0 1 rfl hplus
    have hseg : ∀ {a b : ℝ}, a ≤ b → ∀ t : I, Path.segment a b t ∈ Icc a b := fun h t => by
      rw [← segment_eq_Icc h, ← Path.range_segment]
      exact mem_range_self t
    have hmp : F 0 ∈ quarter g (true, true) := hFq true 0 (by simp)
    have hmm : F 0 ∈ quarter g (false, true) := hFq false 0 (by simp)
    have hraym : (mk ρm).trans (mk L₁) = ray hmm := by
      rw [mk_eq_ray (hρm ⟨1, ρm.target⟩) hρm]
      exact ray_trans_mk _ _ (range_subset_iff.2 fun t =>
        hFq false _ (by simpa [sign] using (hseg (by norm_num) t).2))
    have hrayp : (ray hmp).trans (mk L₂) = mk ρp := by
      rw [mk_eq_ray (hρp ⟨1, ρp.target⟩) hρp]
      exact ray_trans_mk _ _ (range_subset_iff.2 fun t =>
        hFq true _ (by simpa [sign] using (hseg (by norm_num) t).1))
    have hA : crossing g (true, true) (false, true) k =
        FundamentalGroup.fromPath (((mk ρm).trans (mk L)).trans (mk ρp).symm) := by
      have hm : F 0 = lift g true (gapCentre k, 0) := by
        rw [← lift_plane (p := F 0) (b := true) (by
          simpa [F, sign, he_def, squeezeLine_zero] using (hz 0).le)]
        congr 1
        refine Prod.ext ?_ ?_
        · simpa [plane, F, he_def, squeezeLine_zero] using hx 0
        · exact sign_eq_zero_iff.1 (by
            rw [show (plane (F 0)).2 = incl (e (1 / 4, 0)) 1 from rfl, (hs _ 0).1, sign_zero])
      rw [show crossing g (true, true) (false, true) k = switch hmp hmm from
        switch_eq_of_joinedIn (hm ▸ joinedIn_segment hk
          (by simp only [gapCentre]; linarith [Nat.cast_nonneg (α := ℝ) g])
          (.inr (by simp only [gapCentre]; exact add_le_add le_rfl (by norm_num)))
          (by simp only [gapCentre]; exact add_le_add le_rfl (by norm_num)) true false true) _ _ _
              _]
      rw [show mk L = (mk L₁).trans (mk L₂) from
        (Surface.DehnLickorish.mk_arc_trans F hminus rfl hplus).symm, switch, ← hraym, ← hrayp]
      simp only [symm_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (mk L₂), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    let ℓ := bandLoop he (q := (1 / 4, 1)) (x := e (1 / 4, sign true)) (by simp [sign])
    have hW : FundamentalGroup.fromPath (mk ((ρp.trans ℓ).trans ρp.symm)) =
        crossing g (true, true) (true, false) (k - 1) *
          crossing g (true, false) (true, true) k := by
      have hends : ∀ u : ℝ, Real.sin (2 * π * u) = 0 →
          ∀ τ, e (u, 1) ∈ quarter g (true, τ) := fun u hu τ => by
        refine ⟨?_, ?_⟩
        · simpa [sign] using (sign_eq_one_iff.1 ((hs u 1).1.trans sign_one)).le
        · rw [sign_eq_zero_iff.1 ((hs u 1).2.1.trans (by rw [hu, sign_zero])), mul_zero]
      have hzero : Real.sin (2 * π * 0) = 0 := by simp
      have hhalf : Real.sin (2 * π * (1 / 2)) = 0 := by
        rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi]
      rw [fromPath_two_quarters (γ := fun u => e (u, 1))
        (he.contMDiff.continuous.comp (by fun_prop)) (fun u => he.periodic u 1)
        (q := (true, true)) (q' := (true, false)) (fun t ht => ⟨?_, ?_⟩) (fun t ht => ⟨?_, ?_⟩)
        (hends 0 hzero _) (hends 0 hzero _) (hends _ hhalf _) (hends _ hhalf _)
        (t₀ := 1 / 4) ⟨by norm_num, by norm_num⟩ ρp hρp ℓ fun t => rfl]
      · -- the two ends on the axis
        have hpoint : ∀ u : ℝ, Real.sin (2 * π * u) = 0 → Real.cos (2 * π * u) ≠ 0 →
            e (u, 0) = lift g true
              (if 0 < Real.cos (2 * π * u) then 3 * (k : ℝ) + 1 else 3 * (k : ℝ) + 2, 0) := by
          intro u hu hc
          have h1 : incl (e (u, 0)) 1 = 0 := sign_eq_zero_iff.1 ((hs u 0).1.trans sign_zero)
          have h2 : incl (e (u, 0)) 2 = 0 :=
            sign_eq_zero_iff.1 ((hs u 0).2.1.trans (by rw [hu, sign_zero]))
          obtain ⟨l, hl⟩ := exists_mem_collar h2
          have hside := (hs u 0).2.2
          conv_lhs => rw [← lift_plane (p := e (u, 0)) (b := true) (by simp [h2])]
          congr 1
          refine Prod.ext ?_ h1
          show incl (e (u, 0)) 0 = _
          split_ifs with hpos
          all_goals
            first
              | rw [sign_pos hpos, sign_eq_one_iff] at hside
              | rw [sign_neg (lt_of_le_of_ne (not_lt.1 hpos) hc), sign_eq_neg_one_iff] at hside
            rcases axisPoint_cases hk (hgap (u, squeezeLine δ 0)) h1
                (factor_eq_zero_of_mem_collar hl h2) with
              ⟨-, e1, -⟩ | ⟨-, -, e2⟩ | ⟨_, -, -, e2⟩ | ⟨_, -, -, e2⟩
            · omega
            all_goals
              first
                | exact e2
                | (exfalso
                   have e2' : incl (e (u, 0)) 0 = _ := e2
                   simp only [gapCentre, e2'] at hside
                   linarith)
        have hjoin : ∀ u : ℝ, Real.sin (2 * π * u) = 0 → ∀ τ τ',
            JoinedIn (quarter g (true, τ) ∩ quarter g (true, τ')) (e (u, 0)) (e (u, 1)) := by
          intro u hu τ τ'
          refine ⟨{ toFun := fun t => e (u, (t : ℝ))
                    continuous_toFun := he.contMDiff.continuous.comp (by fun_prop)
                    source' := by simp
                    target' := by simp }, fun t => ?_⟩
          have h2 : incl (e (u, (t : ℝ))) 2 = 0 :=
            sign_eq_zero_iff.1 ((hs u t).2.1.trans (by rw [hu, sign_zero]))
          have h1 : 0 ≤ incl (e (u, (t : ℝ))) 1 := by
            rcases t.2.1.eq_or_lt with h | h
            · exact (sign_eq_zero_iff.1 ((hs u t).1.trans (by rw [← h, sign_zero]))).ge
            · exact (sign_eq_one_iff.1 ((hs u t).1.trans (sign_pos h))).le
          exact ⟨⟨by simpa [sign] using h1, by simp [h2]⟩, ⟨by simpa [sign] using h1, by simp [h2]⟩⟩
        have hleft := joinedIn_arc (g := g) ⟨k - 1, by omega⟩ (x := 3 * (k : ℝ) + 1)
          (by rw [Nat.cast_sub hk0]; push_cast; ring_nf; norm_num) true true false
        rw [show sign true * √(1 - (3 * (k : ℝ) + 1 - 3 * (((k - 1 : ℕ) : ℝ) + 1)) ^ 2) = 0 by
          rw [Nat.cast_sub hk0]; push_cast; ring_nf; simp] at hleft
        have h0 := hpoint 0 hzero (by simp)
        simp only [mul_zero, Real.cos_zero, zero_lt_one, if_true] at h0
        have h12 := hpoint (1 / 2) hhalf (by
          rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi]; norm_num)
        rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi,
          if_neg (by norm_num : ¬(0 : ℝ) < -1)] at h12
        congr 1
        · exact (switch_eq_of_joinedIn (((hjoin 0 hzero true false).symm.trans (h0 ▸ hleft)))
            _ _ _ _).symm
        · have h12' : e (1 / 2, 0) = rightEnd g k := h12
          exact (switch_eq_of_joinedIn (h12' ▸ (hjoin _ hhalf false true).symm) _ _ _ _).symm
      · simpa [sign] using (sign_eq_one_iff.1 ((hs t 1).1.trans sign_one)).le
      · simp only [sign, if_true, one_mul]
        refine sign_nonneg_iff.1 ?_
        rw [(hs t 1).2.1, sign_nonneg_iff]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) ht.1)
          (by nlinarith [Real.pi_pos, ht.2])
      · simpa [sign] using (sign_eq_one_iff.1 ((hs t 1).1.trans sign_one)).le
      · simp only [sign, Bool.false_eq_true, if_false, neg_one_mul, neg_nonneg]
        refine sign_nonpos_iff.1 ?_
        rw [(hs t 1).2.1, sign_nonpos_iff, show 2 * π * t = (2 * π * t - π) + π from le_antisymm
            (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl),
          Real.sin_add_pi, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
          (by nlinarith [Real.pi_pos, ht.2])
    have h0 : Band.twist e n (e (1 / 4, sign false)) = e (1 / 4, sign false) := by
      simpa using hρm' 1
    have h1 : Band.twist e n (e (1 / 4, sign true)) = e (1 / 4, sign true) := by
      simpa using hρp' 1
    have htw := Band.map_twist_path he n (u := (1 / 4, -1)) (v := (1 / 4, 1))
      (by norm_num) (by norm_num) (y := e (1 / 4, sign true)) (by simp [sign]) L
      (Path.segment _ _) (fun t => by
        show e _ = e _
        congr 1
        ext <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module]
        ring)
      h0 h1
    rw [← hW, hA, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    rw [show FundamentalGroup.fromPath (mk ((ρp.trans ℓ).trans ρp.symm)) =
      tiedHom (mk ρp) (FundamentalGroup.fromPath (mk ℓ)) by
        simp [tiedHom_apply, tied, FundamentalGroup.fromPath], ← map_zpow,
      FundamentalGroup.mul_def, tiedHom_apply]
    let L' := (L.map (Band.twistMap he n).continuous).cast h0.symm h1.symm
    have hL' : mk L' = (mk L).trans
        (FundamentalGroup.toPath (FundamentalGroup.fromPath (mk ℓ) ^ n)) := by
      rw [← htw, ← Path.Homotopic.Quotient.mk_map]
      exact Path.Homotopic.Quotient.mk_cast _ _ _
    have hpath : (((ρm.trans L).trans ρp.symm).map (Band.twistMap he n).continuous).cast
        hb.symm hb.symm = (ρm.trans L').trans ρp.symm := Path.ext (funext fun t => by
      show Band.twist e n (((ρm.trans L).trans ρp.symm) t) = _
      simp only [Path.trans_apply]
      split_ifs
      · exact hρm' _
      · rfl
      · exact hρp' _)
    refine (congrArg (fun p => FundamentalGroup.fromPath (mk p)) hpath).trans ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hL', tied]
    simp [FundamentalGroup.fromPath, FundamentalGroup.toPath,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk ρp).symm (mk ρp),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Canon.StandardSurface
