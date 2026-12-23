import Canon.Other.Proofs.Lemmas.Manifold.SliceNetStraightening
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNet

/-!
# Nets in the slice of the round pants carried onto each other

Two nets in the slice with the same ends and places are brought to one standard square with the
same germs; a twist about the square removes the turns of their legs against each other, and the
straightening through levels carries the one onto the other with the fields to the left.

## Main results

* `Canon.RoundPants.IsPlaneNet.exists_motion`
-/

noncomputable section

open Set Function Topology Metric Filter Complex
open scoped ComplexConjugate ContDiff

namespace Canon.RoundPants

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parameter counted from the end `b`. -/
private def fromEnd (b : Fin 2) (t : ℝ) : ℝ := if b = 0 then t else 1 - t

private theorem fromEnd_mem {b : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fromEnd b t ∈ Icc (0 : ℝ) 1 := by
  unfold fromEnd
  split_ifs
  exacts [ht, ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩]

private theorem fromEnd_zero (b : Fin 2) : fromEnd b 0 = ((b : ℕ) : ℝ) := by
  fin_cases b <;> simp [fromEnd]

private theorem fromEnd_one (b : Fin 2) :
    fromEnd b 1 = ((Equiv.swap 0 1 b : Fin 2) : ℕ) := by
  fin_cases b <;> simp [fromEnd]

private theorem continuous_fromEnd (b : Fin 2) : Continuous (fromEnd b) := by
  unfold fromEnd; split_ifs <;> fun_prop

private theorem swap_ne (b : Fin 2) : b ≠ Equiv.swap 0 1 b := by revert b; decide

private theorem fromEnd_fromEnd (b : Fin 2) (t : ℝ) : fromEnd b (fromEnd b t) = t := by
  fin_cases b <;> simp [fromEnd]

/-- Vanishing gaps do not see the direction of the parameter. -/
private theorem gap_fromEnd {f g : ℝ → ℂ} (b : Fin 2) (h : HasWindingGap f g 0 1 0) :
    HasWindingGap (fun t ↦ f (fromEnd b t)) (fun t ↦ g (fromEnd b t)) 0 1 0 := by
  fin_cases b
  · exact h.congr (fun t _ ↦ by simp [fromEnd]) fun t _ ↦ by simp [fromEnd]
  · exact (neg_zero (G := ℤ) ▸ h.reverse).congr (fun t _ ↦ by simp [fromEnd])
      fun t _ ↦ by simp [fromEnd]

/-- The standard square is convex, lies round its centre, and the segment from the centre to a
point of a horizontal side meets the horizontal sides there only. -/
private theorem square_facts {w : ℂ} {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ (sliceSquare w ε '' Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ‖sliceSquare w ε p - sliceSquare w ε (1 / 2, 1 / 2)‖ ≤ 2 * ε) ∧
      ∀ p q : ℝ × ℝ, p.2 ∈ ({0, 1} : Set ℝ) → q.2 ∈ ({0, 1} : Set ℝ) →
        sliceSquare w ε p ∈ segment ℝ (sliceSquare w ε (1 / 2, 1 / 2)) (sliceSquare w ε q) →
          p = q := by
  refine ⟨convex_sliceSquare_image hε, fun p hp ↦ ?_, fun p q hp hq hseg ↦ ?_⟩
  · rw [sliceSquare, sliceSquare, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε.le, mul_comm (2 : ℝ)]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) hε.le
    simp only [sub_re, sub_im]
    have := abs_le.2 (⟨by linarith, by linarith⟩ : -(1 : ℝ) ≤ p.1 - 1 / 2 ∧ p.1 - 1 / 2 ≤ 1)
    have := abs_le.2 (⟨by linarith, by linarith⟩ : -(1 : ℝ) ≤ p.2 - 1 / 2 ∧ p.2 - 1 / 2 ≤ 1)
    linarith
  · obtain ⟨a, b, ha, hb, hab, e⟩ := hseg
    obtain rfl : a = 1 - b := by linarith
    have him := congrArg Complex.im e
    have hre := congrArg Complex.re e
    simp [sliceSquare] at him hre
    have hi : ε * ((1 - b) * (1 / 2) + b * q.2 - p.2) = 0 := by linarith
    have h := (mul_eq_zero.1 hi).resolve_left hε.ne'
    have hb1 : b = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at h <;> nlinarith
    subst hb1
    refine Prod.ext ?_ (by linarith)
    have hr : ε * (q.1 - p.1) = 0 := by linarith
    linarith [(mul_eq_zero.1 hr).resolve_left hε.ne']

namespace IsPlaneNet

variable {ι : Type*} {sq sq' : ℝ × ℝ → ℂ} {arc arc' : ι → ℝ → ℂ} {port : ι → Option (Fin 2)}
  {pos : ι → ℝ × ℝ}

private theorem hb01 (b : Fin 2) : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp

private theorem exists_end {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t ∉ Ioo (0 : ℝ) 1) :
    ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
  rcases not_and_or.1 h with h | h
  · exact ⟨0, by simpa using le_antisymm (not_lt.1 h) ht.1⟩
  · exact ⟨1, by simpa using le_antisymm ht.2 (not_lt.1 h)⟩

/-- An arc meets the square only at its place. -/
theorem notMem_square (hN : IsPlaneNet sq arc port pos) (i : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : ∀ b, port i = some b → t ≠ ((b : ℕ) : ℝ)) : arc i t ∉ sq '' Icc 0 1 := by
  by_cases h : t ∈ Ioo (0 : ℝ) 1
  · exact (hN.arc_mem i t h).2
  · obtain ⟨b, rfl⟩ := exists_end ht h
    rintro ⟨p, hp, e⟩
    exact (hN.free_end i b fun e' ↦ hne b e' rfl).2.2.1 (e ▸ hN.mapsTo_square hp)

/-- A place lies in the square. -/
theorem pos_mem (hN : IsPlaneNet sq arc port pos) {i : ι} {b : Fin 2} (hb : port i = some b) :
    pos i ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨hx, hy, -, -, -⟩ := hN.port_end i b hb
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  refine ⟨⟨hx.1.le, ?_⟩, hx.2.le, ?_⟩ <;> rcases hy with e | e <;> simp [e]

/-- A point of an arc is in the slice or a free end. -/
theorem arc_mem_or (hN : IsPlaneNet sq arc port pos) (i : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (arc i t).im ∧ slicePoint (arc i t) ∈ region := by
  have hin : ∀ q ∈ slice, 0 < q.im ∧ slicePoint q ∈ region := fun q hq ↦
    ⟨(slicePoint_mem_interior hq).2, interior_subset (slicePoint_mem_interior hq).1⟩
  by_cases h : t ∈ Ioo (0 : ℝ) 1
  · exact hin _ (hN.arc_mem i t h).1
  · obtain ⟨b, rfl⟩ := exists_end ht h
    by_cases hb : port i = some b
    · rw [(hN.port_end i b hb).2.2.1]
      exact hin _ (hN.mapsTo_square (hN.pos_mem hb))
    · exact ⟨(hN.free_end i b hb).1, (hN.free_end i b hb).2.1⟩

/-- The legs out of one square have one gap about its centre. -/
private theorem gap_legs {w : ℂ} {ε : ℝ} (hε : 0 < ε) {g g' : ι → ℝ → ℂ}
    (hg : IsPlaneNet (sliceSquare w ε) g port pos) (hg' : IsPlaneNet (sliceSquare w ε) g' port pos)
    (hends : ∀ i (b : Fin 2), g' i (b : ℕ) = g i (b : ℕ)) {i j : ι} {bi bj : Fin 2}
    (hbi : port i = some bi) (hbj : port j = some bj)
    (h : HasWindingGap (fun t ↦ g i t - sliceSquare w ε (1 / 2, 1 / 2))
      (fun t ↦ g' i t - sliceSquare w ε (1 / 2, 1 / 2)) 0 1 0) :
    HasWindingGap (fun t ↦ g j t - sliceSquare w ε (1 / 2, 1 / 2))
      (fun t ↦ g' j t - sliceSquare w ε (1 / 2, 1 / 2)) 0 1 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact h
  obtain ⟨hK, -, hside⟩ := square_facts (w := w) hε
  set c := sliceSquare w ε (1 / 2, 1 / 2)
  let k : Fin 2 → ι := ![i, j]
  let e : Fin 2 → Fin 2 := ![bi, bj]
  have hk : ∀ x, port (k x) = some (e x) := fun x ↦ by fin_cases x <;> simpa [k, e]
  have hkne : ∀ x y, x ≠ y → k x ≠ k y := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp [k, hij, hij.symm] at hxy ⊢
  have hother : ∀ x, port (k x) ≠ some (Equiv.swap 0 1 (e x)) := fun x h' ↦ by
    have := Option.some_injective _ ((hk x).symm.trans h')
    revert this
    generalize e x = b
    fin_cases b <;> simp
  have hres := hasWindingGap_legs hK (z := c) ⟨(1 / 2, 1 / 2), by norm_num [Prod.le_def], rfl⟩
    (γ := fun x t ↦ g (k x) (fromEnd (e x) t)) (γ' := fun x t ↦ g' (k x) (fromEnd (e x) t))
    (fun x ↦ ((hg.contDiff_arc _).continuous.comp (continuous_fromEnd _)).continuousOn)
    (fun x ↦ ((hg'.contDiff_arc _).continuous.comp (continuous_fromEnd _)).continuousOn)
    (fun s hs t ht ↦ ⟨fun he ↦ hkne 0 1 (by decide) (congrArg Prod.fst (hg.injOn_arc
        (x₁ := (_, _)) (fromEnd_mem hs) (x₂ := (_, _)) (fromEnd_mem ht) he)),
      fun he ↦ hkne 0 1 (by decide) (congrArg Prod.fst (hg'.injOn_arc
        (x₁ := (_, _)) (fromEnd_mem hs) (x₂ := (_, _)) (fromEnd_mem ht) he))⟩)
    (fun x ↦ ⟨by simp [fromEnd_zero, hends], by
      simp only [fromEnd_zero]
      exact ⟨_, hg.pos_mem (hk x), ((hg.port_end _ _ (hk x)).2.2.1).symm⟩⟩)
    (fun x ↦ by simp [fromEnd_one, hends])
    (fun x t ht ↦ ?_) (fun x y hxy ↦ ?_) (d := fun x ↦ outward (g (k x) (fromEnd (e x) 1)))
    (fun x ↦ outward_ne_zero _) (fun x y hxy t ht s hs ↦ ?_) (gap_fromEnd bi h)
  · exact (gap_fromEnd bj hres).congr
      (fun t _ ↦ by simp [k, e, fromEnd_fromEnd]) fun t _ ↦ by simp [k, e, fromEnd_fromEnd]
  · have key : ∀ {a : ι → ℝ → ℂ}, IsPlaneNet (sliceSquare w ε) a port pos →
        a (k x) (fromEnd (e x) t) ∈ sliceSquare w ε '' Icc 0 1 → t = 0 := fun {a} ha hm ↦ by
      by_contra h0
      refine ha.notMem_square (k x) (fromEnd_mem ht) (fun b hb hbt ↦ h0 ?_) hm
      obtain rfl : e x = b := Option.some_injective _ ((hk x).symm.trans hb)
      rw [← fromEnd_fromEnd (e x) t, hbt, ← fromEnd_zero, fromEnd_fromEnd]
    exact ⟨key hg, key hg'⟩
  · by_contra hne
    simp only [fromEnd_zero] at hxy
    rw [(hg.port_end _ _ (hk x)).2.2.1, (hg.port_end _ _ (hk y)).2.2.1] at hxy
    have hp := hside _ _ (hg.port_end _ _ (hk x)).2.1 (hg.port_end _ _ (hk y)).2.1 hxy
    exact hkne x y hne (congrArg Prod.fst (hg.injOn_arc (x₁ := (k x, ((e x : ℕ) : ℝ))) (hb01 _)
      (x₂ := (k y, ((e y : ℕ) : ℝ))) (hb01 _)
      (by simp only; rw [(hg.port_end _ _ (hk x)).2.2.1, (hg.port_end _ _ (hk y)).2.2.1, hp])))
  · simp only [fromEnd_one] at *
    obtain ⟨him, hD, hns, -⟩ := hg.free_end (k y) _ (hother y)
    have key : ∀ {a : ι → ℝ → ℂ}, IsPlaneNet (sliceSquare w ε) a port pos →
        (∀ l (b : Fin 2), a l (b : ℕ) = g l (b : ℕ)) →
        a (k x) (fromEnd (e x) t) ≠ g (k y) ((Equiv.swap 0 1 (e y) : Fin 2) : ℕ) +
          s • outward (g (k y) ((Equiv.swap 0 1 (e y) : Fin 2) : ℕ)) := fun {a} ha hae ↦ by
      refine ne_outward_ray him hD hns (ha.arc_mem_or _ (fromEnd_mem ht)).1
        (ha.arc_mem_or _ (fromEnd_mem ht)).2 (fun he ↦ hkne x y hxy ?_) hs
      rw [← hae] at he
      exact congrArg Prod.fst (ha.injOn_arc (x₁ := (_, _)) (fromEnd_mem ht) (x₂ := (_, _))
        (hb01 _) he)
    exact ⟨key hg fun _ _ ↦ rfl, key hg' hends⟩

/-- Two nets with the same ends and places are carried onto each other by a motion of the round
pants, with the fields to the left up to homotopy. -/
theorem exists_motion [Finite ι] (hN : IsPlaneNet sq arc port pos)
    (hN' : IsPlaneNet sq' arc' port pos)
    (hfree : ∀ i (b : Fin 2), port i ≠ some b → arc' i (b : ℕ) = arc i (b : ℕ) ∧
      ∃ a : ℝ, 0 < a ∧ deriv (arc' i) (b : ℕ) = a • deriv (arc i) (b : ℕ))
    {lev : ι → ℝ} (hlev : Injective lev) (hlev0 : ∀ i, lev i ≠ 0)
    (hnear : ∀ i j, 0 < lev i * lev j → |lev i| < |lev j| → port j ≠ none → port i ≠ none)
    (hone : ∀ i j k, 0 < lev i * lev j → |lev i| < |lev j| → port j ≠ none →
      0 < lev i * lev k → |lev i| < |lev k| → port k ≠ none → j = k) :
    ∃ (Ψ : E3 → E3) (ρ : ℝ × ℝ → ℝ × ℝ) (h : ι → IntervalReparam),
      IsHalfSpaceMotion region Ψ ∧
      (ContDiff ℝ ∞ ρ ∧ BijOn ρ (Icc 0 1) (Icc 0 1) ∧
        EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
          {p | ∃ i, ∃ b, port i = some b ∧ pos i = p})) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, Ψ (slicePoint (sq p)) = slicePoint (sq' (ρ p))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ (slicePoint (arc i t)) = slicePoint (arc' i ((h i).toFun t))) ∧
      ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (arc' i ((h i).toFun t)))
        (fun t ↦ fderiv ℝ Ψ (slicePoint (arc i t)) (slicePoint (I * deriv (arc i) t)))
        (fun t ↦ slicePoint (I * deriv (arc' i) ((h i).toFun t))) := by
  classical
  -- the common place of the standard squares
  set z : ℂ := 2 * I with hz
  have hzs : ∀ q : ℂ, ‖q - z‖ < 3 / 4 → q ∈ slice := fun q hq ↦ by
    have h1 := abs_le.1 ((Complex.abs_im_le_norm (q - z)).trans hq.le)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (q - z)).trans hq.le)
    have him : q.im ≥ 5 / 4 := by simp [hz] at h1; linarith
    refine mem_slice.2 ⟨by linarith, ?_, ?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' q z
      simp [hz] at this hq ⊢
      linarith
    · have := (le_abs_self _).trans (Complex.abs_im_le_norm (q + 2))
      simp at this
      linarith
    · have := (le_abs_self _).trans (Complex.abs_im_le_norm (q - 2))
      simp at this
      linarith
  let v : ι → Fin 2 → ℂ := fun i b ↦
    if port i = some b then I else deriv (arc i) ((b : ℕ) : ℝ)
  obtain ⟨δ, hδ, hform⟩ := hN.exists_normalForm (v := v)
    (fun i b hb ↦ ⟨1, one_pos, by simp [v, hb]⟩) (fun i b hb ↦ by simp [v, hb])
    (hzs z (by norm_num))
  obtain ⟨δ', hδ', hform'⟩ := hN'.exists_normalForm (v := v) (fun i b hb ↦ by
      obtain ⟨-, a, ha, e⟩ := hfree i b hb
      exact ⟨a⁻¹, inv_pos.2 ha, by rw [e, inv_smul_smul₀ ha.ne']; simp [v, hb]⟩)
    (fun i b hb ↦ by simp [v, hb]) (hzs z (by norm_num))
  set ε : ℝ := min (min δ δ') (1 / 20)
  have hε : 0 < ε := lt_min (lt_min hδ hδ') (by norm_num)
  obtain ⟨H, ρ, σ, r, g, L₁, hL₁, hH, ⟨hρ, hσ, hρb, hσρ, hρfix⟩, hHsq, hg, hHarc, hgfree, hgline,
    hhom⟩ := hform ε ⟨hε, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨H', ρ', σ', r', g', L₂, hL₂, hH', ⟨hρ', hσ', hρb', hσρ', hρfix'⟩, hHsq', hg', hHarc',
    hgfree', hgline', hhom'⟩ := hform' ε ⟨hε, (min_le_left _ _).trans (min_le_right _ _)⟩
  set K : Set ℂ := sliceSquare z ε '' Icc 0 1 with hKdef
  set c : ℂ := sliceSquare z ε (1 / 2, 1 / 2) with hc
  obtain ⟨hKconv, hKball, hKside⟩ := square_facts (w := z) hε
  have hcz : ‖c - z‖ ≤ 1 / 10 := by
    rw [hc]
    exact (norm_sliceSquare_sub_le hε.le (by norm_num [Prod.le_def])).trans
      (by linarith [min_le_right (min δ δ') (1 / 20 : ℝ)])
  have hball : ∀ q : ℂ, ‖q - c‖ ≤ 1 / 2 → q ∈ slice := fun q hq ↦ hzs q (by
    linarith [norm_sub_le_norm_sub_add_norm_sub q c z])
  have hK4 : ∀ q ∈ K, ‖q - c‖ ≤ 1 / 10 := by
    rintro q ⟨p, hp, rfl⟩
    exact (hKball p hp).trans (by linarith [min_le_right (min δ δ') (1 / 20 : ℝ)])
  have hends : ∀ i (b : Fin 2), g' i (b : ℕ) = g i (b : ℕ) := fun i b ↦ by
    by_cases hb : port i = some b
    · rw [(hg'.port_end i b hb).2.2.1, (hg.port_end i b hb).2.2.1]
    · rw [hgfree' i b hb, hgfree i b hb, (hfree i b hb).1]
  have hbehind : ∀ i, ∀ b, port i = some b → g i (b : ℕ) ≠ c := fun i b hb e ↦ by
    rw [(hg.port_end i b hb).2.2.1, hc] at e
    have hy := (hg.port_end i b hb).2.1
    have h := congrArg Complex.im e
    simp [sliceSquare, hε.ne'] at h
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with hy | hy <;> rw [hy] at h <;> norm_num at h
  have hne : ∀ {a : ι → ℝ → ℂ}, IsPlaneNet (sliceSquare z ε) a port pos →
      (∀ i (b : Fin 2), a i (b : ℕ) = g i (b : ℕ)) →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, a i t - c ≠ 0 := fun {a} ha hae i t ht e ↦ by
    by_cases h : ∀ b, port i = some b → t ≠ ((b : ℕ) : ℝ)
    · exact ha.notMem_square i ht h (sub_eq_zero.1 e ▸ ⟨_, by norm_num [Prod.le_def], rfl⟩)
    · push Not at h
      obtain ⟨b, hb, rfl⟩ := h
      exact hbehind i b hb ((hae i b).symm.trans (sub_eq_zero.1 e))
  -- the turns of one leg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ i b, port i = some b → ∃ j bj, port j = some bj ∧
      HasWindingGap (fun t ↦ g j t - c) (fun t ↦ g' j t - c) 0 1
        (if bj = 0 then n else -n) := by
    by_cases hp : ∃ j bj, port j = some bj
    · obtain ⟨j, bj, hj⟩ := hp
      obtain ⟨N, hN0⟩ := exists_hasWindingGap zero_le_one (f := fun t ↦ g j t - c)
        (g := fun t ↦ g' j t - c) ((hg.contDiff_arc j).continuous.sub continuous_const).continuousOn
        ((hg'.contDiff_arc j).continuous.sub continuous_const).continuousOn
        (hne hg (fun _ _ ↦ rfl) j) (hne hg' hends j) (by simpa using (hends j 0).symm)
        (by simpa using (hends j 1).symm)
      exact ⟨if bj = 0 then N else -N, fun i b _ ↦ ⟨j, bj, hj, by
        split_ifs <;> simpa using hN0⟩⟩
    · exact ⟨0, fun i b hb ↦ absurd ⟨i, b, hb⟩ hp⟩
  -- the twist
  have hTball : closedBall (slicePoint c) (1 / 2) ⊆ interior region ∩ {p : E3 | 0 < p 2} :=
    fun p hp ↦ by
    have hp' : ‖p - slicePoint c‖ ≤ 1 / 2 := mem_closedBall_iff_norm.1 hp
    have hzn : ‖slicePoint c - slicePoint z‖ ≤ 1 / 10 := by rwa [← map_sub, norm_slicePoint]
    have h1 : ‖p - slicePoint z‖ ≤ 3 / 5 :=
      (norm_sub_le_norm_sub_add_norm_sub p (slicePoint c) _).trans (by linarith)
    have h2 := abs_le.1 ((PiLp.norm_apply_le (p - slicePoint z) 2).trans h1)
    simp [hz] at h2
    refine ⟨interior_region.2 ⟨?_, ?_, ?_⟩, show 0 < p 2 by linarith⟩
    · have := norm_le_norm_add_norm_sub' p (slicePoint z)
      rw [norm_slicePoint] at this
      simp [hz] at this
      linarith
    all_goals
      refine lt_of_lt_of_le (by linarith : (1 : ℝ) < p 2) ?_
      refine le_trans (le_of_eq ?_)
        (((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans
          (PiLp.norm_apply_le (β := fun _ : Fin 3 ↦ ℝ) _ 2))
      simp
  obtain ⟨T, β, hT, hβ, hβ1, hβ0, hTin, hTout, hTval⟩ :=
    exists_sliceTwist (D := region) isClosed_region (z₀ := c) (r := 1 / 2) (by norm_num)
      hTball n
  have hTfix : ∀ q, ‖q - c‖ ≤ 1 / 4 → sliceMap T q = q := fun q hq ↦ by
    rw [sliceMap, hTin _ (by rw [mem_closedBall_iff_norm, ← map_sub, norm_slicePoint]; linarith),
      sliceCoord_slicePoint]
  have hTfar : ∀ q, 1 / 2 ≤ ‖q - c‖ → sliceMap T q = q := fun q hq ↦ by
    rw [sliceMap, hTout _ (by rw [mem_ball_iff_norm, ← map_sub, norm_slicePoint]; linarith),
      sliceCoord_slicePoint]
  have hnear_end : ∀ i (b : Fin 2),
      ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), sliceMap T (g' i t) = g' i t := fun i b ↦ by
    have hcont : ContinuousAt (fun t ↦ ‖g' i t - c‖) ((b : ℕ) : ℝ) :=
      ((hg'.contDiff_arc i).continuous.sub continuous_const).norm.continuousAt
    by_cases hb : port i = some b
    · have : ‖g' i (b : ℕ) - c‖ < 1 / 4 := by
        rw [(hg'.port_end i b hb).2.2.1]
        exact (hK4 _ ⟨_, hg'.pos_mem hb, rfl⟩).trans_lt (by norm_num)
      filter_upwards [hcont.eventually (Iio_mem_nhds this)] with t ht
      exact hTfix _ (le_of_lt ht)
    · have : 1 / 2 < ‖g' i (b : ℕ) - c‖ :=
        lt_of_not_ge fun h ↦ (hg'.free_end i b hb).2.2.1 (hball _ h)
      filter_upwards [hcont.eventually (Ioi_mem_nhds this)] with t ht
      exact hTfar _ (le_of_lt ht)
  obtain ⟨L₃, hL₃, hL₃T⟩ : ∃ L₃ > 0, ∀ i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| ≤ L₃ →
      sliceMap T (g' i t) = g' i t := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i (b : Fin 2),
        sliceMap T (g' i ((b : ℕ) + x)) = g' i ((b : ℕ) + x) := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun b ↦ ?_
      have hcont : Tendsto (fun x : ℝ ↦ ((b : ℕ) : ℝ) + x) (𝓝 0) (𝓝 ((b : ℕ) : ℝ)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact hcont.eventually (hnear_end i b)
    obtain ⟨e, he, heP⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨e / 2, half_pos he, fun i b t ht ↦ ?_⟩
    have := heP (y := t - (b : ℕ)) (by rw [Real.dist_eq, sub_zero]; linarith) i b
    rwa [add_sub_cancel] at this
  set g'' : ι → ℝ → ℂ := fun i t ↦ sliceMap T (g' i t) with hg''def
  have hTK : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, sliceMap T (sliceSquare z ε p) = sliceSquare z ε p :=
    fun p hp ↦ hTfix _ ((hK4 _ ⟨p, hp, rfl⟩).trans (by norm_num))
  have hg''e : ∀ i (b : Fin 2), g'' i (b : ℕ) = g' i (b : ℕ) ∧
      deriv (g'' i) (b : ℕ) = deriv (g' i) (b : ℕ) := fun i b ↦ by
    have h : g'' i =ᶠ[𝓝 ((b : ℕ) : ℝ)] g' i := hnear_end i b
    exact ⟨h.self_of_nhds, h.deriv_eq⟩
  have hDg'' : ∀ i t, deriv (g'' i) t = fderiv ℝ (sliceMap T) (g' i t) (deriv (g' i) t) := fun i t ↦
    ((hT.contDiff_sliceMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hg'.contDiff_arc i).differentiable (by simp) t).hasDerivAt).deriv
  have hpos_turn : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (conj (deriv (g'' i) t) * fderiv ℝ (sliceMap T) (g' i t) (I * deriv (g' i) t)).im := by
    intro i t ht
    rw [hDg'']
    refine hT.im_conj_fderiv _ ?_
    rw [show conj (deriv (g' i) t) * (I * deriv (g' i) t) =
      I * (conj (deriv (g' i) t) * deriv (g' i) t) by ring, ← normSq_eq_conj_mul_self]
    simpa using hg'.deriv_ne_zero i t ht
  have hg''N : IsPlaneNet (sliceSquare z ε) g'' port pos := by
    refine ⟨hg'.contDiff_square, hg'.injOn_square, hg'.injective_fderiv, hg'.mapsTo_square,
      fun i ↦ hT.contDiff_sliceMap.comp (hg'.contDiff_arc i), fun i t ht e ↦ ?_,
      fun p hp q hq e ↦ hg'.injOn_arc hp hq (hT.injective_sliceMap e), fun i t ht ↦ ?_,
      fun i b hb ↦ ?_, fun i b hb ↦ ?_⟩
    · have := hpos_turn i t ht
      rw [e] at this
      simp at this
    · obtain ⟨h1, h2⟩ := hg'.arc_mem i t ht
      refine ⟨?_, ?_⟩
      · rw [slice_eq] at h1 ⊢
        exact hT.mapsTo h1
      · rintro ⟨p, hp, e⟩
        exact h2 ⟨p, hp, hT.injective_sliceMap ((hTK p hp).trans e)⟩
    · rw [(hg''e i b).1, (hg''e i b).2]
      exact hg'.free_end i b hb
    · rw [(hg''e i b).1, (hg''e i b).2]
      exact hg'.port_end i b hb
  have hends'' : ∀ i (b : Fin 2), g'' i (b : ℕ) = g i (b : ℕ) := fun i b ↦
    (hg''e i b).1.trans (hends i b)
  -- no turns left
  have hwind : ∀ i, port i ≠ none →
      HasWindingGap (fun t ↦ g i t - c) (fun t ↦ g'' i t - c) 0 1 0 := fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨j, bj, hj, hgap⟩ := hn i b hb
    refine gap_legs hε hg hg''N hends'' hj hb ?_
    have hβport : β ‖g' j (bj : ℕ) - c‖ = 1 := hβ1 _ ⟨norm_nonneg _, by
      rw [(hg'.port_end j bj hj).2.2.1]
      exact (hK4 _ ⟨_, hg'.pos_mem hj, rfl⟩).trans (by norm_num)⟩
    have hβfree : β ‖g' j ((Equiv.swap 0 1 bj : Fin 2) : ℕ) - c‖ = 0 := hβ0 _
      (le_of_lt (lt_of_not_ge fun h ↦
        (hg'.free_end j _ (fun e ↦ swap_ne bj (Option.some_injective _ (hj.symm.trans e)))).2.2.1
          (hball _ h)))
    have hval : ∀ t, g'' j t - c =
        exp (2 * Real.pi * I * n * β ‖g' j t - c‖) * (g' j t - c) := fun t ↦ by
      simp only [hg''def]
      rw [hTval, add_sub_cancel_left]
      congr 2
      push_cast
      ring
    have hβc : Continuous fun t ↦ β ‖g' j t - c‖ :=
      hβ.continuous.comp ((hg'.contDiff_arc j).continuous.sub continuous_const).norm
    obtain rfl | rfl := (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) bj
    · have htw := hasWindingGap_twist (γ := g' j) (z := c) (a := 0) (b := 1) n
        (φ := fun t ↦ β ‖g' j t - c‖) hβc.continuousOn (by simpa using hβport)
        (by simpa using hβfree)
      rw [if_pos rfl] at hgap
      have h := hgap.trans htw
      rw [add_neg_cancel] at h
      exact h.congr (fun _ _ ↦ rfl) fun t _ ↦ hval t
    · have htw := (hasWindingGap_twist (γ := fun t ↦ g' j (1 - t)) (z := c) (a := 0) (b := 1) n
        (φ := fun t ↦ β ‖g' j (1 - t) - c‖) (hβc.comp (by fun_prop)).continuousOn
        (by simpa using hβport) (by simpa using hβfree)).reverse
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at hgap
      have h := hgap.trans (htw.congr (f' := fun t ↦ g' j t - c)
        (g' := fun t ↦ g'' j t - c) (fun t _ ↦ by simp) fun t _ ↦ by simp [hval])
      rwa [neg_neg, neg_add_cancel] at h
  -- through the levels
  set L : ℝ := min (min L₁ L₂) (min L₃ (1 / 4))
  have hL : L ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_min (lt_min hL₁ hL₂) (lt_min hL₃ (by norm_num)),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
  have hgeq : ∀ i, EqOn (g'' i) (g i) (Icc 0 L ∪ Icc (1 - L) 1) := fun i t ht ↦ by
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| ≤ L := by
      rcases ht with ht | ht
      · exact ⟨0, by simpa [abs_of_nonneg ht.1] using ht.2⟩
      · exact ⟨1, abs_le.2 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2, hL.1]⟩⟩
    simp only [hg''def]
    rw [hL₃T i b t (hb.trans ((min_le_right _ _).trans (min_le_left _ _))),
      hgline' i b t (hb.trans ((min_le_left _ _).trans (min_le_right _ _))),
      hgline i b t (hb.trans ((min_le_left _ _).trans (min_le_left _ _))), hends]
  have hUD : ∀ q ∈ slice, slicePoint q ∈ interior region ∧ 0 < q.im :=
    fun q hq ↦ slicePoint_mem_interior hq
  have hKcl : IsClosed K := (isCompact_Icc.image (contDiff_sliceSquare z ε).continuous).isClosed
  have hstar : ∀ i j bi bj, port i = some bi → port j = some bj →
      g i ((bi : ℕ) : ℝ) ∈ segment ℝ c (g j ((bj : ℕ) : ℝ)) → i = j := fun i j bi bj hi hj hseg ↦ by
    rw [(hg.port_end i bi hi).2.2.1, (hg.port_end j bj hj).2.2.1] at hseg
    have hp := hKside _ _ (hg.port_end i bi hi).2.1 (hg.port_end j bj hj).2.1 hseg
    exact congrArg Prod.fst (hg.injOn_arc (x₁ := (i, ((bi : ℕ) : ℝ))) (hb01 _)
      (x₂ := (j, ((bj : ℕ) : ℝ))) (hb01 _)
      (by simp only; rw [(hg.port_end i bi hi).2.2.1, (hg.port_end j bj hj).2.2.1, hp]))
  have hdir : ∀ i b, port i ≠ some b → g i ((b : ℕ) : ℝ) ∉ slice ∧
      outward (g i ((b : ℕ) : ℝ)) ≠ 0 ∧
      ∀ q ∈ slice ∪ range (fun p : ι × Fin 2 ↦ g p.1 ((p.2 : ℕ) : ℝ)),
        q ≠ g i ((b : ℕ) : ℝ) → ∀ s : ℝ, 0 ≤ s →
          q ≠ g i ((b : ℕ) : ℝ) + s • outward (g i ((b : ℕ) : ℝ)) := fun i b hb ↦ by
    obtain ⟨him, hD, hns, -⟩ := hg.free_end i b hb
    refine ⟨hns, outward_ne_zero _, fun q hq hne s hs ↦ ?_⟩
    rcases hq with hq | ⟨⟨j, b'⟩, rfl⟩
    · exact ne_outward_ray him hD hns (hUD q hq).2 (interior_subset (hUD q hq).1) hne hs
    · exact ne_outward_ray him hD hns (hg.arc_mem_or j (hb01 b')).1
        (hg.arc_mem_or j (hb01 b')).2 hne hs
  obtain ⟨Φ, hΦ, hΦK, hΦarc, hΦhom⟩ := exists_netStraightening isClosed_region
    (by norm_num : (-4 : ℝ) < 4) continuous_sliceFloor.continuousOn
    continuous_sliceCeil.continuousOn sliceFloor_lt_sliceCeil hUD hKcl hKconv
    (fun q ⟨p, hp, e⟩ ↦ e ▸ hg.mapsTo_square hp) (z := c)
    ⟨_, by norm_num [Prod.le_def], rfl⟩ hg.contDiff_arc hg''N.contDiff_arc hg.deriv_ne_zero
    hg''N.deriv_ne_zero hg.injOn_arc hg''N.injOn_arc
    (fun i t ht ↦ ⟨hg.arc_mem i t ht, hg''N.arc_mem i t ht⟩) hL hgeq (port := port)
    (fun i b hb ↦ (hg.port_end i b hb).2.2.1 ▸ ⟨_, hg.pos_mem hb, rfl⟩) hbehind
    hstar (dir := fun i b ↦ outward (g i ((b : ℕ) : ℝ)))
    hdir hlev hlev0 hnear hone hwind
  -- the composite motion
  obtain ⟨G', hG', hG'l, hG'r⟩ := hH'.exists_inverse
  obtain ⟨G, hG, hGl, hGr⟩ := hT.1.exists_inverse
  set Ψ : E3 → E3 := G' ∘ G ∘ Φ ∘ H
  have hback : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      G' (G (slicePoint (g'' i s))) = slicePoint (arc' i ((r' i).toFun s)) := fun i s hs ↦ by
    rw [hg''def, hT.slicePoint_sliceMap, hGl, ← hHarc' i s hs, hG'l]
  refine ⟨Ψ, fun p ↦ σ' (ρ p), fun i ↦ (r i).symm.trans (r' i),
    hG'.comp (hG.comp (hΦ.comp hH)), ⟨hσ'.comp hρ, ?_, fun p hp ↦ ?_⟩, fun p hp ↦ ?_,
    fun i t ht ↦ ?_, fun i ↦ ?_⟩
  · have hσb : BijOn σ' (Icc 0 1) (Icc 0 1) :=
      InvOn.bijOn ⟨fun p hp ↦ (hσρ' p hp).2.2, fun p hp ↦ (hσρ' p hp).2.1⟩
        (fun p hp ↦ (hσρ' p hp).1) hρb'.1
    exact hσb.comp hρb
  · have hmem : p ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hp with hp | ⟨i, b, hb, rfl⟩
      · rcases hp with rfl | rfl | rfl | rfl <;> norm_num [Prod.le_def]
      · exact hN.pos_mem hb
    have h := (hσρ' p hmem).2.1
    rw [hρfix' hp] at h
    show σ' (ρ p) = p
    rw [hρfix hp]
    exact h
  · have hρp := hρb.1 hp
    show G' (G (Φ (H (slicePoint (sq p))))) = _
    rw [hHsq p hp, hΦK _ ⟨_, hρp, rfl⟩]
    conv_lhs => rw [← hTK _ hρp, hT.slicePoint_sliceMap, hGl,
      ← (hσρ' _ hρp).2.2, ← hHsq' _ (hσρ' _ hρp).1, hG'l]
  · show G' (G (Φ (H (slicePoint (arc i t))))) = _
    have hs := (r i).symm.mem_Icc ht
    conv_lhs => rw [← (r i).toFun_symm t]
    show G' (G (Φ (H (slicePoint (arc i ((r i).toFun ((r i).symm.toFun t))))))) = _
    rw [hHarc i _ hs, hΦarc i _ hs, hback i _ hs]
    rfl
  -- the fields along the arc
  have hGG : IsHalfSpaceMotion region (G' ∘ G) := hG'.comp hG
  have hc'' : ContDiff ℝ ∞ fun t ↦ slicePoint (g'' i t) :=
    slicePoint.contDiff.comp (hg''N.contDiff_arc i)
  have hc : ContDiff ℝ ∞ fun t ↦ slicePoint (g i t) := slicePoint.contDiff.comp (hg.contDiff_arc i)
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t ↦ slicePoint (g'' i t)) t =
      deriv (Φ ∘ fun t ↦ slicePoint (g i t)) t := fun t ht ↦
    deriv_eqOn_of_eqOn_Icc one_pos (hc''.differentiable (by simp))
      ((hΦ.contDiff.comp hc).differentiable (by simp)) (fun s hs ↦ (hΦarc i s hs).symm) ht
  have hA : IsTransverselyHomotopic (fun t ↦ slicePoint (g'' i t))
      (fun t ↦ fderiv ℝ Φ (slicePoint (g i t)) (fderiv ℝ H (slicePoint (arc i ((r i).toFun t)))
        (slicePoint (I * deriv (arc i) ((r i).toFun t)))))
      (fun t ↦ slicePoint (I * deriv (g'' i) t)) :=
    (((hhom i).map hΦ.contDiff hΦ.injective_fderiv hc).congr hvel (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl).trans (hΦhom i)
  have hB : IsTransverselyHomotopic (fun t ↦ slicePoint (g'' i t))
      (fun t ↦ fderiv ℝ T (slicePoint (g' i t)) (fderiv ℝ H' (slicePoint (arc' i ((r' i).toFun t)))
        (slicePoint (I * deriv (arc' i) ((r' i).toFun t)))))
      (fun t ↦ slicePoint (I * deriv (g'' i) t)) := by
    have hc' : ContDiff ℝ ∞ fun t ↦ slicePoint (g' i t) :=
      slicePoint.contDiff.comp (hg'.contDiff_arc i)
    have hmap := ((hhom' i).map hT.1.contDiff hT.1.injective_fderiv hc').congr
      (c' := fun t ↦ slicePoint (g'' i t)) (fun t _ ↦ by
        congr 2
        exact funext fun s ↦ hT.slicePoint_sliceMap _) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    refine hmap.trans ?_
    have hn' : ContDiff ℝ ∞ fun t ↦ fderiv ℝ (sliceMap T) (g' i t) (I * deriv (g' i) t) :=
      ((hT.contDiff_sliceMap.fderiv_right (by simp)).comp (hg'.contDiff_arc i)).clm_apply
        (contDiff_const.mul (contDiff_infty_iff_deriv.1 (hg'.contDiff_arc i)).2)
    refine (isTransverselyHomotopic_left (hg''N.contDiff_arc i) hn'.contDiffOn (hpos_turn i)
      fun t ht ↦ ?_).congr (fun _ _ ↦ rfl) (fun t _ ↦ hT.fderiv_slicePoint _ _) fun _ _ ↦ rfl
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    have hid : sliceMap T =ᶠ[𝓝 (g' i (b : ℕ))] id := by
      have hcont : ContinuousAt (fun q ↦ ‖q - c‖) (g' i (b : ℕ)) :=
        (continuous_id.sub continuous_const).norm.continuousAt
      by_cases hb : port i = some b
      · have : ‖g' i (b : ℕ) - c‖ < 1 / 4 := by
          rw [(hg'.port_end i b hb).2.2.1]
          exact (hK4 _ ⟨_, hg'.pos_mem hb, rfl⟩).trans_lt (by norm_num)
        filter_upwards [hcont.eventually (Iio_mem_nhds this)] with q hq
        exact hTfix q (le_of_lt hq)
      · have : 1 / 2 < ‖g' i (b : ℕ) - c‖ :=
          lt_of_not_ge fun h ↦ (hg'.free_end i b hb).2.2.1 (hball _ h)
        filter_upwards [hcont.eventually (Ioi_mem_nhds this)] with q hq
        exact hTfar q (le_of_lt hq)
    rw [(hg''e i b).2, hid.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply,
      show conj (deriv (g' i) (b : ℕ)) * (I * deriv (g' i) (b : ℕ)) =
        I * (conj (deriv (g' i) (b : ℕ)) * deriv (g' i) (b : ℕ)) by ring,
      ← normSq_eq_conj_mul_self]
    simp
  -- back to the arcs and their parameters
  have hAB := ((hA.trans hB.symm).map hGG.contDiff hGG.injective_fderiv hc'')
  have hvel' : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t ↦ slicePoint (arc' i ((r' i).toFun t))) t =
      deriv ((G' ∘ G) ∘ fun t ↦ slicePoint (g'' i t)) t := fun t ht ↦
    deriv_eqOn_of_eqOn_Icc one_pos
      ((slicePoint.contDiff.comp ((hN'.contDiff_arc i).comp (r' i).smooth)).differentiable
        (by simp)) ((hGG.contDiff.comp hc'').differentiable (by simp))
      (fun s hs ↦ (hback i s hs).symm) ht
  have hfin : IsTransverselyHomotopic (fun t ↦ slicePoint (arc' i ((r' i).toFun t)))
      (fun t ↦ fderiv ℝ Ψ (slicePoint (arc i ((r i).toFun t)))
        (slicePoint (I * deriv (arc i) ((r i).toFun t))))
      (fun t ↦ slicePoint (I * deriv (arc' i) ((r' i).toFun t))) := by
    refine hAB.congr hvel' (fun t ht ↦ ?_) fun t ht ↦ ?_
    · have h1 : Φ (H (slicePoint (arc i ((r i).toFun t)))) = slicePoint (g'' i t) := by
        rw [hHarc i t ht, hΦarc i t ht]
      show fderiv ℝ ((G' ∘ G) ∘ (Φ ∘ H)) _ _ = _
      rw [fderiv_comp _ (hGG.contDiff.differentiable (by simp) _)
          ((hΦ.comp hH).contDiff.differentiable (by simp) _),
        fderiv_comp _ (hΦ.contDiff.differentiable (by simp) _)
          (hH.contDiff.differentiable (by simp) _)]
      simp only [ContinuousLinearMap.comp_apply, comp_apply, h1]
      rw [hHarc i t ht]
    · have h2 : slicePoint (g'' i t) = T (H' (slicePoint (arc' i ((r' i).toFun t)))) := by
        rw [hHarc' i t ht, ← hT.slicePoint_sliceMap]
      have hlinv : LeftInverse (G' ∘ G) (T ∘ H') := fun x ↦ by
        show G' (G (T (H' x))) = x
        rw [hGl, hG'l]
      have h3 := (hT.1.comp hH').fderiv_leftInverse (hGG.contDiff.differentiable (by simp)) hlinv
        (slicePoint (arc' i ((r' i).toFun t)))
        (slicePoint (I * deriv (arc' i) ((r' i).toFun t)))
      rw [fderiv_comp _ (hT.1.contDiff.differentiable (by simp) _)
        (hH'.contDiff.differentiable (by simp) _)] at h3
      simp only [ContinuousLinearMap.comp_apply, comp_apply, hHarc' i t ht] at h3
      simp only [h2, hHarc' i t ht]
      exact h3.symm
  refine (hfin.reparam ((slicePoint.contDiff.comp ((hN'.contDiff_arc i).comp
    (r' i).smooth)).differentiable (by simp)) (r i).symm).congr (fun _ _ ↦ rfl) (fun t _ ↦ ?_)
      fun _ _ ↦ rfl
  have e : (r i).toFun ((r i).symm.toFun t) = t := (r i).toFun_symm t
  simp only [comp_apply, e]

end IsPlaneNet

end Canon.RoundPants

end
