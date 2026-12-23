import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetEnds

/-!
# The net of the shell in the slice of the round pants

The square and the arcs of the net in the shell, read in space, are a net in the slice: the arcs
stay in it, miss each other and the square, and end at their places at right angles to its side.

## Main results

* `Canon.PantsShell.isPlaneNet_net`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

open RoundPants (slice slot slots slotPort sphereCentre core speed coreX coreZ speedX speedZ)

/-! ### The interior -/

theorem leftHeight_strict {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    leftHeight t ∈ Ioo (-sphereHeight) sphereHeight := by
  obtain ⟨h₀, h₁⟩ := ht
  obtain ⟨a, b⟩ := sphereHeight_mem
  unfold leftHeight
  constructor
  · nlinarith [mul_pos (sub_pos.2 h₁) (show (0 : ℝ) < sphereHeight - 1 / 10 by linarith),
      mul_pos h₀ (sub_pos.2 h₁)]
  · nlinarith [mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ 9 / 10 + sphereHeight by linarith)]

theorem netArc_mem_slice {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    netArc i t ∈ slice := by
  obtain ⟨h₀, h₁⟩ := ht
  obtain ⟨a, b⟩ := sphereHeight_mem
  have := legLane_mem.2
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · rw [netArc_zero_eq]
    exact neg_conj_mem_slice (rightOuter_mem_slice ⟨by linarith, by linarith⟩)
  · exact mem_slice_of_lane ⟨middleLane_mem.1, by linarith [middleLane_mem.2]⟩
      ⟨by nlinarith, by nlinarith⟩
  · exact rightOuter_mem_slice ⟨h₀, h₁⟩
  · exact absurd rfl hi
  · exact mem_slice_of_lane ⟨by linarith [leftLane_ge t], by linarith [(leftLane_le t).1]⟩
      (leftHeight_strict ⟨h₀, h₁⟩)
  · exact mem_slice_of_lane ⟨by linarith [(rightLane_mem t).1, legLane_mem.1],
      by linarith [(rightLane_mem t).2]⟩ ⟨by nlinarith, by nlinarith⟩

theorem re_planePos_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (w : ℝ) : 0 < (planePos u w).re := by
  rw [planePos_re]
  exact div_pos (mul_pos (Real.exp_pos w) (by nlinarith [hu.1, hu.2])) (by positivity)

/-- A lane between the square and the legs is on the near side of the diagonal. -/
theorem near_planePos {u : ℝ} (hu : u ∈ Ioc (1 : ℝ) (19 / 10)) (w : ℝ) :
    0 < -(planePos u w).re ∧ -(planePos u w).re < (planePos u w).im := by
  have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have he := Real.exp_pos w
  rw [planePos_re, planePos_im, ← neg_div]
  refine ⟨div_pos ?_ h2, (div_lt_div_iff_of_pos_right h2).2 ?_⟩
  · nlinarith [mul_pos he (show 0 < u ^ 2 - 1 by nlinarith [hu.1])]
  · nlinarith [mul_pos he (show 0 < 2 * u + 1 - u ^ 2 by nlinarith [hu.1, hu.2])]

theorem far_shellArc_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (shellArc 0 t).im < -(shellArc 0 t).re ∧ normSq (shellArc 0 t) < 1 := by
  obtain ⟨h1, h2⟩ := outer_bounds (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨?_, ?_⟩
  · rw [shellArc_zero_eq, div_ofReal_im, div_ofReal_re, ← neg_div]
    exact (div_lt_div_iff_of_pos_right (by linarith)).2 h1
  · rw [shellArc_zero_apply, map_inv₀, normSq_conj]
    exact inv_lt_one_of_one_lt₀ h2

/-- Four classes in the half plane part the arcs and the square. -/
theorem shellArc_class {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (i = 0 → (shellArc i t).im < -(shellArc i t).re ∧ normSq (shellArc i t) < 1) ∧
    (i = 1 → 0 < (shellArc i t).re) ∧
    (i = 2 → (shellArc i t).im < -(shellArc i t).re ∧ 1 < normSq (shellArc i t)) ∧
    (i = 4 ∨ i = 5 → 0 < -(shellArc i t).re ∧ -(shellArc i t).re < (shellArc i t).im) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact far_shellArc_zero ht
  · rintro rfl; exact re_planePos_pos middleLane_mem _
  · rintro rfl; exact outer_bounds ht
  · have := legLane_mem
    obtain ⟨hs₁, hs₂⟩ := sqrt_three_mem
    have h3 : legLane = √3 := rfl
    rintro (rfl | rfl)
    · exact near_planePos ⟨by linarith [leftLane_ge t], by linarith [(leftLane_le t).1]⟩ _
    · exact near_planePos ⟨by linarith [(rightLane_mem t).1], by linarith [(rightLane_mem t).2]⟩ _

/-- The leg to the left sphere has reached its lane below the square. -/
theorem leftLeg_position {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t < 1 / (9 / 10 + sphereHeight) → 0 < t → -1 / 10 < leftHeight t) ∧
    (1 / (9 / 10 + sphereHeight) ≤ t → t ≤ 2 / 3 → leftLane t = 29 / 20) ∧
    (2 / 3 < t → leftHeight t < -3 / 10) := by
  obtain ⟨a, b⟩ := sphereHeight_mem
  obtain ⟨h₀, h₁⟩ := ht
  refine ⟨fun h h0 ↦ ?_, fun h h' ↦ ?_, fun h ↦ ?_⟩
  · rw [lt_div_iff₀ (by linarith)] at h
    unfold leftHeight
    nlinarith
  · rw [div_le_iff₀ (by linarith)] at h
    rw [leftLane, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by nlinarith),
      Real.smoothTransition.zero_of_nonpos (show 4 * t - 8 / 3 ≤ 0 by linarith)]
    norm_num
  · unfold leftHeight
    nlinarith [mul_nonneg (sub_nonneg.2 h.le)
      (show 0 ≤ (9 / 10 + sphereHeight) * (t + 2 / 3) - 1 by nlinarith)]

theorem injOn_leftLeg : InjOn (shellArc 4) (Icc 0 1) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → shellArc 4 s ≠ shellArc 4 t := by
    intro s hs t ht hst h
    obtain ⟨hl, hw⟩ := (planePos_inj (by linarith [leftLane_ge s])
      (by linarith [leftLane_ge t])).1 (h : planePos _ _ = planePos _ _)
    obtain ⟨a, b⟩ := sphereHeight_mem
    have hsum : (9 / 10 + sphereHeight) * (s + t) = 1 := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hst.ne) ?_
      unfold leftHeight at hw
      linear_combination -hw
    have hs3 : s < 1 / 3 := by nlinarith
    have ht3 : t ≤ 2 / 3 := by nlinarith [hs.1]
    have hS : Real.smoothTransition (3 * s) < Real.smoothTransition (3 * t) := by
      rcases le_or_gt t (1 / 3) with h' | h'
      · exact smoothTransition_strictMonoOn ⟨by linarith [hs.1], by linarith⟩
          ⟨by linarith [ht.1], by linarith⟩ (by linarith)
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith)]
        exact Real.smoothTransition.lt_one_of_lt_one (by linarith)
    unfold leftLane at hl
    rw [Real.smoothTransition.zero_of_nonpos (show 4 * s - 8 / 3 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 4 * t - 8 / 3 ≤ 0 by linarith)] at hl
    linarith
  intro s hs t ht h
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd h (key s hs t ht hst)
  · exact hst
  · exact absurd h.symm (key t ht s hs hst)

theorem legs_disjoint {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    shellArc 4 s ≠ shellArc 5 t := fun h ↦ by
  obtain ⟨hl, hw⟩ := (planePos_inj (by linarith [leftLane_ge s])
    (by linarith [(rightLane_mem t).1, legLane_mem.1])).1 (h : planePos _ _ = planePos _ _)
  have := (rightLane_mem t).1
  have h3 : legLane = √3 := rfl
  have := sqrt_three_mem.1
  rcases le_or_gt s (2 / 3) with h' | h'
  · linarith [(leftLane_le s).2 h']
  · have := (leftLeg_position hs).2.2 h'
    nlinarith [sphereHeight_mem.1, ht.1]

theorem injOn_shellArc :
    InjOn (fun p : Fin 6 × ℝ ↦ shellArc p.1 p.2) {p | p.1 ≠ 3 ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
  rintro ⟨i, s⟩ ⟨hi, hs⟩ ⟨j, t⟩ ⟨hj, ht⟩ h
  dsimp only at h hi hj hs ht
  obtain ⟨a, b⟩ := sphereHeight_mem
  have hci := shellArc_class hi hs
  have hcj := shellArc_class hj ht
  rw [h] at hci
  have hout : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → rightOuter u = rightOuter v → u = v :=
    fun u v hu hv e ↦ strictAntiOn_outerHeight.injOn hu hv
      (by rw [← im_rightOuter, ← im_rightOuter, e])
  by_cases hij : i = j
  · subst hij
    refine Prod.ext rfl (show s = t from ?_)
    obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
    · have e := congrArg (fun z : ℂ ↦ (conj z)⁻¹) h
      simp only [shellArc_zero_apply, map_inv₀, Complex.conj_conj, inv_inv] at e
      linarith [hout _ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ e]
    · obtain ⟨-, hw⟩ := (planePos_inj middleLane_mem.1 middleLane_mem.1).1
        (h : planePos _ _ = planePos _ _)
      nlinarith
    · exact hout s t hs ht h
    · exact absurd rfl hi
    · exact injOn_leftLeg hs ht h
    · obtain ⟨-, hw⟩ := (planePos_inj (by linarith [(rightLane_mem s).1, legLane_mem.1])
        (by linarith [(rightLane_mem t).1, legLane_mem.1])).1 (h : planePos _ _ = planePos _ _)
      nlinarith
  · exfalso
    obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i <;>
      obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six j
    all_goals first
      | exact hij rfl
      | exact hi rfl
      | exact hj rfl
      | exact legs_disjoint hs ht h
      | exact legs_disjoint ht hs h.symm
      | (simp at hci hcj; obtain ⟨_, _⟩ := hci; linarith [im_shellArc_pos hj t])
      | (simp at hci hcj; obtain ⟨_, _⟩ := hcj; linarith [im_shellArc_pos hj t])

theorem netArc_notMem_square {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    netArc i t ∉ netSquare '' Icc 0 1 := by
  rintro ⟨p, hp, hpe⟩
  have h : shellSquare p = shellArc i t :=
    injOn_ofShellSlice (im_shellSquare_pos p) (im_shellArc_pos hi t) hpe
  rw [shellSquare_of_mem hp] at h
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at p1 p2 p3 p4
  have hcl := shellArc_class hi (Ioo_subset_Icc_self ht)
  have hsq := near_planePos (u := 19 / 10 - 3 / 10 * p.1) ⟨by linarith, by linarith⟩
    (-3 / 10 + 1 / 5 * p.2)
  rw [h] at hsq
  obtain ⟨a, b⟩ := sphereHeight_mem
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · linarith [(hcl.1 rfl).1, hsq.2]
  · linarith [hcl.2.1 rfl, hsq.1]
  · linarith [(hcl.2.2.1 rfl).1, hsq.2]
  · exact hi rfl
  · obtain ⟨hl, hw⟩ := (planePos_inj (by linarith) (by linarith [leftLane_ge t])).1
      (h : planePos _ _ = planePos _ _)
    obtain ⟨k1, k2, k3⟩ := leftLeg_position (Ioo_subset_Icc_self ht)
    rcases lt_or_ge t (1 / (9 / 10 + sphereHeight)) with h' | h'
    · linarith [k1 h' ht.1]
    · rcases le_or_gt t (2 / 3) with h'' | h''
      · linarith [k2 h' h'']
      · linarith [k3 h'']
  · obtain ⟨-, hw⟩ := (planePos_inj (by linarith) (by
      linarith [(rightLane_mem t).1, legLane_mem.1])).1 (h : planePos _ _ = planePos _ _)
    nlinarith [ht.1]

theorem deriv_netArc_ne_zero {i : Fin 6} (hi : i ≠ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (netArc i) t ≠ 0 := by
  obtain ⟨a, b⟩ := sphereHeight_mem
  have hscale : ∀ {j : Fin 6} {s : ℝ} {d : ℂ}, j ≠ 3 → HasDerivAt (shellArc j) d s → d ≠ 0 →
      deriv (netArc j) s ≠ 0 := fun {j s d} hj hd hne ↦ by
    rw [(hasDerivAt_netArc hj hd).deriv]
    refine mul_ne_zero (div_ne_zero (by simp) (pow_ne_zero 2 fun e ↦ ?_)) hne
    exact (im_shellArc_pos hj s).ne' (by simpa using congrArg Complex.im e)
  have hout : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → deriv (netArc 2) s ≠ 0 := fun {s} hs ↦
    hscale (by decide) (contDiff_rightOuter.differentiable (by simp) s).hasDerivAt
      (deriv_rightOuter_ne_zero hs)
  obtain rfl | rfl | rfl | rfl | rfl | rfl := RoundPants.fin_six i
  · rw [deriv_netArc_zero]
    exact fun e ↦ hout (s := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ((map_eq_zero _).1 e)
  · exact hscale hi (hasDerivAt_lane_one t)
      (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (planePos_ne_zero _ _))
  · exact hout ht
  · exact absurd rfl hi
  · refine hscale hi (hasDerivAt_planePos (hasDerivAt_leftLane t) (hasDerivAt_leftHeight t))
      (mul_ne_zero (fun e ↦ ?_) (planePos_ne_zero _ _))
    obtain ⟨hr, hz⟩ := eq_zero_of_add_mul_dir e
    have hlt : 3 * t < 1 ∧ 0 < 3 * t := by constructor <;> nlinarith
    rw [deriv_smoothTransition_eq_zero (.inl (show 4 * t - 8 / 3 ≤ 0 by linarith))] at hz
    linarith [deriv_smoothTransition_pos hlt.2 hlt.1]
  · obtain ⟨d, hd⟩ := hasDerivAt_height_five t
    refine hscale hi hd (mul_ne_zero (fun e ↦ ?_) (planePos_ne_zero _ _))
    linarith [(eq_zero_of_add_mul_dir e).1]

/-! ### The ports -/

theorem netArc_port {i : Fin 6} (hi : i = 4 ∨ i = 5) :
    netArc i 0 = netSquare (netPlace i) ∧
      ∃ a : ℝ, 0 < a ∧ deriv (netArc i) 0 = a • fderiv ℝ netSquare (netPlace i) (0, 1) := by
  obtain ⟨a, b⟩ := sphereHeight_mem
  have hm : ∀ {j : Fin 6}, j = 4 ∨ j = 5 → netPlace j ∈ Icc (0 : ℝ × ℝ) 1 := by
    rintro j (rfl | rfl) <;> norm_num [netPlace_four, netPlace_five, Prod.le_def]
  have hval : shellArc i 0 = shellSquare (netPlace i) := by
    rw [shellSquare_of_mem (hm hi)]
    rcases hi with rfl | rfl
    · show planePos (leftLane 0) (leftHeight 0) = _
      congr 1
      · rw [leftLane_zero]; norm_num [netPlace_four]
      · norm_num [leftHeight, netPlace_four]
    · show planePos (9 / 5 + (legLane - 9 / 5) * bend 0)
        (-1 / 10 + (sphereHeight + 1 / 10) * 0) = _
      congr 1
      · rw [bend_of_le (by norm_num)]; norm_num [netPlace_five]
      · norm_num [netPlace_five]
  refine ⟨congrArg ofShellSlice hval, ?_⟩
  have hd : ∃ w : ℝ, 0 < w ∧ HasDerivAt (shellArc i) ((w : ℂ) * shellArc i 0) 0 := by
    rcases hi with rfl | rfl
    · exact ⟨_, by norm_num, hasDerivAt_lane_four (.inl rfl)⟩
    · exact ⟨_, by linarith, hasDerivAt_lane_five (.inl rfl)⟩
  obtain ⟨w, hw, hd⟩ := hd
  refine ⟨5 * w, by linarith, ?_⟩
  rw [(hasDerivAt_netArc (by rcases hi with rfl | rfl <;> decide) hd).deriv, hval,
    fderiv_netSquare (hm hi), Complex.real_smul]
  push_cast
  ring

theorem square_turn {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ∃ κ : ℝ, 0 < κ ∧
      I * fderiv ℝ netSquare p (1, 0) = κ • fderiv ℝ netSquare p (0, 1) := by
  refine ⟨3 / (1 + (19 / 10 - 3 / 10 * p.1) ^ 2), by positivity, ?_⟩
  rw [fderiv_netSquare hp, fderiv_netSquare hp, Complex.real_smul]
  push_cast
  linear_combination (-(2 * √3 / (shellSquare p + 1) ^ 2 * shellSquare p) * (3 / 5) /
    (1 + (19 / 10 - 3 / 10 * p.1 : ℂ) ^ 2)) * I_sq

theorem slot_ne_three (l : ℤ) (i : Fin (slots l (-l)).length) : slot l (-l) i ≠ 3 := fun h ↦ by
  have := (RoundPants.mem_slots l (-l)).1 (RoundPants.slot_mem l (-l) i)
  rw [h] at this
  simp [RoundPants.legDegree] at this

/-- The net of the shell is a net in the slice, with the places of the round pants. -/
theorem isPlaneNet_net (l : ℤ) :
    RoundPants.IsPlaneNet netSquare (fun i ↦ netArc (slot l (-l) i))
      (fun i ↦ slotPort (slot l (-l) i)) fun i ↦ netPlace (slot l (-l) i) where
  contDiff_square := contDiff_netSquare
  injOn_square := injOn_netSquare
  injective_fderiv _ hp := injective_fderiv_netSquare hp
  mapsTo_square p _ := netSquare_mem_slice p
  contDiff_arc i := contDiff_netArc (slot_ne_three l i)
  deriv_ne_zero i _ ht := deriv_netArc_ne_zero (slot_ne_three l i) ht
  injOn_arc := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    have e := injOn_shellArc (x₁ := (slot l (-l) i, s)) ⟨slot_ne_three l i, hs⟩
      (x₂ := (slot l (-l) j, t)) ⟨slot_ne_three l j, ht⟩
      (injOn_ofShellSlice (im_shellArc_pos (slot_ne_three l i) s)
        (im_shellArc_pos (slot_ne_three l j) t) h)
    exact Prod.ext ((RoundPants.nodup_slots l (-l)).injective_get (congrArg Prod.fst e))
      (congrArg Prod.snd e :)
  arc_mem i _ ht := ⟨netArc_mem_slice (slot_ne_three l i) ht,
    netArc_notMem_square (slot_ne_three l i) ht⟩
  free_end i b hb := by
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
    have hi := slot_ne_three l i
    obtain ⟨he, a, ha, hd⟩ := netArc_free (RoundPants.offset l (-l)) hi hb
    obtain ⟨c, hc, hs⟩ := RoundPants.exists_radial_speed (RoundPants.offset l (-l))
      (slot l (-l) i) b hb
    have hpos : 0 < (netArc (slot l (-l) i) (b : ℕ)).im :=
      im_ofShellSlice_pos (im_shellArc_pos hi _)
    refine ⟨hpos, ?_, ?_, a * c, mul_ne_zero ha.ne' hc, by rw [hd, hs, he, smul_smul]⟩
    · rw [he, slicePoint_sliceCoord rfl]
      exact RoundPants.core_mem_region (RoundPants.offset_mem l (-l)) _ hbI
    · rw [he, RoundPants.mem_slice]
      rintro ⟨-, h4, h1, h2⟩
      simp only [← sq_lt_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num),
        ← sq_lt_sq₀ zero_le_one (norm_nonneg _), Complex.sq_norm, normSq_apply] at h4 h1 h2
      revert hb hi h4 h1 h2
      generalize slot l (-l) i = j
      intro hb hi
      fin_cases j <;> fin_cases b <;>
        simp [slotPort, core, coreX, coreZ, RoundPants.bend, RoundPants.squareHalf] at hb hi ⊢ <;>
        (try ring_nf) <;> norm_num
  port_end i b hb := by
    have hi := slot_ne_three l i
    have key : (slot l (-l) i = 4 ∨ slot l (-l) i = 5) ∧ b = 0 := by
      revert hb hi
      generalize slot l (-l) i = j
      revert j b
      decide
    obtain ⟨h45, rfl⟩ := key
    have hm : netPlace (slot l (-l) i) ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases h45 with h | h <;> rw [h] <;> norm_num [netPlace_four, netPlace_five, Prod.le_def]
    obtain ⟨hv, a, ha, hd⟩ := netArc_port h45
    refine ⟨?_, ?_, by simpa using hv, ⟨a, ha, by simpa using hd⟩, square_turn hm⟩ <;>
      rcases h45 with h | h <;> rw [h] <;> norm_num [netPlace_four, netPlace_five]

end Canon.PantsShell

end
