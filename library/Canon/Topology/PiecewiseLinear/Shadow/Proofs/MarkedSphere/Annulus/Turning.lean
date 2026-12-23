/-
Injective functions of a disc turn round their zero along the rim.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.LoopMaps
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Perimeter

/-!
# Turning and lifts

An injective continuous function on a disc that vanishes at an inner point turns an odd number of
times round it along the rim.  So a closed curve in the rim along which the function does not turn
has a closed lift to the line over the rim, and a closed function of the parameter of a circle is
a function on the circle.

## Main results

* `Canon.MarkedSphere.logChange_ne_zero_of_odd`: odd curves turn.
* `Canon.MarkedSphere.logChange_ne_zero_of_injOn`: injective functions of the square.
* `Canon.MarkedSphere.exists_lift_of_logChange_eq_zero`: **the closed lift.**
* `Canon.MarkedSphere.IsLoopParam.exists_continuousOn`: functions on the circle.
-/

noncomputable section

open Set Topology Function Complex
open scoped Real

namespace Canon.MarkedSphere

/-- A curve without zeros whose second half is the negative of the first turns. -/
theorem logChange_ne_zero_of_odd {g : unitInterval → ℂ} (hg : Continuous g) (h0 : ∀ s, g s ≠ 0)
    (hodd : ∀ s t : unitInterval, (t : ℝ) = s + 1 / 2 → g t = -g s) : logChange g ≠ 0 := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hg h0
  let first : unitInterval → unitInterval := fun s ↦
    ⟨s / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  let second : unitInterval → unitInterval := fun s ↦
    ⟨s / 2 + 1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hc₁ : Continuous first := (continuous_subtype_val.div_const 2).subtype_mk _
  have hc₂ : Continuous second :=
    ((continuous_subtype_val.div_const 2).add continuous_const).subtype_mk _
  have hint : ∀ s, ∃ n : ℤ, ℓ (second s) - ℓ (first s) - π * I = n * (2 * π * I) := fun s ↦ by
    rw [← exp_eq_one_iff, exp_sub, exp_sub, hexp, hexp, hodd (first s) (second s) rfl,
      exp_pi_mul_I]
    simp [h0 (first s)]
  have hD := eq_of_continuous_of_forall_exists_int_mul
    (((hℓ.comp hc₂).sub (hℓ.comp hc₁)).sub continuous_const) hint 0 1
  obtain ⟨n, hn⟩ := hint 0
  have e1 : first 0 = 0 := Subtype.ext (by simp [first])
  have e2 : second 1 = 1 := Subtype.ext (by simp [second]; norm_num)
  have e3 : first 1 = second 0 := Subtype.ext (by simp [first, second])
  simp only [Pi.sub_apply, comp_apply, e1, e2, e3] at hD hn
  rw [logChange_eq hℓ hexp,
    show ℓ 1 - ℓ 0 = ((2 * n + 1 : ℤ) : ℂ) * (2 * π * I) by push_cast; linear_combination 2 * hn - hD]
  exact mul_ne_zero (Int.cast_ne_zero.2 (by omega)) two_pi_I_ne_zero

/-- The boundary of the square, run once, the second half opposite to the first. -/
theorem exists_odd_loop : ∃ γ : ℝ → Fin 2 → ℝ, IsLoopParam γ (plSphere 1) ∧
    ∀ s ∈ Icc (0 : ℝ) (1 / 2), γ (s + 1 / 2) = -γ s := by
  have hnorm : ∀ {y : Fin 2 → ℝ}, y ∈ plSphere 1 ↔ ‖y‖ = 1 := fun {y} ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
  have hr : ∀ s ∈ Ico (0 : ℝ) 1, 8 * s - 1 ∈ Ico (-1 : ℝ) 7 := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun s ↦ perimeter (8 * s - 1), ⟨?_, fun s hs t ht he ↦ ?_, ?_, ?_⟩, fun s hs ↦ ?_⟩
  · refine affineOn_perimeter ((isPiecewiseAffineOn_continuousAffineMap
      ((8 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1) _).congr
        fun t _ ↦ ?_)
    simp
  · have := congrArg arcLength he
    rw [arcLength_perimeter (hr s hs), arcLength_perimeter (hr t ht)] at this
    linarith
  · have := perimeter_add_eight (u := -1) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this.symm
  · refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hnorm.2 (norm_perimeter ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := perimeter_arcLength (hnorm.1 hy)
      refine ⟨(arcLength y + 1) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      show perimeter (8 * ((arcLength y + 1) / 8) - 1) = y
      rw [show 8 * ((arcLength y + 1) / 8) - 1 = arcLength y by ring, h3]
  · show perimeter (8 * (s + 1 / 2) - 1) = -perimeter (8 * s - 1)
    rw [show 8 * (s + 1 / 2) - 1 = 8 * s - 1 + 2 + 2 by ring,
      perimeter_add_two (by linarith [hs.1]) (by linarith [hs.2]),
      perimeter_add_two (by linarith [hs.1]) (by linarith [hs.2])]
    funext i
    fin_cases i <;> simp

/-- An injective function of the square with its zero at the centre turns along the boundary. -/
theorem logChange_ne_zero_of_injOn {f : (Fin 2 → ℝ) → ℂ} (hf : ContinuousOn f (plBall 2))
    (hinj : InjOn f (plBall 2)) (hf0 : f 0 = 0) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLoopParam γ (plSphere 1))
    (hodd : ∀ s ∈ Icc (0 : ℝ) (1 / 2), γ (s + 1 / 2) = -γ s) :
    logChange (fun s : unitInterval ↦ f (γ s)) ≠ 0 := by
  have hmem : ∀ s : unitInterval, γ s ∈ plSphere 1 := fun s ↦
    hγ.image ▸ mem_image_of_mem γ s.2
  have hball : ∀ (c : ℝ) (s : unitInterval), |c| ≤ 1 → c • γ s ∈ plBall 2 := fun c s hc i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_one₀ hc (abs_nonneg _) ((hmem s).1 i)
  let a : unitInterval → ℝ := fun τ ↦ (1 + τ)⁻¹
  have ha : ∀ τ : unitInterval, (0 : ℝ) < 1 + τ := fun τ ↦ by linarith [τ.2.1]
  let G : unitInterval × unitInterval → ℂ := fun p ↦
    f (a p.2 • γ p.1) - f ((-(p.2 : ℝ) * a p.2) • γ p.1)
  have hb : ∀ τ : unitInterval, |a τ| ≤ 1 ∧ |-(τ : ℝ) * a τ| ≤ 1 := fun τ ↦ by
    have h1 : |a τ| ≤ 1 := by
      rw [abs_inv, abs_of_pos (ha τ)]
      exact inv_le_one_of_one_le₀ (by linarith [τ.2.1])
    refine ⟨h1, ?_⟩
    rw [abs_mul, abs_neg, abs_of_nonneg τ.2.1]
    exact mul_le_one₀ τ.2.2 (abs_nonneg _) h1
  have hγc : Continuous fun s : unitInterval ↦ γ s :=
    hγ.pl.1.comp_continuous continuous_subtype_val fun s ↦ s.2
  have hac : Continuous a :=
    (continuous_const.add continuous_subtype_val).inv₀ fun τ ↦ (ha τ).ne'
  have hG : Continuous G :=
    (hf.comp_continuous ((hac.comp continuous_snd).smul (hγc.comp continuous_fst))
      fun p ↦ hball _ _ (hb p.2).1).sub
    (hf.comp_continuous ((((continuous_subtype_val.comp continuous_snd).neg).mul
      (hac.comp continuous_snd)).smul (hγc.comp continuous_fst)) fun p ↦ hball _ _ (hb p.2).2)
  have hG0 : ∀ p, G p ≠ 0 := fun p h ↦ by
    have he := hinj (hball _ _ (hb p.2).1) (hball _ _ (hb p.2).2) (sub_eq_zero.1 h)
    obtain ⟨-, i, hi⟩ := hmem p.1
    have := congrFun he i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at this
    have hne : γ p.1 i ≠ 0 := fun h ↦ by simp [h] at hi
    have h' := mul_right_cancel₀ hne this
    have : a p.2 * (1 + p.2) = 0 := by linear_combination h'
    simp [a, (ha p.2).ne'] at this
  have hends : (fun u : unitInterval ↦ G (1, u)) = fun u ↦ G (0, u) := by
    funext u
    simp only [G, Set.Icc.coe_zero, Set.Icc.coe_one, hγ.closed]
  have hbot : (fun s : unitInterval ↦ G (s, 0)) = fun s : unitInterval ↦ f (γ s) := by
    funext s
    simp [G, a, hf0]
  have h := logChange_boundary hG hG0
  rw [hends, hbot] at h
  rw [show logChange (fun s : unitInterval ↦ f (γ s)) = logChange fun s ↦ G (s, 1) by
    linear_combination h]
  refine logChange_ne_zero_of_odd (hG.comp (continuous_id.prodMk continuous_const))
    (fun s ↦ hG0 _) fun s t hst ↦ ?_
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨s.2.1, by linarith [t.2.2]⟩
  simp only [G, a, Set.Icc.coe_one, hst, hodd _ hs, smul_neg, neg_mul, one_mul, neg_smul, neg_neg,
    neg_sub]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The closed lift.**  A closed curve in the rim of a disc along which an injective function,
zero at an inner point, does not turn has a closed lift. -/
theorem exists_lift_of_logChange_eq_zero {D RB : Set F} (hD : Ends.IsPLCell 1 D RB) {ν : F → ℂ}
    (hν : ContinuousOn ν D) (hinj : InjOn ν D) {c : F} (hc : c ∈ D) (hcR : c ∉ RB) (hν0 : ν c = 0)
    {q : unitInterval → F} (hq : Continuous q) (hqR : ∀ s, q s ∈ RB) (hloop : q 0 = q 1)
    (hturn : logChange (fun s ↦ ν (q s)) = 0) :
    ∃ (β : ℝ → F) (f : unitInterval → ℝ), IsLoopParam β RB ∧ Continuous f ∧
      (∀ s, loopCover β (f s) = q s) ∧ f 0 = f 1 := by
  obtain ⟨γ₀, hγ₀, hodd⟩ := exists_odd_loop
  obtain ⟨j₀, -, -, -, -, hjs, -⟩ := hD.exists_chart
  have hball : Ends.IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), image_id _⟩
  obtain ⟨j, hj, hjs', hj0⟩ := hball.exists_extend hD hjs (Ends.zero_mem_plBall_sdiff 1).1
    (Ends.zero_mem_plBall_sdiff 1).2 hc hcR
  have hj' : IsPiecewiseAffineBijOn j (plSphere 1) RB := hjs.congr hjs'
  set β := j ∘ γ₀
  have hβ : IsLoopParam β RB := hγ₀.map hj'
  have hne : ∀ y ∈ RB, ν y ≠ 0 := fun y hy h ↦
    hcR (hinj (hD.subset hy) hc (h.trans hν0.symm) ▸ hy)
  have hone : logChange (fun s : unitInterval ↦ ν (β s)) ≠ 0 :=
    logChange_ne_zero_of_injOn (f := ν ∘ j) (hν.comp hj.isPiecewiseAffineOn.1 hj.bijOn.mapsTo)
      (hinj.comp hj.bijOn.injOn hj.bijOn.mapsTo) (by rw [comp_apply, hj0, hν0]) hγ₀ hodd
  -- a logarithm on the line
  have hcont : Continuous fun x ↦ ν (loopCover β x) :=
    hν.comp_continuous hβ.continuous_loopCover fun x ↦ hD.subset (hβ.loopCover_mem x)
  have h00 : ν (loopCover β 0) ≠ 0 := hne _ (hβ.loopCover_mem 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x ↦ (⟨ν (loopCover β x), hne _ (hβ.loopCover_mem x)⟩ : {z : ℂ // z ≠ 0}),
      hcont.subtype_mk _⟩ 0 (Complex.log (ν (loopCover β 0)))
    (Subtype.ext (Complex.exp_log h00))
  have hLexp : ∀ x, Complex.exp (L x) = ν (loopCover β x) := fun x ↦
    congrArg Subtype.val (congrFun hL x)
  have hlog : logChange (fun s : unitInterval ↦ ν (β s)) = L 1 - L 0 := by
    rw [logChange_eq (ℓ := fun s : unitInterval ↦ L s) (L.continuous.comp continuous_subtype_val)
      fun s ↦ by rw [hLexp, hβ.loopCover_eq s.2]]
    simp
  set d := L 1 - L 0
  have hper : Function.Periodic (fun x : ℝ ↦ L x - x * d) 1 := fun x ↦ by
    have hint : ∀ y : ℝ, ∃ n : ℤ, L (y + 1) - L y = n * (2 * π * I) := fun y ↦ by
      rw [← exp_eq_one_iff, exp_sub, hLexp, hLexp]
      have : loopCover β (y + 1) = loopCover β y := by simpa using IsLoopParam.loopCover_add_int β y 1
      rw [this, div_self (hne _ (hβ.loopCover_mem y))]
    have := eq_of_continuous_of_forall_exists_int_mul
      ((L.continuous.comp (continuous_add_const (1 : ℝ))).sub L.continuous) hint x 0
    simp only [Pi.sub_apply, comp_apply, zero_add] at this
    show L (x + 1) - ((x + 1 : ℝ) : ℂ) * d = L x - x * d
    push_cast
    linear_combination this
  -- the lift
  obtain ⟨s₀, hs₀, hs₀'⟩ := hβ.image.ge (hqR 0)
  obtain ⟨F₀, hF₀, -, hF₀l⟩ := hβ.exists_lift
    (v := fun t ↦ q (projIcc 0 1 zero_le_one t)) (hq.comp continuous_projIcc) (fun t ↦ hqR _)
    (z₀ := (0 : ℝ)) (s₀ := s₀) (by rw [hβ.loopCover_eq hs₀, hs₀', projIcc_left]; rfl)
  have hF : ∀ s : unitInterval, loopCover β (F₀ s) = q s := fun s ↦ by
    rw [hF₀l, projIcc_of_mem _ s.2]
  refine ⟨β, fun s ↦ F₀ s, hβ, hF₀.comp continuous_subtype_val, hF, ?_⟩
  obtain ⟨k, hk⟩ := hβ.loopCover_eq_iff.1 ((hF 1).trans (hloop.symm.trans (hF 0).symm))
  have hturn' : L (F₀ 1) - L (F₀ 0) = 0 := by
    rw [← hturn, logChange_eq (ℓ := fun s : unitInterval ↦ L (F₀ s))
      (L.continuous.comp (hF₀.comp continuous_subtype_val)) fun s ↦ by rw [hLexp, hF]]
    simp
  have hp : L (F₀ 0 + k) - ((F₀ 0 + k : ℝ) : ℂ) * d = L (F₀ 0) - F₀ 0 * d := by
    simpa using hper.int_mul k (F₀ 0)
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hk
  rw [hk] at hturn'
  have : (k : ℂ) * d = 0 := by
    push_cast at hp
    linear_combination hturn' - hp
  rcases mul_eq_zero.1 this with h | h
  · rw [Int.cast_eq_zero] at h
    simp [hk, h]
  · exact absurd (hlog.trans h) hone

omit [FiniteDimensional ℝ F] in
/-- A closed function of the parameter is a function on the circle. -/
theorem IsLoopParam.exists_continuousOn {γ : ℝ → E} {S : Set E} (hγ : IsLoopParam γ S) {X : Type*}
    [TopologicalSpace X] {f : ℝ → X} (hf : ContinuousOn f (Icc 0 1)) (h01 : f 0 = f 1) :
    ∃ g : E → X, ContinuousOn g S ∧ ∀ t ∈ Icc (0 : ℝ) 1, g (γ t) = f t := by
  classical
  obtain ⟨e, he⟩ := hγ.exists_homeomorph
  let w : AddCircle (1 : ℝ) → X := AddCircle.liftIco (1 : ℝ) 0 f
  have hw : Continuous w :=
    AddCircle.liftIco_continuous (by rw [zero_add]; exact h01) (by rwa [zero_add])
  refine ⟨fun y ↦ if h : y ∈ S then w (e.symm ⟨y, h⟩) else f 0, ?_, fun t ht ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hw.comp e.symm.continuous).congr fun y ↦ by simp [y.2]
  · have hmem : γ t ∈ S := hγ.image ▸ mem_image_of_mem γ ht
    have hsymm : e.symm ⟨γ t, hmem⟩ = (t : AddCircle (1 : ℝ)) :=
      e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext ((he t).trans (hγ.loopCover_eq ht)).symm)
    simp only [dif_pos hmem, hsymm]
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h1⟩
    · rw [show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by
        rw [AddCircle.coe_period]; rfl]
      exact (AddCircle.liftIco_zero_coe_apply (f := f) ⟨le_rfl, one_pos⟩).trans h01

end Canon.MarkedSphere
