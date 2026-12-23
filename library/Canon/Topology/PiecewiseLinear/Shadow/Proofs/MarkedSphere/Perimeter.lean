/-
The boundary of the square as a circle of length eight.
-/
import Canon.Lemmas.Topology.LogChange
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Moves

/-!
# The boundary of the square as a circle of length eight

Measured by arc length from the middle of the right side, the boundary of the square is a
piecewise-affine circle of length eight.  Pushing it along by eight times the time is a
piecewise-affine bijection of the boundary times the interval, the identity at both ends, along
which every point makes one turn round the origin.

## Main results

* `Canon.MarkedSphere.exists_rim_turn`: the turn of the boundary of the square.
-/

noncomputable section

open Set Topology Metric
open scoped Real

namespace Canon.MarkedSphere

/-- The triangle wave of period eight and height two, with a peak at zero, for arguments between
`-8` and `24`. -/
def wave (u : ℝ) : ℝ :=
  |(|(|u - 8| - 8)| - 4)| - 2

/-- The point of the boundary of the square at the given arc length. -/
def perimeter (u : ℝ) : Fin 2 → ℝ :=
  clamp 1 ![wave u, wave (u - 2)]

/-- The arc length at a point of the boundary of the square, between `-1` and `7`. -/
def arcLength (y : Fin 2 → ℝ) : ℝ :=
  if y 0 = 1 then y 1 else if y 1 = 1 then 2 - y 0 else if y 0 = -1 then 4 - y 1 else 6 + y 0

/-- Half a period changes the sign of the wave. -/
theorem wave_add_four {v : ℝ} (h₁ : -8 ≤ v) (h₂ : v ≤ 20) : wave (v + 4) = -wave v := by
  unfold wave
  grind

/-- A quarter of the length is a quarter turn. -/
theorem perimeter_add_two {u : ℝ} (h₁ : -6 ≤ u) (h₂ : u ≤ 20) :
    perimeter (u + 2) = ![-(perimeter u 1), perimeter u 0] := by
  have h : wave (u + 2) = -wave (u - 2) := by
    rw [show u + 2 = u - 2 + 4 by ring, wave_add_four (by linarith) (by linarith)]
  funext i
  fin_cases i <;> simp [perimeter, clamp, h]
  grind

/-- The right side. -/
theorem perimeter_eq {v : ℝ} (h : |v| ≤ 1) : perimeter v = ![1, v] := by
  have hv := abs_le.1 h
  funext i
  fin_cases i <;> simp [perimeter, clamp, wave] <;> grind

/-- The four sides, and the first again. -/
theorem perimeter_sides {v : ℝ} (h : |v| ≤ 1) :
    perimeter (v + 2) = ![-v, 1] ∧ perimeter (v + 4) = ![-1, -v] ∧
      perimeter (v + 6) = ![v, -1] := by
  have hv := abs_le.1 h
  have h2 : perimeter (v + 2) = ![-v, 1] := by
    rw [perimeter_add_two (by linarith) (by linarith), perimeter_eq h]
    simp
  have h4 : perimeter (v + 4) = ![-1, -v] := by
    rw [show v + 4 = v + 2 + 2 by ring, perimeter_add_two (by linarith) (by linarith), h2]
    simp
  refine ⟨h2, h4, ?_⟩
  rw [show v + 6 = v + 4 + 2 by ring, perimeter_add_two (by linarith) (by linarith), h4]
  simp

/-- The period. -/
theorem perimeter_add_eight {u : ℝ} (h₁ : -6 ≤ u) (h₂ : u ≤ 14) :
    perimeter (u + 8) = perimeter u := by
  rw [show u + 8 = u + 2 + 2 + 2 + 2 by ring, perimeter_add_two (by linarith) (by linarith),
    perimeter_add_two (by linarith) (by linarith), perimeter_add_two (by linarith) (by linarith),
    perimeter_add_two h₁ (by linarith)]
  funext i
  fin_cases i <;> simp

/-- Induction along the sides. -/
theorem induction_sides {p : ℝ → Prop} (h0 : ∀ u ∈ Icc (-1 : ℝ) 1, p u)
    (h2 : ∀ u ∈ Icc (-1 : ℝ) 13, p u → p (u + 2)) : ∀ u ∈ Icc (-1 : ℝ) 15, p u := by
  have : ∀ n : ℕ, ∀ u ∈ Icc (-1 : ℝ) 15, u ≤ 1 + 2 * n → p u := fun n ↦ by
    induction n with
    | zero => exact fun u hu hn ↦ h0 u ⟨hu.1, by simpa using hn⟩
    | succ n ih =>
      intro u hu hn
      by_cases hu1 : u ≤ 1
      · exact h0 u ⟨hu.1, hu1⟩
      · rw [show u = u - 2 + 2 by ring]
        push_cast at hn
        exact h2 _ ⟨by linarith, by linarith [hu.2]⟩
          (ih _ ⟨by linarith, by linarith [hu.2]⟩ (by linarith))
  exact fun u hu ↦ this 7 u hu (by norm_num; exact hu.2)

/-- The curve stays on the boundary of the square. -/
theorem norm_perimeter {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 15) : ‖perimeter u‖ = 1 := by
  refine induction_sides (p := fun u ↦ ‖perimeter u‖ = 1) (fun v hv ↦ ?_) (fun v hv h ↦ ?_) u hu
  · rw [perimeter_eq (abs_le.2 hv)]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
      (le_trans (by simp) (norm_le_pi_norm _ 0))
    fin_cases i <;> simp [abs_le.2 hv]
  · have hswap : ∀ y : Fin 2 → ℝ, ‖(![-(y 1), y 0] : Fin 2 → ℝ)‖ ≤ ‖y‖ := fun y ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        fin_cases i
        · simpa using norm_le_pi_norm y 1
        · simpa using norm_le_pi_norm y 0
    rw [perimeter_add_two (by linarith [hv.1]) (by linarith [hv.2])]
    refine le_antisymm ((hswap _).trans h.le) (h.ge.trans ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i ↦ ?_))
    fin_cases i
    · simpa using norm_le_pi_norm (![-(perimeter v 1), perimeter v 0] : Fin 2 → ℝ) 1
    · simpa using norm_le_pi_norm (![-(perimeter v 1), perimeter v 0] : Fin 2 → ℝ) 0

/-- The arc length inverts the curve. -/
theorem arcLength_perimeter {u : ℝ} (hu : u ∈ Ico (-1 : ℝ) 7) : arcLength (perimeter u) = u := by
  obtain ⟨h₁, h₂⟩ := hu
  by_cases u1 : u ≤ 1
  · rw [perimeter_eq (abs_le.2 ⟨h₁, u1⟩)]
    simp [arcLength]
  by_cases u3 : u ≤ 3
  · have h := (perimeter_sides (v := u - 2) (abs_le.2 ⟨by linarith, by linarith⟩)).1
    rw [sub_add_cancel] at h
    simp only [h, arcLength, Matrix.cons_val_zero, Matrix.cons_val_one]
    grind
  by_cases u5 : u ≤ 5
  · have h := (perimeter_sides (v := u - 4) (abs_le.2 ⟨by linarith, by linarith⟩)).2.1
    rw [sub_add_cancel] at h
    simp only [h, arcLength, Matrix.cons_val_zero, Matrix.cons_val_one]
    grind
  · have h := (perimeter_sides (v := u - 6) (abs_le.2 ⟨by linarith, by linarith⟩)).2.2
    rw [sub_add_cancel] at h
    simp only [h, arcLength, Matrix.cons_val_zero, Matrix.cons_val_one]
    grind

/-- The curve inverts the arc length. -/
theorem perimeter_arcLength {y : Fin 2 → ℝ} (hy : ‖y‖ = 1) :
    arcLength y ∈ Ico (-1 : ℝ) 7 ∧ perimeter (arcLength y) = y := by
  have ha : ∀ i, |y i| ≤ 1 := fun i ↦ (norm_le_pi_norm y i).trans hy.le
  have h0 := abs_le.1 (ha 0)
  have h1 := abs_le.1 (ha 1)
  have hext : ∀ a b : ℝ, y 0 = a → y 1 = b → ![a, b] = y := fun a b ha hb ↦ by
    funext i
    fin_cases i <;> simp [ha, hb]
  unfold arcLength
  split_ifs with e1 e2 e3
  · exact ⟨⟨h1.1, by linarith⟩, (perimeter_eq (ha 1)).trans (hext _ _ e1 rfl)⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_eq_neg_add, (perimeter_sides (abs_neg (y 0) ▸ ha 0)).1, neg_neg]
    exact hext _ _ rfl e2
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_eq_neg_add, (perimeter_sides (abs_neg (y 1) ▸ ha 1)).2.1, neg_neg]
    exact hext _ _ e3 rfl
  · have hlt : y 0 < 1 := h0.2.lt_of_ne e1
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have he : y 1 = -1 := by
      by_contra he
      have hlt' : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i ↦ by
        fin_cases i
        · exact abs_lt.2 ⟨h0.1.lt_of_ne' e3, hlt⟩
        · exact abs_lt.2 ⟨h1.1.lt_of_ne' he, h1.2.lt_of_ne e2⟩
      exact hlt'.ne hy
    rw [add_comm, (perimeter_sides (ha 0)).2.2]
    exact hext _ _ rfl he

/-- The curve is piecewise affine. -/
theorem affineOn_perimeter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f : E → ℝ} (hf : IsPiecewiseAffineOn f s) :
    IsPiecewiseAffineOn (fun x ↦ perimeter (f x)) s := by
  have habs : ∀ {g : E → ℝ}, IsPiecewiseAffineOn g s → IsPiecewiseAffineOn (fun x ↦ |g x|) s :=
    fun {g} hg ↦ (hg.max ((affineOn_smul (-1) hg).congr fun x _ ↦ by simp)).congr fun x _ ↦ rfl
  have hsub : ∀ (c : ℝ) {g : E → ℝ}, IsPiecewiseAffineOn g s →
      IsPiecewiseAffineOn (fun x ↦ g x - c) s := fun c g hg ↦
    affineOn_sub hg (Ends.isPiecewiseAffineOn_const c _)
  have hwave : ∀ {g : E → ℝ}, IsPiecewiseAffineOn g s →
      IsPiecewiseAffineOn (fun x ↦ wave (g x)) s := fun hg ↦
    hsub 2 (habs (hsub 4 (habs (hsub 8 (habs (hsub 8 hg))))))
  refine affineOn_clamp (Ends.isPiecewiseAffineOn_const 1 _) (isPiecewiseAffineOn_pi fun i ↦ ?_)
  fin_cases i
  · exact hwave hf
  · exact hwave (hsub 2 hf)

/-- Pushing along the boundary of the square by eight times the time. -/
theorem exists_rim_turn : ∃ ρ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ,
    IsFamily (plSphere 1) ρ ∧ (∀ y ∈ plSphere 1, ρ (y, 0) = y ∧ ρ (y, 1) = y) ∧
      ∀ y ∈ plSphere 1, Complex.logChange (fun t : unitInterval ↦ toComplex (ρ (y, (t : ℝ)))) =
        2 * π * Complex.I := by
  have hmem : ∀ {y : Fin 2 → ℝ}, y ∈ plSphere 1 ↔ ‖y‖ = 1 := fun {y} ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
  set ρ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ perimeter (arcLength z.1 + 8 * z.2)
  have hrange : ∀ {y : Fin 2 → ℝ}, y ∈ plSphere 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      arcLength y + 8 * t ∈ Ico (-1 : ℝ) 15 := fun hy t ht ↦ by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := perimeter_arcLength (hmem.1 hy)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- piecewise affine, side by side
  have hfst : ∀ (i : Fin 2) (s : Set ((Fin 2 → ℝ) × ℝ)),
      IsPiecewiseAffineOn (fun z ↦ z.1 i) s := fun i s ↦ affineOn_apply
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap s) i
  have hside : ∀ (c : ℝ) (σ : ℝ) (i : Fin 2) (s : Set ((Fin 2 → ℝ) × ℝ)),
      IsPiecewiseAffineOn (fun z ↦ perimeter (c + σ * z.1 i + 8 * z.2)) s := fun c σ i s ↦
    affineOn_perimeter (affineOn_add (affineOn_add (Ends.isPiecewiseAffineOn_const c _)
      ((affineOn_smul σ (hfst i s)).congr fun z _ ↦ by simp))
      ((affineOn_smul 8 (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap s)).congr
          fun z _ ↦ by simp))
  set A : Fin 2 → ℝ → Set ((Fin 2 → ℝ) × ℝ) := fun i a ↦
    (plSphere 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z | z.1 i = a}
  have hA : ∀ i a, IsClosed (A i a) := fun i a ↦
    (((isCompact_plSphere 1).prod isCompact_Icc).isClosed).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hR : IsPiecewiseAffineOn ρ (A 0 1) := (hside 0 1 1 _).congr fun z hz ↦ by
    have e : z.1 0 = 1 := hz.2
    simp [ρ, arcLength, e]
  have hT : IsPiecewiseAffineOn ρ (A 1 1) := (hside 2 (-1) 0 _).congr fun z hz ↦ by
    have e : z.1 1 = 1 := hz.2
    by_cases e' : z.1 0 = 1 <;> simp [ρ, arcLength, e, e'] <;> ring_nf
  have hL : IsPiecewiseAffineOn ρ (A 0 (-1)) := (hside 4 (-1) 1 _).congr fun z hz ↦ by
    have e : z.1 0 = -1 := hz.2
    by_cases e' : z.1 1 = 1 <;>
      simp [ρ, arcLength, e, e', (by norm_num : (-1 : ℝ) ≠ 1)] <;> ring_nf
  have hB : IsPiecewiseAffineOn ρ (A 1 (-1)) := (hside 6 1 0 _).congr fun z hz ↦ by
    have e : z.1 1 = -1 := hz.2
    by_cases e' : z.1 0 = 1
    · have ht := hz.1.2
      simp only [ρ, arcLength, e', e, if_true, one_mul]
      rw [← perimeter_add_eight (by linarith [ht.1]) (by linarith [ht.2])]
      ring_nf
    · by_cases e'' : z.1 0 = -1 <;> simp [ρ, arcLength, e, e', e''] <;> norm_num
  have hpl : IsPiecewiseAffineOn ρ (plSphere 1 ×ˢ Icc 0 1) := by
    refine ((((hR.union (hA _ _) (hA _ _) hT).union ((hA _ _).union (hA _ _)) (hA _ _) hL)).union
      (((hA _ _).union (hA _ _)).union (hA _ _)) (hA _ _) hB).mono fun z hz ↦ ?_
    obtain ⟨i, hi⟩ := hz.1.2
    rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> fin_cases i
    · exact .inl (.inl (.inl ⟨hz, h⟩))
    · exact .inl (.inl (.inr ⟨hz, h⟩))
    · exact .inl (.inr ⟨hz, h⟩)
    · exact .inr ⟨hz, h⟩
  -- bijective at every time
  have hnorm : ∀ u ∈ Ico (-1 : ℝ) 15, ∃ u' ∈ Ico (-1 : ℝ) 7,
      (u = u' ∨ u = u' + 8) ∧ perimeter u = perimeter u' := fun u hu ↦ by
    by_cases h : u < 7
    · exact ⟨u, ⟨hu.1, h⟩, .inl rfl, rfl⟩
    · exact ⟨u - 8, ⟨by linarith, by linarith [hu.2]⟩, .inr (by ring), by
        rw [← perimeter_add_eight (u := u - 8) (by linarith) (by linarith [hu.2]), sub_add_cancel]⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (fun y ↦ ρ (y, t)) (plSphere 1) (plSphere 1) := by
    refine fun t ht ↦ ⟨fun y hy ↦ hmem.2 (norm_perimeter (Ico_subset_Icc_self (hrange hy t ht))),
      fun y hy z hz h ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := perimeter_arcLength (hmem.1 hy)
      obtain ⟨hz1, hz2⟩ := perimeter_arcLength (hmem.1 hz)
      obtain ⟨a, ha, ha', ha''⟩ := hnorm _ (hrange hy t ht)
      obtain ⟨b, hb, hb', hb''⟩ := hnorm _ (hrange hz t ht)
      have hab : a = b := by
        rw [← arcLength_perimeter ha, ← arcLength_perimeter hb, ← ha'', ← hb'']
        exact congrArg arcLength h
      rw [← hy2, ← hz2]
      congr 1
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
        linarith [hy1.1, hy1.2, hz1.1, hz1.2]
    · obtain ⟨hy1, hy2⟩ := perimeter_arcLength (hmem.1 hy)
      obtain ⟨u, hu, hk⟩ : ∃ u ∈ Ico (-1 : ℝ) 7,
          u = arcLength y - 8 * t ∨ u = arcLength y - 8 * t + 8 := by
        by_cases h : -1 ≤ arcLength y - 8 * t
        · exact ⟨_, ⟨h, by linarith [ht.1, hy1.2]⟩, .inl rfl⟩
        · exact ⟨arcLength y - 8 * t + 8, ⟨by linarith [ht.2, hy1.1], by linarith⟩, .inr rfl⟩
      have hper : perimeter u ∈ plSphere 1 :=
        hmem.2 (norm_perimeter ⟨hu.1, by linarith [hu.2]⟩)
      refine ⟨perimeter u, hper, ?_⟩
      obtain ⟨a, ha, ha', ha''⟩ := hnorm _ (hrange hper t ht)
      simp only [ρ] at ha' ha'' ⊢
      rw [arcLength_perimeter hu] at ha' ha'' ⊢
      rw [ha'', show a = arcLength y from ?_, hy2]
      rcases ha' with ha' | ha' <;> rcases hk with hk | hk <;>
        linarith [hy1.1, hy1.2, ha.1, ha.2]
  refine ⟨ρ, .of_levels hpl hb, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hy1, hy2⟩ := perimeter_arcLength (hmem.1 hy)
    constructor
    · simp [ρ, hy2]
    · simp only [ρ, mul_one]
      rw [perimeter_add_eight (by linarith [hy1.1]) (by linarith [hy1.2]), hy2]
  -- the turn
  set F : ℝ → ℂ := fun u ↦ toComplex (perimeter u) * Complex.exp (-((π / 4 * u : ℝ) * Complex.I))
  have hval : ∀ v : Fin 2 → ℝ, toComplex v = v 0 + v 1 * Complex.I := fun v ↦ by
    apply Complex.ext <;> simp [toComplex]
  have hF : ∀ u ∈ Icc (-1 : ℝ) 15, 0 < (F u).re := by
    refine induction_sides (fun v hv ↦ ?_) fun v hv h ↦ ?_
    · have hθ : (F v).re = Real.cos (π / 4 * v) + v * Real.sin (π / 4 * v) := by
        simp [F, hval, perimeter_eq (abs_le.2 hv), Complex.mul_re, Complex.exp_re, Complex.exp_im]
      rw [hθ]
      have hπ := Real.pi_pos
      have hc : 0 < Real.cos (π / 4 * v) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
      have hs : 0 ≤ v * Real.sin (π / 4 * v) := by
        rcases le_total 0 v with h | h
        · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [hv.2]))
        · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (by nlinarith) (by nlinarith [hv.1]))
      linarith
    · convert h using 2
      simp only [F, hval, perimeter_add_two (show -6 ≤ v by linarith [hv.1]) (by linarith [hv.2]),
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -((π / 4 * (v + 2) : ℝ) * Complex.I) =
          -((π / 4 * v : ℝ) * Complex.I) + -((π / 2 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, show -((π / 2 : ℂ) * Complex.I) = -((π : ℂ) / 2 * Complex.I) from rfl,
        Complex.exp_neg ((π : ℂ) / 2 * Complex.I), Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      push_cast
      linear_combination (-(perimeter v 0 : ℂ) * Complex.exp (-((π / 4 * v : ℂ) * Complex.I))) *
        Complex.I_sq
  obtain ⟨hy1, hy2⟩ := perimeter_arcLength (hmem.1 hy)
  have hr : ∀ t : unitInterval, arcLength y + 8 * (t : ℝ) ∈ Icc (-1 : ℝ) 15 := fun t ↦
    Ico_subset_Icc_self (hrange hy t t.2)
  set g : unitInterval → ℂ := fun t ↦ F (arcLength y + 8 * t)
  set e : unitInterval → ℂ := fun t ↦
    Complex.exp ((π / 4 * arcLength y : ℝ) * Complex.I) * Complex.exp (2 * π * Complex.I * t)
  have hper : Continuous perimeter := by unfold perimeter clamp wave; fun_prop
  have hgc : Continuous g := by
    simp only [g, F]
    fun_prop
  have hg : ∀ t, g t ∈ Complex.slitPlane := fun t ↦ .inl (hF _ (hr t))
  have hge : (fun t : unitInterval ↦ toComplex (ρ (y, (t : ℝ)))) = fun t ↦ g t * e t := by
    funext t
    simp only [g, e, F, ρ, ← Complex.exp_add, mul_assoc]
    rw [show -((π / 4 * (arcLength y + 8 * (t : ℝ)) : ℝ) * Complex.I) +
      ((π / 4 * arcLength y : ℝ) * Complex.I + 2 * (π * (Complex.I * (t : ℝ)))) = 0 by
        push_cast; ring, Complex.exp_zero, mul_one]
  rw [hge, Complex.logChange_mul hgc (fun t ↦ Complex.slitPlane_ne_zero (hg t)) (by fun_prop)
      (fun t ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),
    Complex.logChange_of_mem_slitPlane hgc hg,
    Complex.logChange_const_mul (Complex.exp_ne_zero _) (by fun_prop)
      fun _ ↦ Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  have hend : g 1 = g 0 := by
    simp only [g, F, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, add_zero,
      perimeter_add_eight (show -6 ≤ arcLength y by linarith [hy1.1]) (by linarith [hy1.2])]
    rw [show -((π / 4 * (arcLength y + 8) : ℝ) * Complex.I) =
      -((π / 4 * arcLength y : ℝ) * Complex.I) + -(2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (2 * π * Complex.I), Complex.exp_two_pi_mul_I, inv_one,
      mul_one]
  rw [hend, sub_self, zero_add]

end Canon.MarkedSphere
