import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMark

/-!
# Paths of marks matched in a meet

For a fixed form the rows with which a mark is matched and the slopes of the coordinates each form
a convex set, and these slopes are linear in the exponentials of half the weights.  So a matched
mark moves, matched, first to weights with given exponentials, then straight to the mark built
from its rows, which follow to given rows.  A change of scales of the times and of coordinates of
the plane carries matched marks to matched ones, also after a positive factor of the form.

## Main definitions

* `TangleGeneral.Higher.expLine t e`: weights whose exponentials of halves run straight.
* `TangleGeneral.Higher.meetStep`: the moving marks.

## Main results

* `TangleGeneral.Higher.IsMeetMark.meetStep`: they stay matched.
* `TangleGeneral.Higher.IsMeetMark.scale`: changes of scales and coordinates.
* `TangleGeneral.Higher.continuous_meetStep`: continuity.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

section Forms

variable {d j : ℕ} {R R' β β' : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

/-- For fixed form and slopes the rows are convex. -/
theorem IsMatchedForm.lineTo (h : IsMatchedForm R β H) (h' : IsMatchedForm R β' H)
    (ht : t ∈ Icc (0 : ℝ) 1) : IsMatchedForm R ((1 - t) • β + t • β') H := by
  refine ⟨h.symm, fun u hu hle ↦ ?_, h.exists_neg⟩
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact (convex_Ioi (0 : ℝ)) (h.slope u hu hle) (h'.slope u hu hle) (sub_nonneg.2 ht.2) ht.1
    (by ring)

/-- For fixed form and rows the slopes are convex. -/
theorem IsMatchedForm.lineSlope (h : IsMatchedForm R β H) (h' : IsMatchedForm R' β H)
    (ht : t ∈ Icc (0 : ℝ) 1) : IsMatchedForm ((1 - t) • R + t • R') β H := by
  refine ⟨h.symm, fun u hu hle ↦ ?_, h.exists_neg⟩
  simp only [add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact (convex_Ioi (0 : ℝ)) (h.slope u hu hle) (h'.slope u hu hle) (sub_nonneg.2 ht.2) ht.1
    (by ring)

/-- Other coordinates and a positive factor of the form keep matched forms. -/
theorem IsMatchedForm.smul_congr (h : IsMatchedForm R β H) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) {c : ℝ} (hc : 0 < c) :
    IsMatchedForm (R * B) (β * B) (c • (Bᵀ * H * B)) := by
  have hv : ∀ u v, u ⬝ᵥ (c • (Bᵀ * H * B)) *ᵥ v = c * ((B *ᵥ u) ⬝ᵥ H *ᵥ (B *ᵥ v)) := fun u v ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u Bᵀ, vecMul_transpose]
  refine ⟨by simp [transpose_mul, h.symm, Matrix.mul_assoc], fun u hu hle ↦ ?_, ?_⟩
  · rw [hv] at hle
    simpa only [mulVec_mulVec] using h.slope (B *ᵥ u)
      (fun e ↦ hu ((mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB))
        (e.trans (mulVec_zero _).symm))) (nonpos_of_mul_nonpos_right hle hc)
  · obtain ⟨V, hV⟩ := h.exists_neg
    refine ⟨B⁻¹ * V, fun a ha ↦ ?_⟩
    rw [hv, mulVec_mulVec a B, ← Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.one_mul]
    exact mul_neg_of_pos_of_neg hc (hV a ha)

end Forms

variable {k n j : ℕ} {ι : Type*} {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {L L' : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {β β' R : Matrix (Fin j) (Fin (n + 1)) ℝ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {w : Mark k n}

/-- **Weights whose exponentials of halves run straight**, standing outside the unit interval. -/
def expLine {m : ℕ} (t e : Fin m → ℝ) (u : ℝ) (a : Fin m) : ℝ :=
  2 * Real.log ((1 - clampUnit u) * Real.exp (t a / 2) + clampUnit u * e a)

/-- The straight line of positive numbers is positive. -/
theorem expLine_arg_pos {m : ℕ} (t : Fin m → ℝ) {e : Fin m → ℝ} (he : ∀ a, 0 < e a) (u : ℝ)
    (a : Fin m) : 0 < (1 - clampUnit u) * Real.exp (t a / 2) + clampUnit u * e a :=
  (convex_Ioi (0 : ℝ)) (Real.exp_pos (t a / 2)) (he a) (sub_nonneg.2 (clampUnit_mem u).2)
    (clampUnit_mem u).1 (sub_add_cancel 1 _)

/-- Their exponentials of halves. -/
theorem exp_expLine {m : ℕ} (t : Fin m → ℝ) {e : Fin m → ℝ} (he : ∀ a, 0 < e a) (u : ℝ)
    (a : Fin m) : Real.exp (expLine t e u a / 2) =
      (1 - clampUnit u) * Real.exp (t a / 2) + clampUnit u * e a := by
  rw [expLine, mul_div_assoc, mul_div_left_comm, div_self two_ne_zero, mul_one,
    Real.exp_log (expLine_arg_pos t he u a)]

/-- They start at the weights. -/
theorem expLine_of_nonpos {m : ℕ} (t e : Fin m → ℝ) {u : ℝ} (hu : u ≤ 0) :
    expLine t e u = t :=
  funext fun a ↦ by
    simp [expLine, clampUnit_of_nonpos hu, mul_div_cancel₀]

/-- They end at given ones. -/
theorem expLine_of_one_le {m : ℕ} (t e : Fin m → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    expLine t e u = fun a ↦ 2 * Real.log (e a) :=
  funext fun a ↦ by simp [expLine, clampUnit_of_one_le hu]

/-- Along them the rows of a matrix run straight. -/
theorem scaledMeetRows_expLine (hj : j ≤ n) (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (t : Fin (k + (n + 1)) → ℝ) {e : Fin (k + (n + 1)) → ℝ} (he : ∀ a, 0 < e a) (u : ℝ)
    (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) :
    scaledMeetRows hj G (expLine t e u) L = (1 - clampUnit u) • scaledMeetRows hj G t L +
      clampUnit u • scaledMeetRows hj G (fun a ↦ 2 * Real.log (e a)) L := by
  have hd : diagonal (fun r : Fin (k + n) ↦ Real.exp (expLine t e u r.castSucc / 2)) =
      (1 - clampUnit u) • diagonal (fun r : Fin (k + n) ↦ Real.exp (t r.castSucc / 2)) +
        clampUnit u • diagonal (fun r : Fin (k + n) ↦
          Real.exp (2 * Real.log (e r.castSucc) / 2)) := by
    rw [← diagonal_smul, ← diagonal_smul, diagonal_add]
    refine congrArg diagonal (funext fun r ↦ ?_)
    simp [exp_expLine t he, Real.exp_log (he _)]
  rw [scaledMeetRows, hd]
  simp only [scaledMeetRows, lastRows, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply]

/-- **The moving marks**: to weights with given exponentials, straight to the mark built from the
rows, then with these rows to given ones. -/
def meetStep (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ)
    (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) (hβ : IsMatchedForm R β H)
    (hβ' : IsMatchedForm R β' H) (e : Fin (k + (n + 1)) → ℝ) (u : ℝ) (w : Mark k n) : Mark k n :=
  lineMark (w.1, w.2.1, expLine w.2.2 e (3 * u))
    (targetMark L P (hβ.lineTo hβ' (clampUnit_mem (3 * u - 2))) fun a ↦ 2 * Real.log (e a))
    (3 * u - 1)

/-- They start at every mark. -/
theorem meetStep_zero (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) (hβ : IsMatchedForm R β H)
    (hβ' : IsMatchedForm R β' H) (e : Fin (k + (n + 1)) → ℝ) (w : Mark k n) :
    meetStep L P hβ hβ' e 0 w = w := by
  rw [meetStep, lineMark_of_nonpos _ _ (by norm_num), expLine_of_nonpos _ _ (by norm_num)]

/-- They end at the mark built from the given rows and weights. -/
theorem meetStep_one (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) (hβ : IsMatchedForm R β H)
    (hβ' : IsMatchedForm R β' H) (e : Fin (k + (n + 1)) → ℝ) (w : Mark k n) :
    meetStep L P hβ hβ' e 1 w = targetMark L P hβ' fun a ↦ 2 * Real.log (e a) := by
  rw [meetStep, lineMark_of_one_le _ _ (by norm_num)]
  exact targetMark_congr (by rw [clampUnit_of_one_le (by norm_num)]; simp) rfl rfl _ _ rfl

/-- **The moving marks stay matched.** -/
theorem IsMeetMark.meetStep (h : IsMeetMark hj g β H L w) (hβ : IsMatchedForm R β H)
    (hβ' : IsMatchedForm R β' H) {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ}
    (hPL : P * L = 1) {e : Fin (k + (n + 1)) → ℝ} (he : ∀ a, 0 < e a)
    (hrows : ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun a ↦ 2 * Real.log (e a)) L) β H)
    (hrows' : ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun a ↦ 2 * Real.log (e a)) L) β' H)
    (u : ℝ) :
    ∃ γ, IsMeetMark hj g γ H L (TangleGeneral.Higher.meetStep L P hβ hβ' e u w) := by
  rcases le_total (3 * u) 1 with hu | hu
  · refine ⟨β, fun i ↦ ?_⟩
    rw [TangleGeneral.Higher.meetStep, lineMark_of_nonpos _ _ (sub_nonpos.2 hu)]
    refine ⟨?_, (h i).isCompatible, (h i).agree⟩
    rw [scaledMeetRows_expLine hj (g i) w.2.2 he (3 * u) L]
    exact (h i).isMatchedForm.lineSlope (hrows i) (clampUnit_mem _)
  refine ⟨(1 - clampUnit (3 * u - 2)) • β + clampUnit (3 * u - 2) • β', fun i ↦ ?_⟩
  have hT := isMatchedMark_targetMark (L := L) hj hPL
    ((hrows i).lineTo (hrows' i) (clampUnit_mem (3 * u - 2))) fun a ↦ 2 * Real.log (e a)
  rw [TangleGeneral.Higher.meetStep, expLine_of_one_le _ _ hu]
  rw [show targetMark L P (hβ.lineTo hβ' (clampUnit_mem (3 * u - 2)))
      (fun a ↦ 2 * Real.log (e a)) = targetMark L P ((hrows i).lineTo (hrows' i)
        (clampUnit_mem (3 * u - 2))) (fun a ↦ 2 * Real.log (e a)) from
    targetMark_congr rfl rfl rfl _ _ rfl]
  have e2 : ∀ (v : Mark k n) (s : ℝ), v.2.2 = (fun a ↦ 2 * Real.log (e a)) →
      (lineMark (w.1, w.2.1, fun a ↦ 2 * Real.log (e a)) v s).2.2 =
        fun a ↦ 2 * Real.log (e a) := fun v s hv ↦ by
    simp [lineMark, hv, ← add_smul]
  rw [e2 _ _ rfl]
  rcases le_total (3 * u) 2 with hu' | hu'
  · have hb : (1 - clampUnit (3 * u - 2)) • β + clampUnit (3 * u - 2) • β' = β := by
      simp [clampUnit_of_nonpos (sub_nonpos.2 hu')]
    generalize targetMark L P _ _ = T at hT ⊢
    rw [hb] at hT ⊢
    exact IsMatchedMark.lineMark
      (w := ((w.1, w.2.1, fun a ↦ 2 * Real.log (e a)) : Mark k n))
      ⟨hrows i, (h i).isCompatible, (h i).agree⟩ hT _
  · rwa [lineMark_of_one_le _ _ (by linarith)]

/-- The inner product of a change of scales on vectors of the new plane. -/
theorem transpose_mul_scale_mul {m d : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (G : InnerProduct m)
    {L L' : Matrix (Fin m) (Fin d) ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hL : diagonal (fun i ↦ (a i)⁻¹) * L' = L * B) :
    L'ᵀ * (G.scale a).1 * L' = Bᵀ * (Lᵀ * G.1 * L) * B := by
  have hd : (diagonal fun i ↦ Real.exp (-Real.log (a i))) = diagonal fun i ↦ (a i)⁻¹ :=
    congrArg diagonal (funext fun i ↦ by rw [Real.exp_neg, Real.exp_log (ha i)])
  show L'ᵀ * (_ * G.1 * _) * L' = _
  rw [hd]
  calc L'ᵀ * (diagonal (fun i ↦ (a i)⁻¹) * G.1 * diagonal fun i ↦ (a i)⁻¹) * L'
      = (diagonal (fun i ↦ (a i)⁻¹) * L')ᵀ * G.1 * (diagonal (fun i ↦ (a i)⁻¹) * L') := by
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = Bᵀ * (Lᵀ * G.1 * L) * B := by
        rw [hL]
        simp only [transpose_mul, Matrix.mul_assoc]

/-- **Changes of scales and coordinates keep matched marks**, also after a positive factor of
the form. -/
theorem IsMeetMark.scale (h : IsMeetMark hj g β H L w) {a : Fin (k + (n + 1)) → ℝ}
    (ha : ∀ i, 0 < a i) {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : IsUnit B.det)
    (hL : diagonal (fun i ↦ (a i)⁻¹) * L' = L * B) {c : ℝ} (hc : 0 < c) :
    IsMeetMark hj g (β * B) (c • (Bᵀ * H * B)) L' (w.scale a) := fun i ↦ by
  have hrows : scaledMeetRows hj (g i) (w.scale a).2.2 L' =
      scaledMeetRows hj (g i) w.2.2 L * B := by
    have hsub : diagonal (fun r : Fin (k + n) ↦ Real.exp ((w.scale a).2.2 r.castSucc / 2)) *
        L'.submatrix Fin.castSucc id = diagonal (fun r : Fin (k + n) ↦
          Real.exp (w.2.2 r.castSucc / 2)) * (L * B).submatrix Fin.castSucc id := by
      rw [← hL]
      ext r b
      simp only [Mark.scale, diagonal_mul, submatrix_apply, id_eq]
      rw [sub_div, mul_div_assoc, mul_div_left_comm, div_self two_ne_zero, mul_one, Real.exp_sub,
        Real.exp_log (ha _)]
      ring
    rw [scaledMeetRows, hsub, show (L * B).submatrix Fin.castSucc id =
      L.submatrix Fin.castSucc id * B from rfl, ← Matrix.mul_assoc _ _ B, ← Matrix.mul_assoc _ _ B]
    rfl
  have horth : ∀ u, (∀ z, (β * B) *ᵥ z = 0 → z ⬝ᵥ (c • (Bᵀ * H * B)) *ᵥ u = 0) →
      ∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (B *ᵥ u) = 0 := fun u hu z hz ↦ by
    have := hu (B⁻¹ *ᵥ z) (by
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one, hz])
    rw [smul_mulVec, dotProduct_smul, smul_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (B⁻¹ *ᵥ z) Bᵀ, vecMul_transpose, mulVec_mulVec, mul_nonsing_inv _ hB,
      one_mulVec] at this
    exact this.resolve_left hc.ne'
  refine ⟨hrows ▸ (h i).isMatchedForm.smul_congr hB hc, fun u v hu hv ↦ ?_, fun r u hu ↦ ?_⟩
  · rw [show L'ᵀ * (w.scale a).2.1.1 * L' = _ from transpose_mul_scale_mul ha w.2.1 hL,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Bᵀ, vecMul_transpose]
    exact (h i).isCompatible _ _ (by rw [mulVec_mulVec]; exact hu) (horth v hv)
  · rw [← mulVec_mulVec, ← (h i).agree r _ (horth u hu), mulVec_mulVec, ← hL, ← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal, Mark.scale, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

section Continuity

variable {X : Type*} [TopologicalSpace X] {Rx βx βx' : X → Matrix (Fin j) (Fin (n + 1)) ℝ}
  {Hx : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {Lx : X → Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {Px : X → Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} {ex : X → Fin (k + (n + 1)) → ℝ}

/-- **The moving marks vary continuously.** -/
theorem continuous_meetStep {u : X → ℝ} {wx : X → Mark k n} (hβ : Continuous βx)
    (hβ' : Continuous βx') (hH : Continuous Hx) (hL : Continuous Lx) (hP : Continuous Px)
    (he : Continuous ex) (hpos : ∀ x a, 0 < ex x a) (hu : Continuous u) (hw : Continuous wx)
    (h : ∀ x, IsMatchedForm (Rx x) (βx x) (Hx x))
    (h' : ∀ x, IsMatchedForm (Rx x) (βx' x) (Hx x)) :
    Continuous fun x ↦ meetStep (Lx x) (Px x) (h x) (h' x) (ex x) (u x) (wx x) := by
  have hlog : Continuous fun x ↦ fun a ↦ 2 * Real.log (ex x a) := continuous_pi fun a ↦
    ((continuous_apply a).comp he).log (fun x ↦ (hpos x a).ne') |>.const_mul 2
  have hline : Continuous fun x ↦ expLine (wx x).2.2 (ex x) (3 * u x) := by
    refine continuous_pi fun a ↦ (Continuous.log ?_ fun x ↦
      (expLine_arg_pos (wx x).2.2 (hpos x) (3 * u x) a).ne').const_mul 2
    have hc := continuous_clampUnit.comp (hu.const_mul 3)
    exact ((continuous_const.sub hc).mul (((continuous_apply a).comp hw.snd.snd).div_const 2).rexp
      ).add (hc.mul ((continuous_apply a).comp he))
  refine continuous_lineMark (hw.fst.prodMk (hw.snd.fst.prodMk hline))
    (continuous_targetMark ?_ hH hL hP hlog _) ((hu.const_mul 3).sub continuous_const)
  have hc := continuous_clampUnit.comp ((hu.const_mul 3).sub (continuous_const (y := (2 : ℝ))))
  exact ((continuous_const.sub hc).smul hβ).add (hc.smul hβ')

end Continuity

end TangleGeneral.Higher

end
