import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxis
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMember

/-!
# The straight path of a birth

Three clocks run one after the other over the unit time.  During the first the form moves straight
to a positive multiple of the model of its axis, during the second the axis moves straight to the
dual vector of the last row, with this multiple of its model, and during the third the profile
moves straight to the given one.  The profile is always one of the last row of a slope, which is
the time of the axis.  So at every time a plane which holds the span has coordinates adapted to the
form, in which the member is a sheet over an axis through the centre.

## Main definitions

* `TangleGeneral.Higher.pieceClock j`: the clocks.
* `TangleGeneral.Higher.straightPathAxis`, `straightPathForm`: the axes and the forms on the way.

## Main results

* `TangleGeneral.Higher.straightPath_mem`: the forms and axes stay in all the classes.
* `TangleGeneral.Higher.contDiffAt_straightPathForm`: they are smooth.
* `TangleGeneral.Higher.exists_straightCoordinates`: adapted coordinates of the plane.
* `TangleGeneral.Higher.isAxisSheet_straightPath`: **the members on the way.**
-/

open Matrix Set Module
open scoped ContDiff

noncomputable section

-- The kernel in a plane is a subspace of a subspace, whose basis needs this depth.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Clock

/-- The clock of the piece `j` of three. -/
def pieceClock (j : ℕ) (τ : ℝ) : ℝ :=
  Real.smoothTransition (3 * τ - j)

/-- It takes values in the unit interval. -/
theorem pieceClock_mem (j : ℕ) (τ : ℝ) : pieceClock j τ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A clock starts after the one before it has ended. -/
theorem pieceClock_succ (j : ℕ) (τ : ℝ) : pieceClock (j + 1) τ = 0 ∨ pieceClock j τ = 1 := by
  rcases le_total (3 * τ) (j + 1) with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))

/-- No clock runs at the start. -/
theorem pieceClock_zero (j : ℕ) : pieceClock j 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp)

/-- All three have ended at the end. -/
theorem pieceClock_one {j : ℕ} (hj : j ≤ 2) : pieceClock j 1 = 1 := by
  have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The clocks are smooth. -/
theorem contDiff_pieceClock (j : ℕ) : ContDiff ℝ ∞ (pieceClock j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

end Clock

variable {d i : ℕ}

/-- The axis on the way, at the time `b` of its segment. -/
def straightPathAxis (B : Matrix (Fin (i + 1)) (Fin d) ℝ) (v : Fin d → ℝ) (b : ℝ) : Fin d → ℝ :=
  (1 - b) • v + b • dualRow B (Fin.last i)

/-- The form on the way, at the times `a` and `b` of the segments of forms and of axes. -/
def straightPathForm (ε m : ℝ) (B : Matrix (Fin (i + 1)) (Fin d) ℝ) (v : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - a) • H + a • (m • birthModelForm ε B (straightPathAxis B v b))

variable {B : Matrix (Fin (i + 1)) (Fin d) ℝ} {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- The path starts at the given axis and form. -/
theorem straightPath_zero (ε m : ℝ) (B : Matrix (Fin (i + 1)) (Fin d) ℝ) (v : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (b : ℝ) :
    straightPathAxis B v 0 = v ∧ straightPathForm ε m B v H 0 b = H := by
  simp [straightPathAxis, straightPathForm]

/-- It ends at the dual vector with the multiple of its model. -/
theorem straightPath_one (ε m : ℝ) (B : Matrix (Fin (i + 1)) (Fin d) ℝ) (v : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    straightPathAxis B v 1 = dualRow B (Fin.last i) ∧
      straightPathForm ε m B v H 1 1 = m • birthModelForm ε B (dualRow B (Fin.last i)) := by
  simp [straightPathAxis, straightPathForm]

/-- Positive multiples of aligned forms are aligned. -/
theorem IsAlignedBirthForm.smul (h : IsAlignedBirthForm B v H) {m : ℝ} (hm : 0 < m) :
    IsAlignedBirthForm B v (m • H) where
  symm := by rw [transpose_smul, h.symm]
  kernel := by rw [smul_mulVec, h.kernel, smul_zero]
  orth c w hw := by rw [smul_mulVec, dotProduct_smul, h.orth c w hw, smul_zero]
  neg c hc hcv := by
    rw [smul_mulVec, dotProduct_smul]
    exact mul_neg_of_pos_of_neg hm (h.neg c hc hcv)
  pos w hw hw' := by
    rw [smul_mulVec, dotProduct_smul]
    exact mul_pos hm (h.pos w hw hw')

/-- Positive multiples of allowed forms are allowed. -/
theorem IsSlopeForm.smul {R : Matrix (Fin (i + 1)) (Fin d) ℝ} (h : IsSlopeForm R B H) {m : ℝ}
    (hm : 0 < m) : IsSlopeForm R B (m • H) := fun u hu hle ↦ h u hu <| by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hle
  exact nonpos_of_mul_nonpos_right hle hm

/-- **The path stays in all the classes** while the axis only moves once the form is the multiple
of its model. -/
theorem straightPath_mem {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin (i + 1)) (Fin d) ℝ} {ε m : ℝ}
    (hH : IsAlignedBirthForm B v H) (hS : ∀ l, IsSlopeForm (R l) B H)
    (hB : IsUnit (B * Bᵀ).det) (hε : 0 < ε) (hε' : ε ≤ slopeScale R B) (hm : 0 < m)
    (hv : rowProjection B *ᵥ v = v) (hz : 0 < dualRow B (Fin.last i) ⬝ᵥ v)
    (hrise : ∀ l, 0 < (R l *ᵥ v) (Fin.last i)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : b = 0 ∨ a = 1) :
    (rowProjection B *ᵥ straightPathAxis B v b = straightPathAxis B v b ∧
      0 < dualRow B (Fin.last i) ⬝ᵥ straightPathAxis B v b) ∧
      (∀ l, straightPathAxis B v b ∈ slopeCone (R l) B) ∧
      IsAlignedBirthForm B (straightPathAxis B v b) (straightPathForm ε m B v H a b) ∧
        ∀ l, IsSlopeForm (R l) B (straightPathForm ε m B v H a b) := by
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hz
  have hpair : ∀ l, PairsPositively (R l) B := fun l ↦ hH.pairsPositively hv hv0 hB (hS l)
  obtain ⟨hfix, hpos, hr, hal, hsl⟩ := axis_segment hpair hB hε hε' hv hz hrise hb
  refine ⟨⟨hfix, hpos⟩, fun l ↦ ⟨hfix, hr l, hpos⟩, ?_⟩
  rcases hab with rfl | rfl
  · rw [show straightPathAxis B v 0 = v from (straightPath_zero ε m B v H 0).1]
    have e : straightPathForm ε m B v H a 0 =
        (1 - a) • H + a • (m • birthModelForm ε B v) := by
      rw [straightPathForm, (straightPath_zero ε m B v H 0).1]
    rw [e]
    exact ⟨convex_setOf_isAlignedBirthForm B v hH
        ((isAlignedBirthForm_birthModelForm hε hB hv hv0).smul hm) (sub_nonneg.2 ha.2) ha.1
        (sub_add_cancel 1 a),
      fun l ↦ convex_setOf_isSlopeForm _ _ (hS l)
        ((isSlopeForm_birthModelForm hpair l hε hε' v).smul hm) (sub_nonneg.2 ha.2) ha.1
        (sub_add_cancel 1 a)⟩
  · simp only [straightPathForm, sub_self, zero_smul, zero_add, one_smul]
    exact ⟨hal.smul hm, fun l ↦ (hsl l).smul hm⟩

/-- **The path is smooth** in the data and the times. -/
theorem contDiffAt_straightPathForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : WithTop ℕ∞} {x : P} {ε m a b : P → ℝ} {B : P → Matrix (Fin (i + 1)) (Fin d) ℝ}
    {v : P → Fin d → ℝ} {H : P → Matrix (Fin d) (Fin d) ℝ} (hε : ContDiffAt ℝ r ε x)
    (hm : ContDiffAt ℝ r m x) (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x)
    (hB : ∀ c e, ContDiffAt ℝ r (fun y ↦ B y c e) x)
    (hv : ∀ e, ContDiffAt ℝ r (fun y ↦ v y e) x)
    (hH : ∀ c e, ContDiffAt ℝ r (fun y ↦ H y c e) x) (hu : IsUnit (B x * (B x)ᵀ).det)
    (hfix : rowProjection (B x) *ᵥ v x = v x) (hz : 0 < dualRow (B x) (Fin.last i) ⬝ᵥ v x)
    (hb₀ : b x ∈ Icc (0 : ℝ) 1) (c e : Fin d) :
    ContDiffAt ℝ r (fun y ↦ straightPathForm (ε y) (m y) (B y) (v y) (H y) (a y) (b y) c e) x := by
  have hax : ∀ e, ContDiffAt ℝ r (fun y ↦ straightPathAxis (B y) (v y) (b y) e) x := fun e ↦ by
    simp only [straightPathAxis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((contDiffAt_const.sub hb).mul (hv e)).add
      (hb.mul (contDiffAt_dualRow hB hu (Fin.last i) e))
  have hfix' : rowProjection (B x) *ᵥ straightPathAxis (B x) (v x) (b x) =
      straightPathAxis (B x) (v x) (b x) := by
    rw [straightPathAxis, mulVec_add, mulVec_smul, mulVec_smul, hfix,
      rowProjection_mulVec_dualRow hu]
  have hne : straightPathAxis (B x) (v x) (b x) ≠ 0 := fun h0 ↦ by
    have h : (1 - b x) * (dualRow (B x) (Fin.last i) ⬝ᵥ v x) +
        b x * (dualRow (B x) (Fin.last i) ⬝ᵥ dualRow (B x) (Fin.last i)) = 0 := by
      simpa [straightPathAxis, dotProduct_add, dotProduct_smul] using
        congrArg (dualRow (B x) (Fin.last i) ⬝ᵥ ·) h0
    exact ((convex_Ioi (0 : ℝ)) hz (dualRow_self_pos hu _) (sub_nonneg.2 hb₀.2) hb₀.1
      (sub_add_cancel 1 (b x))).ne' h
  simp only [straightPathForm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_const.sub ha).mul (hH c e)).add
    (ha.mul (hm.mul (contDiffAt_birthModelForm hε hB hax hu hfix' hne c e)))

section Coordinates

variable {n : ℕ} {R : Matrix (Fin (i + 1)) (Fin d) ℝ} {p : Fin (n + 1)}

/-- **Adapted coordinates of a plane which holds the span**: the axis along `p`, the span before
it, the common kernel of the rows after it, and the rows read the coordinates across the axis. -/
theorem exists_straightCoordinates (h : PairsPositively R B) {V : Submodule ℝ (Fin d → ℝ)}
    (hV : finrank ℝ V = n + 1) (hBV : ∀ c, Bᵀ *ᵥ c ∈ V) (hv : v ∈ slopeCone R B)
    (hp : (p : ℕ) = i) :
    ∃ T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ), Function.Injective T ∧
      LinearMap.range T.toLinearMap = V ∧
      T (Pi.single p 1) = ((R *ᵥ v) (Fin.last i))⁻¹ • v ∧
      (∀ w, (∀ a, p ≤ a → w a = 0) → rowProjection B *ᵥ T w = T w) ∧
      ∀ w, w p = 0 → ∀ a : Fin (i + 1), (R *ᵥ T w) a = w (a.castLE (by omega)) := by
  have hB := isUnit_det_mul_transpose h.isUnit_det
  have hi : i + 1 ≤ n + 1 := by omega
  set e₀ := ((R *ᵥ v) (Fin.last i))⁻¹ • v with he₀
  have hvV : v ∈ V := by
    have := hBV ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ v))
    rwa [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hv.1] at this
  have hR₀ : (R *ᵥ e₀) (Fin.last i) = 1 := by
    rw [he₀, mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv.2.1.ne']
  set f : V →ₗ[ℝ] Fin (i + 1) → ℝ := R.mulVecLin.comp V.subtype
  have hf : Function.Surjective f := fun y ↦ ⟨⟨_, hBV ((R * Bᵀ)⁻¹ *ᵥ y)⟩, by
    simp [f, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ h.isUnit_det]⟩
  have hK : finrank ℝ (LinearMap.ker f) = n - p := by
    have := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun, hV] at this
    omega
  set β := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hK
  let low : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (i + 1) → ℝ := LinearMap.pi fun a ↦
    if a = Fin.last i then 0 else LinearMap.proj (a.castLE hi)
  let high : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin d → ℝ :=
    (Fintype.linearCombination ℝ fun j ↦ ((β j : V) : Fin d → ℝ)).comp
      (LinearMap.pi fun j : Fin (n - (p : ℕ)) ↦
        LinearMap.proj (⟨(p : ℕ) + 1 + j, by omega⟩ : Fin (n + 1)))
  let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin d → ℝ :=
    (Bᵀ * (R * Bᵀ)⁻¹).mulVecLin.comp low + (LinearMap.proj p).smulRight e₀ + high
  have hlow : ∀ w a, low w a = if a = Fin.last i then 0 else w (a.castLE hi) := fun w a ↦ by
    simp only [low, LinearMap.pi_apply]
    split_ifs <;> rfl
  have hhigh : ∀ w, high w = ∑ j : Fin (n - (p : ℕ)), w ⟨(p : ℕ) + 1 + j, by omega⟩ •
      ((β j : V) : Fin d → ℝ) := fun w ↦ by
    simp [high, Fintype.linearCombination_apply]
  have hRhigh : ∀ w, R *ᵥ high w = 0 := fun w ↦ by
    rw [hhigh, mulVec_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [mulVec_smul, show R *ᵥ ((β j : V) : Fin d → ℝ) = 0 from (β j).2, smul_zero]
  have hT : ∀ w, T w = (Bᵀ * (R * Bᵀ)⁻¹) *ᵥ low w + w p • e₀ + high w := fun _ ↦ rfl
  have hRT : ∀ w, R *ᵥ T w = low w + w p • R *ᵥ e₀ := fun w ↦ by
    rw [hT, mulVec_add, mulVec_add, hRhigh, add_zero, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc, mul_nonsing_inv _ h.isUnit_det, one_mulVec]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun w hw ↦ by
    have h₁ := hRT w
    rw [hw, mulVec_zero] at h₁
    have hwp : w p = 0 := by simpa [hlow, hR₀] using (congrFun h₁ (Fin.last i)).symm
    rw [hwp, zero_smul, add_zero] at h₁
    have hh : high w = 0 := by simpa [hT, ← h₁, hwp] using hw
    have hj : ∀ j : Fin (n - (p : ℕ)), w ⟨(p : ℕ) + 1 + j, by omega⟩ = 0 := by
      refine Fintype.linearIndependent_iff.1 β.linearIndependent _ (Subtype.ext (Subtype.ext ?_))
      simpa [hhigh] using hh
    funext a
    rcases lt_trichotomy (a : ℕ) p with ha | ha | ha
    · have := congrFun h₁ ⟨a, by omega⟩
      rw [Pi.zero_apply, hlow, if_neg (by simp [Fin.ext_iff]; omega)] at this
      exact this.symm
    · rw [Fin.ext ha, hwp]
      rfl
    · have := hj ⟨(a : ℕ) - p - 1, by omega⟩
      simpa [show (p : ℕ) + 1 + (a - p - 1) = a by omega] using this
  have hmem : LinearMap.range T ≤ V := by
    rintro _ ⟨w, rfl⟩
    rw [hT, hhigh, ← mulVec_mulVec]
    exact add_mem (add_mem (hBV _) (V.smul_mem _ (V.smul_mem _ hvV)))
      (sum_mem fun j _ ↦ V.smul_mem _ (β j : V).2)
  have hz : ∀ j : Fin (n - (p : ℕ)), p < (⟨(p : ℕ) + 1 + j, by omega⟩ : Fin (n + 1)) := fun j ↦
    Fin.lt_def.2 (by simp; omega)
  refine ⟨LinearMap.toContinuousLinearMap T, hinj, ?_, ?_, fun w hw ↦ ?_, fun w hw a ↦ ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap]
    exact Submodule.eq_of_le_of_finrank_eq hmem
      (by rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun, hV])
  · show T (Pi.single p 1) = e₀
    have h₁ : low (Pi.single p 1) = 0 := funext fun a ↦ by
      rw [hlow, Pi.zero_apply, ite_eq_left_iff]
      exact fun ha ↦ Pi.single_eq_of_ne
        (fun e ↦ ha (Fin.ext (by simpa [hp] using congrArg Fin.val e))) _
    have h₂ : high (Pi.single p 1) = 0 := by
      rw [hhigh]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne (hz j).ne', zero_smul]
    rw [hT, h₁, h₂, Pi.single_eq_same, mulVec_zero, one_smul, zero_add, add_zero]
  · show rowProjection B *ᵥ T w = T w
    have h₂ : high w = 0 := by
      rw [hhigh]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hw _ (hz j).le, zero_smul]
    rw [hT, h₂, hw p le_rfl, zero_smul, add_zero, add_zero, ← mulVec_mulVec,
      rowProjection_mulVec_transpose hB]
  · show (R *ᵥ T w) a = _
    rw [hRT, hw, zero_smul, add_zero, hlow]
    split_ifs with ha
    · rw [ha, ← hw]
      congr 1
      exact Fin.ext hp
    · rfl

end Coordinates

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **The members on the way are sheets over their axes**: with rows which read through the
coordinates `A` of the positions those with a time, an allowed aligned form and an inflected
profile of the last of them, over a plane which holds the span, through a centre `c`. -/
theorem isAxisSheet_straightPath (hn : 0 < n) (hp : (p : ℕ) = i)
    {R B : Matrix (Fin (i + 1)) (Fin d) ℝ} (A : (Fin d → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ u, (R *ᵥ u) a = A u r)
    {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsAlignedBirthForm B v H) (hS : IsSlopeForm R B H) (hB : IsUnit (B * Bᵀ).det)
    (hv : v ∈ slopeCone R B) {V : Submodule ℝ (Fin d → ℝ)} (hV : finrank ℝ V = n + 1)
    (hA : ∀ u ∈ V, A u = 0 → u = 0) (hBV : ∀ c, Bᵀ *ᵥ c ∈ V) {μ : ℝ → ℝ} {x₀ : ℝ}
    (hμ : IsInflectedProfile μ x₀)
    (hμs : ContDiff ℝ ∞ μ) (c : Fin (k + n) → ℝ) {r₀ : Fin (k + n)}
    (hr₀ : (r₀ : ℕ) + 1 = k + n) :
    ∃ (T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ)) (e : Fin d → ℝ)
      (σ : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      Function.Injective T ∧ LinearMap.range T.toLinearMap = V ∧
      e = ((R *ᵥ v) (Fin.last i))⁻¹ • v ∧ T (Pi.single p 1) = e ∧
      IsAxisSheet p (affineBase (fun _ : Fin (l + 1) → ℝ ↦ c - c r₀ • A e) fun _ ↦ A e)
        (fun _ ↦ A.comp T)
        (straightSheetHeight (fun z ↦ μ z.1) (fun _ ↦ R (Fin.last i)) (fun _ ↦ H) fun _ ↦ T) σ := by
  have hv0 := ne_zero_of_mem_slopeCone hv
  obtain ⟨T, hinj, hrange, hTp, hlow, hrow⟩ :=
    exists_straightCoordinates (hH.pairsPositively hv.1 hv0 hB hS) hV hBV hv hp
  set e := ((R *ᵥ v) (Fin.last i))⁻¹ • v with he
  set c' := c - c r₀ • A e with hc'
  have hsm : IsAlignedBirthForm B (T (Pi.single p 1)) H := by
    refine ⟨hH.symm, by rw [hTp, mulVec_smul, hH.kernel, smul_zero], hH.orth,
      fun x hx hx' ↦ hH.neg x hx ?_, hH.pos⟩
    rwa [hTp, dotProduct_smul, smul_eq_zero, or_iff_right (inv_ne_zero hv.2.1.ne')] at hx'
  have hRe : (R *ᵥ e) (Fin.last i) = 1 := by
    rw [he, mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv.2.1.ne']
  let σ : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ := fun z b ↦
    if hb : (b : ℕ) < i then
      c' ⟨k + n + b - (i + 1), by omega⟩ + z.1 * A e ⟨k + n + b - (i + 1), by omega⟩
    else 0
  have hi : i + 1 ≤ n + 1 := by omega
  have hhigh : ∀ w, (∀ a, a ≤ p → w a = 0) → R *ᵥ T w = 0 := fun w hw ↦ funext fun a ↦ by
    rw [hrow w (hw p le_rfl) a, Pi.zero_apply]
    exact hw _ (Fin.le_def.2 (by simp; omega))
  have hlast : ∀ w, w p = 0 → R (Fin.last i) ⬝ᵥ T w = 0 := fun w hw ↦ by
    refine (hrow w hw (Fin.last i)).trans (Eq.trans ?_ hw)
    exact congrArg w (Fin.ext hp.symm)
  have hrv : 0 < R (Fin.last i) ⬝ᵥ T (Pi.single p 1) := by
    show 0 < (R *ᵥ T (Pi.single p 1)) (Fin.last i)
    rw [hTp, hRe]
    exact one_pos
  have hfix : rowProjection B *ᵥ T (Pi.single p 1) = T (Pi.single p 1) := by
    rw [hTp, mulVec_smul, hv.1]
  have hσ : ContDiff ℝ ∞ σ := contDiff_pi.2 fun b ↦ by
    by_cases hb : (b : ℕ) < i
    · simp only [σ, dif_pos hb]
      exact contDiff_const.add (contDiff_fst.mul contDiff_const)
    · simp only [σ, dif_neg hb]
      exact contDiff_const
  have hbase : ∀ z : ℝ × (Fin (l + 1) → ℝ), ∀ b : Fin (n + 1), b ≤ p → (p : ℕ) + 1 ≤ n + b →
      ∀ r : Fin (k + n), (r : ℕ) = k + n + b - ((p : ℕ) + 1) →
        c' r + z.1 * A e r = (if b = p then z.1 else 0) + σ z b := fun z b hb hb' r hr ↦ by
    have hbi : (b : ℕ) ≤ i := hp ▸ Fin.le_def.1 hb
    rcases eq_or_ne b p with rfl | hne
    · have hr' : A e r = 1 :=
        (hR (Fin.last i) r (by simp; omega) (by simp; omega) e).symm.trans hRe
      obtain rfl : r₀ = r := Fin.ext (by omega)
      rw [if_pos rfl, show σ z b = 0 from dif_neg (by omega), hc', Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hr']
      ring
    · have hlt : (b : ℕ) < i := by
        have := Fin.val_ne_of_ne hne
        omega
      have hr' : r = ⟨k + n + b - (i + 1), by omega⟩ := Fin.ext (by simp only; omega)
      rw [if_neg hne, zero_add, show σ z b = _ from dif_pos hlt, ← hr']
  have hcross : ∀ w, w p = 0 → ∀ b : Fin (n + 1), b ≤ p → (p : ℕ) + 1 ≤ n + b →
      ∀ r : Fin (k + n), (r : ℕ) = k + n + b - ((p : ℕ) + 1) → A (T w) r = w b :=
    fun w hw b hb hb' r hr ↦ by
      have hbi : (b : ℕ) ≤ i := hp ▸ Fin.le_def.1 hb
      rw [← hR ⟨b, by omega⟩ r (by simp; omega) (by simp; omega) (T w), hrow w hw]
      rfl
  have hz₀ : ∀ w, A.comp T w = 0 → T w = T 0 := fun w hw ↦ by
    rw [map_zero]
    exact hA _ (hrange ▸ LinearMap.mem_range_self T.toLinearMap w) hw
  exact ⟨T, e, σ, hinj, hrange, rfl, hTp, isAxisSheet_straight (μ := fun z ↦ μ z.1)
    (r := fun _ ↦ R (Fin.last i)) (H := fun _ ↦ H) (T := fun _ ↦ T) (B := fun _ ↦ B)
    (R := fun _ ↦ R) (x₀ := fun _ ↦ x₀) (c := fun _ ↦ c') (e := fun _ ↦ A e)
    (L := fun _ ↦ A.comp T)
    (σ := σ) (p := p) hn (hμs.comp contDiff_fst) contDiff_const (fun _ _ ↦ contDiff_const)
    contDiff_const (fun _ ↦ hsm) (fun _ ↦ hS) (fun _ ↦ hfix) (fun _ ↦ hμ) (fun _ ↦ hinj)
    (fun _ ↦ hlow) (fun _ ↦ hhigh) (fun _ ↦ hlast) (fun _ ↦ hrv) contDiff_const contDiff_const
    contDiff_const (fun _ w _ hw ↦ hinj (hz₀ w hw)) hσ
    (fun _ ↦ dif_neg (by omega)) hbase fun _ ↦ hcross⟩

end TangleGeneral.Higher
