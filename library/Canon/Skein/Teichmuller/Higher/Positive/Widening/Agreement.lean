import Canon.Skein.Teichmuller.Higher.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod


noncomputable section

namespace HigherTeichmuller.PositiveAgreement

open HigherTeichmuller
open scoped LinearAlgebra.Projectivization

def castVec (v : Fin 2 → ℚ) : Fin 2 → ℝ := fun i => (v i : ℝ)

theorem castVec_zero : castVec 0 = 0 := by
  funext i
  simp [castVec]

theorem castVec_ne_zero {v : Fin 2 → ℚ} (hv : v ≠ 0) : castVec v ≠ 0 := by
  intro h
  apply hv
  funext i
  have := congrFun h i
  simpa [castVec] using this

theorem castVec_neg (v : Fin 2 → ℚ) : castVec (-v) = -castVec v := by
  funext i
  simp [castVec]

theorem castVec_smul (c : ℚ) (v : Fin 2 → ℚ) : castVec (c • v) = (c : ℝ) • castVec v := by
  funext i
  simp [castVec]

theorem sameRay_castVec {v w : Fin 2 → ℚ} (h : SameRay ℚ v w) :
    SameRay ℝ (castVec v) (castVec w) := by
  rcases h with h | h | ⟨r₁, r₂, h₁, h₂, h⟩
  · subst h
    rw [castVec_zero]
    exact SameRay.zero_left _
  · subst h
    rw [castVec_zero]
    exact SameRay.zero_right _
  · refine Or.inr (Or.inr ⟨r₁, r₂, by exact_mod_cast h₁, by exact_mod_cast h₂, ?_⟩)
    rw [← castVec_smul, ← castVec_smul, h]

def castRay : RationalRay → Module.Ray ℝ (Fin 2 → ℝ) :=
  Quotient.lift
    (fun v => rayOfNeZero ℝ (castVec ((RayVector.equiv ℚ _ v).1))
      (castVec_ne_zero (RayVector.equiv ℚ _ v).2))
    fun _ _ h => (ray_eq_iff _ _).2 (sameRay_castVec (equiv_iff_sameRay.1 h))

theorem castRay_rayOfNeZero (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    castRay (rayOfNeZero ℚ v hv) = rayOfNeZero ℝ (castVec v) (castVec_ne_zero hv) :=
  rfl

theorem castRay_wellDefined {v w : Fin 2 → ℚ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : rayOfNeZero ℚ v hv = rayOfNeZero ℚ w hw) :
    rayOfNeZero ℝ (castVec v) (castVec_ne_zero hv) =
      rayOfNeZero ℝ (castVec w) (castVec_ne_zero hw) :=
  (ray_eq_iff _ _).2 (sameRay_castVec ((ray_eq_iff _ _).1 h))

theorem castRay_injective : Function.Injective castRay := by
  intro r s h
  induction r using Module.Ray.ind with
  | h v hv =>
  induction s using Module.Ray.ind with
  | h w hw =>
  rw [castRay_rayOfNeZero, castRay_rayOfNeZero, ray_eq_iff] at h
  obtain ⟨c, hc, hcw⟩ := h.exists_pos_left (castVec_ne_zero hv) (castVec_ne_zero hw)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
  have hi' : (v i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hci : c = ((w i / v i : ℚ) : ℝ) := by
    have := congrFun hcw i
    simp only [castVec, Pi.smul_apply, smul_eq_mul] at this
    push_cast
    rw [eq_div_iff hi']
    exact this
  have key : (w i / v i) • v = w := by
    funext j
    have := congrFun hcw j
    simp only [castVec, Pi.smul_apply, smul_eq_mul, hci] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this
  have hq : 0 < w i / v i := by
    have : (0 : ℝ) < ((w i / v i : ℚ) : ℝ) := hci ▸ hc
    exact_mod_cast this
  rw [ray_eq_iff, ← key]
  exact SameRay.sameRay_pos_smul_right v hq

theorem castRay_neg (r : RationalRay) : castRay (-r) = -castRay r := by
  induction r using Module.Ray.ind with
  | h v hv =>
  rw [neg_rayOfNeZero, castRay_rayOfNeZero, castRay_rayOfNeZero, neg_rayOfNeZero]
  congr 1
  exact castVec_neg v

theorem range_castRay : Set.range castRay =
    {ρ | ∃ (v : Fin 2 → ℚ) (hv : castVec v ≠ 0), rayOfNeZero ℝ (castVec v) hv = ρ} := by
  ext ρ
  constructor
  · rintro ⟨r, rfl⟩
    induction r using Module.Ray.ind with
    | h v hv => exact ⟨v, castVec_ne_zero hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ≠ 0 := by
      rintro rfl
      exact hv castVec_zero
    exact ⟨rayOfNeZero ℚ v hv', rfl⟩

theorem rayOfNeZero_mem_range_castRay_of_eq_smul {x : Fin 2 → ℝ} (hx : x ≠ 0)
    (u : Fin 2 → ℚ) (t : ℝ) (ht : t ≠ 0) (hxu : x = t • castVec u) :
    rayOfNeZero ℝ x hx ∈ Set.range castRay := by
  subst hxu
  have hu : u ≠ 0 := by
    rintro rfl
    apply hx
    rw [castVec_zero, smul_zero]
  rcases ht.lt_or_gt with h | h
  · refine ⟨rayOfNeZero ℚ (-u) (neg_ne_zero.2 hu), ?_⟩
    rw [castRay_rayOfNeZero, ray_eq_iff]
    have e : t • castVec u = (-t) • castVec (-u) := by
      rw [castVec_neg, smul_neg, neg_smul, neg_neg]
    rw [e]
    exact SameRay.sameRay_pos_smul_right _ (neg_pos.2 h)
  · refine ⟨rayOfNeZero ℚ u hu, ?_⟩
    rw [castRay_rayOfNeZero, ray_eq_iff]
    exact SameRay.sameRay_pos_smul_right _ h

theorem rayOfNeZero_mem_range_castRay_iff (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    rayOfNeZero ℝ x hx ∈ Set.range castRay ↔ x 0 = 0 ∨ ∃ q : ℚ, x 1 / x 0 = q := by
  constructor
  · rintro ⟨r, hr⟩
    induction r using Module.Ray.ind with
    | h v hv =>
    rw [castRay_rayOfNeZero, ray_eq_iff] at hr
    obtain ⟨c, hc, hcx⟩ := hr.exists_pos_left (castVec_ne_zero hv) hx
    by_cases h0 : x 0 = 0
    · exact Or.inl h0
    · refine Or.inr ⟨v 1 / v 0, ?_⟩
      have e0 : x 0 = c * (v 0 : ℝ) := by rw [← hcx]; rfl
      have e1 : x 1 = c * (v 1 : ℝ) := by rw [← hcx]; rfl
      rw [e0, e1]
      push_cast
      rw [mul_div_mul_left _ _ hc.ne']
  · intro h
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        funext i
        fin_cases i
        · exact h0
        · exact h1
      refine rayOfNeZero_mem_range_castRay_of_eq_smul hx ![0, 1] (x 1) h1 ?_
      funext i
      fin_cases i <;> simp [castVec, h0]
    · obtain ⟨q, hq⟩ := h.resolve_left h0
      refine rayOfNeZero_mem_range_castRay_of_eq_smul hx ![1, q] (x 0) h0 ?_
      funext i
      fin_cases i
      · simp [castVec]
      · simp [castVec]
        rw [← hq]
        field_simp


def toC (v : Fin 2 → ℚ) : ℂ := ⟨v 0, v 1⟩

def sweep (ε : ℤˣ) (v w : Fin 2 → ℚ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (((ε : ℤ) : ℝ) * (Complex.arg (toC w) - Complex.arg (toC v)))

theorem toC_ne_zero {v : Fin 2 → ℚ} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h
  apply hv
  have h0 : ((v 0 : ℚ) : ℝ) = 0 := congrArg Complex.re h
  have h1 : ((v 1 : ℚ) : ℝ) = 0 := congrArg Complex.im h
  funext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1

theorem sweep_mem (ε : ℤˣ) (v w : Fin 2 → ℚ) : sweep ε v w ∈ Set.Ico 0 (2 * Real.pi) :=
  toIcoMod_mem_Ico' _ _

theorem sweep_self (ε : ℤˣ) (v : Fin 2 → ℚ) : sweep ε v v = 0 := by
  simp [sweep, toIcoMod_apply_left]

theorem sin_sweep (ε : ℤˣ) (v w : Fin 2 → ℚ) :
    Real.sin (sweep ε v w) =
      Real.sin (((ε : ℤ) : ℝ) * (Complex.arg (toC w) - Complex.arg (toC v))) := by
  rw [sweep, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]

theorem sin_sweep_sub (ε : ℤˣ) (u v w : Fin 2 → ℚ) :
    Real.sin (sweep ε u w - sweep ε u v) = Real.sin (sweep ε v w) := by
  rw [sin_sweep ε v w]
  simp only [sweep, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  have key : ∀ (n₁ n₂ : ℤ),
      ((ε : ℤ) : ℝ) * (Complex.arg (toC w) - Complex.arg (toC u)) - n₁ * (2 * Real.pi) -
        (((ε : ℤ) : ℝ) * (Complex.arg (toC v) - Complex.arg (toC u)) - n₂ * (2 * Real.pi)) =
      ((ε : ℤ) : ℝ) * (Complex.arg (toC w) - Complex.arg (toC v)) -
        ((n₁ - n₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    intro n₁ n₂
    push_cast
    ring
  rw [key, Real.sin_sub_int_mul_two_pi]

theorem det_eq_norm_mul_sin (v w : Fin 2 → ℚ) :
    ((v 0 * w 1 - v 1 * w 0 : ℚ) : ℝ) =
      ‖toC v‖ * ‖toC w‖ * Real.sin (Complex.arg (toC w) - Complex.arg (toC v)) := by
  have h1 := Complex.norm_mul_cos_arg (toC v)
  have h2 := Complex.norm_mul_sin_arg (toC v)
  have h3 := Complex.norm_mul_cos_arg (toC w)
  have h4 := Complex.norm_mul_sin_arg (toC w)
  have e : ‖toC v‖ * ‖toC w‖ * Real.sin (Complex.arg (toC w) - Complex.arg (toC v)) =
      (‖toC v‖ * Real.cos (Complex.arg (toC v))) * (‖toC w‖ * Real.sin (Complex.arg (toC w))) -
        (‖toC v‖ * Real.sin (Complex.arg (toC v))) *
          (‖toC w‖ * Real.cos (Complex.arg (toC w))) := by
    rw [Real.sin_sub]
    ring
  rw [e, h1, h2, h3, h4]
  simp only [toC]
  push_cast
  ring

theorem det_pos_iff_sin_sweep_pos (ε : ℤˣ) {v w : Fin 2 → ℚ} (hv : v ≠ 0) (hw : w ≠ 0) :
    0 < ((ε : ℤ) : ℚ) * (v 0 * w 1 - v 1 * w 0) ↔ 0 < Real.sin (sweep ε v w) := by
  have hn : 0 < ‖toC v‖ * ‖toC w‖ :=
    mul_pos (norm_pos_iff.2 (toC_ne_zero hv)) (norm_pos_iff.2 (toC_ne_zero hw))
  have e : (((((ε : ℤ) : ℚ) * (v 0 * w 1 - v 1 * w 0) : ℚ)) : ℝ) =
      ‖toC v‖ * ‖toC w‖ * Real.sin (sweep ε v w) := by
    rw [Rat.cast_mul, det_eq_norm_mul_sin, sin_sweep]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Rat.cast_neg,
        Rat.cast_one, neg_one_mul, Real.sin_neg]
      ring
  rw [← Rat.cast_pos (K := ℝ), e]
  exact ⟨fun h => pos_of_mul_pos_right h hn.le, fun h => mul_pos hn h⟩

theorem isCoherentLift_iff_sweep {k : ℕ} (ε : ℤˣ) (p : Fin (k + 1) → ℙ ℚ (Fin 2 → ℚ))
    (r : Fin (k + 1) → RationalRay) (v : Fin (k + 1) → Fin 2 → ℚ) (hv : ∀ i, v i ≠ 0)
    (hr : ∀ i, rayOfNeZero ℚ (v i) (hv i) = r i)
    (hp : ∀ i, Projectivization.mk ℚ (v i) (hv i) = p i) :
    IsCoherentLift ε p r ↔
      StrictMono (fun i => sweep ε (v 0) (v i)) ∧ ∀ i, sweep ε (v 0) (v i) < Real.pi := by
  constructor
  · intro h
    have hsin : ∀ i j, i < j → 0 < Real.sin (sweep ε (v i) (v j)) := fun i j hij =>
      (det_pos_iff_sin_sweep_pos ε (hv i) (hv j)).1
        (h.2 i j hij (v i) (v j) (hv i) (hv j) (hr i) (hr j))
    have hpi : ∀ i, sweep ε (v 0) (v i) < Real.pi := by
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [sweep_self]
        exact Real.pi_pos
      · have hs := hsin 0 j.succ (Fin.succ_pos j)
        have hm := sweep_mem ε (v 0) (v j.succ)
        by_contra hle
        push Not at hle
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := sweep ε (v 0) (v j.succ) - Real.pi)
          (by linarith) (by linarith [hm.2])
        rw [Real.sin_sub_pi] at this
        linarith
    refine ⟨fun i j hij => ?_, hpi⟩
    have hs := hsin i j hij
    rw [← sin_sweep_sub ε (v 0)] at hs
    have hi := sweep_mem ε (v 0) (v i)
    have hj := sweep_mem ε (v 0) (v j)
    by_contra hle
    push Not at hle
    have hrange : -Real.pi ≤ sweep ε (v 0) (v j) - sweep ε (v 0) (v i) := by
      linarith [hpi i, hj.1]
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 hle) hrange]
  · rintro ⟨hmono, hlt⟩
    refine ⟨fun i => ⟨v i, hv i, hr i, hp i⟩, fun i j hij v' w' hv' hw' ev ew => ?_⟩
    have h0 : 0 < ((ε : ℤ) : ℚ) * (v i 0 * v j 1 - v i 1 * v j 0) := by
      rw [det_pos_iff_sin_sweep_pos ε (hv i) (hv j), ← sin_sweep_sub ε (v 0)]
      have := hmono hij
      have hi := sweep_mem ε (v 0) (v i)
      exact Real.sin_pos_of_pos_of_lt_pi (by simp only at this; linarith)
        (by linarith [hlt j, hi.1])
    rw [← hr i] at ev
    rw [← hr j] at ew
    obtain ⟨c, hc, rfl⟩ := ((ray_eq_iff (hv i) hv').mp ev.symm).exists_pos_left (hv i) hv'
    obtain ⟨d, hd, rfl⟩ := ((ray_eq_iff (hv j) hw').mp ew.symm).exists_pos_left (hv j) hw'
    have e : ((ε : ℤ) : ℚ) * ((c • v i) 0 * (d • v j) 1 - (c • v i) 1 * (d • v j) 0) =
        (c * d) * (((ε : ℤ) : ℚ) * (v i 0 * v j 1 - v i 1 * v j 0)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_pos (mul_pos hc hd) h0

theorem injective_of_isCoherentLift {k : ℕ} {ε : ℤˣ} {p : Fin k → ℙ ℚ (Fin 2 → ℚ)}
    {r : Fin k → RationalRay} (h : IsCoherentLift ε p r) : Function.Injective p := by
  intro i j hij
  by_contra hne
  have key : ∀ a b, a < b → p a = p b → False := by
    intro a b hab hpab
    obtain ⟨v, hv, hrv, hpv⟩ := h.1 a
    obtain ⟨w, hw, hrw, hpw⟩ := h.1 b
    have hd := h.2 a b hab v w hv hw hrv hrw
    rw [← hpv, ← hpw, Projectivization.mk_eq_mk_iff'] at hpab
    obtain ⟨c, rfl⟩ := hpab
    simp only [Pi.smul_apply, smul_eq_mul] at hd
    have : c * w 0 * w 1 - c * w 1 * w 0 = 0 := by ring
    rw [this, mul_zero] at hd
    exact lt_irrefl _ hd
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt hij
  · exact key j i hlt hij.symm

end HigherTeichmuller.PositiveAgreement
