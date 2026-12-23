import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Annulus
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisCrossings

/-!
# Monotone loops in annulus coordinates

A closed curve whose angle in annulus coordinates increases by `K` over a period meets the ray
from the left puncture `K` times and winds `K` times round that puncture. If it passes the angle
one half `m` times inside the radius of the right puncture and then `K - m` times outside, it
meets the segment between the punctures `m` times, and its word has as many copies of the left
generator and then of the product of the two.

## Main results

* `Canon.PretzelTwoThree.hasLogShift_punctureDirection_left`
* `Canon.PretzelTwoThree.loopRepresents_annulusLoop`
* `Canon.PretzelTwoThree.encard_annulusLoop_inter_le`
-/

noncomputable section

open Real Set Function
open Canon.Skein Canon.Skein.TwicePuncturedDisc Canon.AxisPunctures

namespace Canon.PretzelTwoThree

variable {u ρ : ℝ → ℝ}

/-- The closed curve of the disc with the given annulus coordinates. -/
def annulusLoop (u ρ : ℝ → ℝ) (t : ℝ) : twicePuncturedDisc := toDisc (annulusPoint (u t) (ρ t))

/-- Over a period the angle grows by `K`, and the radius comes back. -/
structure IsAnnulusLoop (u ρ : ℝ → ℝ) (K : ℕ) : Prop where
  continuous : Continuous u
  continuous_radius : Continuous ρ
  add_one : ∀ t, u (t + 1) = u t + K
  periodic : Periodic ρ 1
  radius_mem : ∀ t, ρ t ∈ Ioo (0 : ℝ) 1
  avoids : ∀ t, ρ t = 4 / 5 → ∀ k : ℤ, u t ≠ 1 / 2 + k

variable {K : ℕ}

lemma continuous_annulusPoint (h : IsAnnulusLoop u ρ K) :
    Continuous fun t => annulusPoint (u t) (ρ t) := by
  refine Complex.equivRealProdCLM.continuous.comp (Continuous.div ?_ ?_ fun t =>
    two_sub_annulusCoord_ne_zero (h.radius_mem t)) <;>
  · have := h.continuous
    have := h.continuous_radius
    simp only [annulusCoord]
    fun_prop

lemma continuous_annulusLoop (h : IsAnnulusLoop u ρ K) : Continuous (annulusLoop u ρ) := by
  refine continuous_induced_rng.2 ?_
  rw [show Subtype.val ∘ annulusLoop u ρ = fun t => annulusPoint (u t) (ρ t) from
    funext fun t => coe_toDisc (annulusPoint_mem (h.radius_mem t) (h.avoids t))]
  exact continuous_annulusPoint h

lemma periodic_annulusLoop (h : IsAnnulusLoop u ρ K) : Periodic (annulusLoop u ρ) 1 := fun t =>
  congrArg toDisc ((annulusPoint_eq_iff (h.radius_mem _) (h.radius_mem _)).2
    ⟨h.periodic t, -K, by rw [h.add_one]; push_cast; ring⟩)

/-- The offset from the left puncture, as a multiple of the turn by the angle. -/
lemma axisOffset_left_annulusLoop (h : IsAnnulusLoop u ρ K) (t : ℝ) :
    axisOffset (-2) (annulusLoop u ρ t).1 =
      ((-6 * ρ t : ℝ) : ℂ) * (2 - annulusCoord (u t) (ρ t))⁻¹ *
        Complex.exp ((2 * π * u t : ℝ) * Complex.I) := by
  have hne := two_sub_annulusCoord_ne_zero (U := u t) (h.radius_mem t)
  have e : axisOffset (-2) (annulusLoop u ρ t).1 =
      discCoordInv (annulusCoord (u t) (ρ t)) + 2 := by
    rw [annulusLoop, coe_toDisc (annulusPoint_mem (h.radius_mem t) (h.avoids t))]
    refine Complex.ext ?_ ?_ <;> simp [axisOffset, annulusPoint]
  rw [e, discCoordInv, div_add' _ _ _ hne, mul_right_comm, div_eq_mul_inv, annulusCoord]
  push_cast
  ring

/-- The curve winds round the left puncture as often as its angle. -/
theorem hasLogShift_punctureDirection_left (h : IsAnnulusLoop u ρ K) :
    HasLogShift (fun t => (punctureDirection notMem_puncture_left (annulusLoop u ρ t) : ℂ)) K := by
  have hexp : HasLogShift (fun t => Complex.exp ((2 * π * u t : ℝ) * Complex.I)) K :=
    ⟨fun t => (2 * π * u t : ℝ) * Complex.I,
      by have := h.continuous; fun_prop, fun t => rfl,
      fun t => by simp only [h.add_one]; push_cast; ring⟩
  have hn : ∀ t, 0 < ‖axisOffset (-2) (annulusLoop u ρ t).1‖ := fun t =>
    norm_pos_iff.2 (axisOffset_ne_zero notMem_puncture_left _)
  have hg := (hexp.mul_slitPlane (g := fun t =>
    ((6 * ρ t / ‖axisOffset (-2) (annulusLoop u ρ t).1‖ : ℝ) : ℂ) *
      (2 - annulusCoord (u t) (ρ t))⁻¹) ?_ (fun t => ?_) fun t => ?_).const_mul
        (neg_ne_zero.2 (one_ne_zero (α := ℂ)))
  · convert hg using 1
    funext t
    show axisOffset (-2) (annulusLoop u ρ t).1 / (‖axisOffset (-2) (annulusLoop u ρ t).1‖ : ℂ) = _
    rw [axisOffset_left_annulusLoop h]
    push_cast
    ring
  · have hP := continuous_subtype_val.comp (continuous_annulusLoop h)
    have hA : Continuous fun t => axisOffset (-2) (annulusLoop u ρ t).1 :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun t => ((annulusLoop u ρ t).1.1 - -2, (annulusLoop u ρ t).1.2)) (by fun_prop)
    refine (Complex.continuous_ofReal.comp ((h.continuous_radius.const_smul (6 : ℝ)).div hA.norm
      fun t => (hn t).ne')).mul (Continuous.inv₀ ?_ fun t =>
        two_sub_annulusCoord_ne_zero (h.radius_mem t))
    have := h.continuous
    have := h.continuous_radius
    simp only [annulusCoord]
    fun_prop
  · simp only [periodic_annulusLoop h t, h.periodic t, h.add_one, annulusCoord,
      show ((2 * π * (u t + (K : ℝ)) : ℝ) : ℂ) * Complex.I =
        (2 * π * u t : ℝ) * Complex.I + ((K : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.re_ofReal_mul, Complex.inv_re]
    have hre : 0 < (2 - annulusCoord (u t) (ρ t)).re := by
      rw [Complex.sub_re, re_annulusCoord, Complex.re_ofNat]
      nlinarith [neg_one_le_cos (2 * π * u t), (h.radius_mem t).1, (h.radius_mem t).2]
    exact mul_pos (div_pos (by linarith [(h.radius_mem t).1]) (hn t))
      (div_pos hre (Complex.normSq_pos.2 (two_sub_annulusCoord_ne_zero (h.radius_mem t))))

/-- The sign of the winding round the left puncture. -/
theorem loopSign_left_annulusLoop (h : IsAnnulusLoop u ρ K) :
    loopSign (fun t => punctureDirection notMem_puncture_left (annulusLoop u ρ t)) =
      (-1) ^ K := by
  rw [loopSign_eq_negOnePow (hasLogShift_punctureDirection_left h)]
  exact Int.negOnePow_def _

/-- A curve inside the radius of the right puncture winds evenly round it. -/
theorem loopSign_right_annulusLoop (h : IsAnnulusLoop u ρ K) (hlt : ∀ t, ρ t < 4 / 5) :
    loopSign (fun t => punctureDirection notMem_puncture_right (annulusLoop u ρ t)) = 1 := by
  have hneg : ∀ t, (axisOffset 2 (annulusLoop u ρ t).1).re < 0 ∨
      (axisOffset 2 (annulusLoop u ρ t).1).im ≠ 0 := fun t => by
    rw [or_iff_not_imp_right, not_not, annulusLoop,
      coe_toDisc (annulusPoint_mem (h.radius_mem t) (h.avoids t))]
    intro (h2 : (annulusPoint (u t) (ρ t)).2 = 0)
    show (annulusPoint (u t) (ρ t)).1 - 2 < 0
    obtain ⟨e₁, e₂⟩ := annulusPoint_mul (U := u t) (h.radius_mem t)
    have hD := annulusDenom_pos (U := u t) (h.radius_mem t)
    rw [h2, zero_mul] at e₂
    have hs : sin (2 * π * u t) = 0 :=
      (mul_eq_zero.1 e₂.symm).resolve_left (by linarith [(h.radius_mem t).1])
    have hc : cos (2 * π * u t) = 1 ∨ cos (2 * π * u t) = -1 := sin_eq_zero_iff_cos_eq.1 hs
    by_contra hge
    have := mul_le_mul_of_nonneg_right
      (by linarith : 4 ≤ (annulusPoint (u t) (ρ t)).1 + 2) hD.le
    rcases hc with hc | hc <;> rw [hc] at e₁ this <;>
      nlinarith [hlt t, (h.radius_mem t).1, (h.radius_mem t).2]
  rw [loopSign_eq_negOnePow (k := 0) ?_, Int.negOnePow_zero]
  have hc : Continuous fun t =>
      (punctureDirection notMem_puncture_right (annulusLoop u ρ t) : ℂ) :=
          continuous_subtype_val.comp
    ((continuous_punctureDirection notMem_puncture_right).comp (continuous_annulusLoop h))
  have := (hasLogShift_of_mem_slitPlane (hc.const_smul (-1 : ℂ))
    (fun t => congrArg (fun q => (-1 : ℂ) • (punctureDirection notMem_puncture_right q : ℂ))
      (periodic_annulusLoop h t)) fun t => ?_).const_mul (neg_ne_zero.2 (one_ne_zero (α := ℂ)))
  · convert this using 2 with t
    simp
  · have hn : 0 < ‖axisOffset 2 (annulusLoop u ρ t).1‖ :=
      norm_pos_iff.2 (axisOffset_ne_zero notMem_puncture_right _)
    show (-1 : ℂ) • (axisOffset 2 (annulusLoop u ρ t).1 /
      (‖axisOffset 2 (annulusLoop u ρ t).1‖ : ℂ)) ∈ _
    rw [Complex.mem_slitPlane_iff, neg_one_smul, Complex.neg_re, Complex.neg_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, neg_pos, neg_ne_zero]
    exact (hneg t).imp (div_neg_of_neg_of_pos · hn) (div_ne_zero · hn.ne')

/-- The curve passes the half angles after `J` inside the radius of the right puncture `m` times
and then outside. -/
def PassesHalves (u ρ : ℝ → ℝ) (J : ℤ) (K m : ℕ) : Prop :=
  ∀ i < K, ∀ t, u t = J + i + 1 / 2 → if i < m then ρ t < 4 / 5 else 4 / 5 < ρ t

variable {J : ℤ} {m : ℕ}

lemma IsAnnulusLoop.add_int (h : IsAnnulusLoop u ρ K) (t : ℝ) (j : ℤ) :
    u (t + j) = u t + j * K := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.add_one, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have := h.add_one (t + (-(i : ℝ) - 1))
    rw [show t + (-(i : ℝ) - 1) + 1 = t + -(i : ℝ) by ring, ih] at this
    linarith

lemma IsAnnulusLoop.exists_eq (h : IsAnnulusLoop u ρ K) (hK : K ≠ 0) (y : ℝ) : ∃ t, u t = y := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
  obtain ⟨j, hj⟩ := exists_int_gt ((y - u 0) / K)
  obtain ⟨i, hi⟩ := exists_int_lt ((y - u 0) / K)
  rw [div_lt_iff₀ hK'] at hj
  rw [lt_div_iff₀ hK'] at hi
  exact mem_range_of_exists_le_of_exists_ge h.continuous
    ⟨i, by rw [← zero_add (i : ℝ), h.add_int]; linarith⟩
    ⟨j, by rw [← zero_add (j : ℝ), h.add_int]; linarith⟩

lemma IsAnnulusLoop.periodic_int (h : IsAnnulusLoop u ρ K) (t : ℝ) (j : ℤ) : ρ (t + j) = ρ t := by
  simpa using h.periodic.int_mul j t

/-- The curve represents the word of the halves it passes, the last ones to the left. -/
theorem loopRepresents_annulusLoop (h : IsAnnulusLoop u ρ K) (hu : StrictMono u) (hK : K ≠ 0)
    (hm : m ≤ K) (hp : PassesHalves u ρ J K m) :
    LoopRepresents (fun t => toAxisPlane (annulusLoop u ρ t))
      (FreeGroup.lift (lasso 2)
        ((FreeGroup.of 0 * FreeGroup.of 1) ^ (K - m) * FreeGroup.of 0 ^ m)) := by
  choose τ hτ using fun i : ℕ => h.exists_eq hK (J + (i : ℝ) / 2)
  let j : ℕ → ℕ := fun i => if Odd i then (if i / 2 < m then 1 else 2) else 0
  have hlast : τ (2 * K) = τ 0 + 1 := hu.injective (by
    rw [h.add_one, hτ, hτ]; push_cast; ring)
  have hval : ∀ {t U}, u t = U → toAxisPlane (annulusLoop u ρ t) =
      toAxisPlane (toDisc (annulusPoint U (ρ t))) := fun e => by rw [annulusLoop, e]
  have hodd : ∀ k, j (2 * k + 1) = if k < m then 1 else 2 := fun k => by
    simp only [j, if_pos (odd_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
  have heven : ∀ k, j (2 * k) = 0 := fun k => by simp [j]
  have hlift : ∀ k : Fin K, span 2 (j (2 * k + 1)) (j (2 * k + 2)) = FreeGroup.lift (lasso 2)
      (if (k : ℕ) < m then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of 1) := fun k => by
    rw [hodd, show 2 * (k : ℕ) + 2 = 2 * (k + 1) by ring, heven]
    split_ifs
    · rw [FreeGroup.lift_apply_of]
      rfl
    · rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      simpa [List.ofFn_succ] using (prod_lasso 2).symm
  have hmem : ∀ {p q : ℕ} {t : ℝ}, t ∈ uIcc (τ p) (τ q) → u t ∈ uIcc (J + (p : ℝ) / 2) (J + q / 2)
      :=
    fun {p q t} ht => by rw [← hτ p, ← hτ q]; exact hu.monotone.image_uIcc_subset ⟨t, ht, rfl⟩
  have := loopRepresents_of_alternating (K := K)
    ⟨_, toAxisPlane.continuous.comp (continuous_annulusLoop h)⟩
    (fun t => congrArg toAxisPlane (periodic_annulusLoop h t)) τ hlast j
    (by rw [heven, show j 0 = 0 from heven 0])
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi t ht => ?_) (fun i hi t ht => ?_)
  · simp only [hlift] at this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [List.ofFn_add, List.reverse_append, List.prod_append] at this
    simp only [Fin.val_castLE, Fin.val_natAdd, Fin.is_lt, if_true, if_neg (Nat.not_lt.2
      (Nat.le_add_right m _)), List.ofFn_const, List.reverse_replicate, List.prod_replicate] at this
    rw [map_mul, map_pow, map_pow, Nat.add_sub_cancel_left]
    exact this
  · show (toAxisPlane (annulusLoop u ρ (τ i))).1.im = 0
    rw [hval (hτ i)]
    have hav : ρ (τ i) = 4 / 5 → ∀ k : ℤ, (J + (i : ℝ) / 2) ≠ 1 / 2 + k :=
      fun e k => hτ i ▸ h.avoids _ e k
    obtain ⟨a₁, a₂, -, -⟩ := toAxisPlane_annulusPoint (h.radius_mem (τ i)) hav
    have hs : sin (2 * π * (J + (i : ℝ) / 2)) = 0 := sin_two_pi_mul_eq_zero_iff.2 (by
      rcases i.even_or_odd' with ⟨k, rfl | rfl⟩
      · exact .inl ⟨J + k, by push_cast; ring⟩
      · exact .inr ⟨J + k, by push_cast; ring⟩)
    exact le_antisymm (a₂ hs.ge) (a₁ hs.le)
  · intro k
    show ((k : ℕ) < j i → ((k : ℕ) : ℝ) < (toAxisPlane (annulusLoop u ρ (τ i))).1.re) ∧
      (j i ≤ (k : ℕ) → (toAxisPlane (annulusLoop u ρ (τ i))).1.re < (k : ℕ))
    rw [hval (hτ i)]
    have hav : ρ (τ i) = 4 / 5 → ∀ k : ℤ, (J + (i : ℝ) / 2) ≠ 1 / 2 + k :=
      fun e k => hτ i ▸ h.avoids _ e k
    obtain ⟨-, -, a₃, a₄⟩ := toAxisPlane_annulusPoint (h.radius_mem (τ i)) hav
    rcases i.even_or_odd' with ⟨l, rfl | rfl⟩
    · have := a₃ ⟨J + l, by push_cast; ring⟩
      rw [heven]
      exact ⟨fun h' => absurd h' (Nat.not_lt_zero _), fun _ => this.trans_le (Nat.cast_nonneg _)⟩
    · obtain ⟨b₀, b₁, b₂⟩ := a₄ ⟨J + l, by push_cast; ring⟩
      have hside := hp l (by omega) _ (show u (τ (2 * l + 1)) = J + l + 1 / 2 by
        rw [hτ]; push_cast; ring)
      rw [hodd]
      split_ifs at hside ⊢ with hl
      · have := b₁ hside
        fin_cases k <;> simp at this b₀ ⊢ <;> linarith
      · have := b₂ hside
        fin_cases k <;> simp at this b₀ ⊢ <;> linarith
  · show (toAxisPlane (annulusLoop u ρ t)).1.im ≤ 0
    rw [hval rfl]
    refine (toAxisPlane_annulusPoint (h.radius_mem t) (h.avoids t)).2.1 ?_
    obtain ⟨q₁, q₂⟩ := hmem ht
    push_cast at q₁ q₂
    rw [min_eq_left (by linarith)] at q₁
    rw [max_eq_right (by linarith)] at q₂
    rw [show 2 * π * u t = 2 * π * (u t - (J + i : ℤ)) + ((J + i : ℤ) : ℝ) * (2 * π) by ring,
      sin_add_int_mul_two_pi]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le (by push_cast; linarith))
      (by push_cast; nlinarith [pi_pos])
  · show 0 ≤ (toAxisPlane (annulusLoop u ρ t)).1.im
    rw [hval rfl]
    refine (toAxisPlane_annulusPoint (h.radius_mem t) (h.avoids t)).1 ?_
    obtain ⟨q₁, q₂⟩ := hmem ht
    push_cast at q₁ q₂
    rw [min_eq_left (by linarith)] at q₁
    rw [max_eq_right (by linarith)] at q₂
    rw [show 2 * π * u t =
        2 * π * (u t - (J + i + 1 : ℤ)) + ((J + i + 1 : ℤ) : ℝ) * (2 * π) by ring,
      sin_add_int_mul_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos two_pi_pos.le (by push_cast; linarith))
      (by push_cast; nlinarith [pi_pos])

/-- The curve meets the ray at most `K` times and the segment at most `m` times. -/
theorem encard_annulusLoop_inter_le (h : IsAnnulusLoop u ρ K) (hu : StrictMono u) (hK : K ≠ 0)
    (hp : PassesHalves u ρ J K m) :
    (range (annulusLoop u ρ) ∩ leftRay).encard ≤ K ∧
      (range (annulusLoop u ρ) ∩ middleSegment).encard ≤ m := by
  have key : ∀ t (c : ℝ) (k : ℤ), u t = c + k → ∃ i < K, ∃ s, u s = c + (J + i) ∧
      ρ s = ρ t ∧ annulusLoop u ρ s = annulusLoop u ρ t := by
    intro t c k hk
    set q := (k - J) / (K : ℤ)
    have hlt := Int.emod_lt_of_pos (k - J) (b := (K : ℤ)) (by omega)
    have hge := Int.emod_nonneg (k - J) (b := (K : ℤ)) (by omega)
    refine ⟨((k - J) % (K : ℤ)).toNat, by omega, t + (-q : ℤ), ?_, h.periodic_int t _, ?_⟩
    · rw [h.add_int, hk]
      have e := congrArg (fun x : ℤ => (x : ℝ)) (Int.emod_add_mul_ediv (k - J) (K : ℤ))
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at e
      rw [show ((((k - J) % (K : ℤ)).toNat : ℕ) : ℝ) = (((k - J) % (K : ℤ) : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hge]]
      push_cast
      linarith
    · simpa using (periodic_annulusLoop h).int_mul (-q) t
  choose τ hτ using fun i : ℕ => h.exists_eq hK (J + (i : ℝ) / 2)
  have count : ∀ (k : ℕ) (g : ℕ → ℕ) (S : Set twicePuncturedDisc),
      S ⊆ (fun i => annulusLoop u ρ (τ (g i))) '' (↑(Finset.range k) : Set ℕ) → S.encard ≤ k :=
    fun k g S hS => (encard_le_encard hS).trans ((encard_image_le _ _).trans (by
      rw [encard_coe_eq_coe_finsetCard, Finset.card_range]))
  constructor
  · refine count K (2 * ·) _ ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    obtain ⟨k, hk⟩ :=
      (toDisc_annulusPoint_mem_leftRay_iff (h.radius_mem t) (h.avoids t)).1 ht
    obtain ⟨i, hi, s, hs, -, e⟩ := key t 0 k (by rw [hk, zero_add])
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), ?_⟩
    simp only
    rw [← e, hu.injective ((hτ (2 * i)).trans (hs.trans (by push_cast; ring)).symm)]
  · refine count m (2 * · + 1) _ ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    obtain ⟨hlt, k, hk⟩ :=
      (toDisc_annulusPoint_mem_middleSegment_iff (h.radius_mem t) (h.avoids t)).1 ht
    obtain ⟨i, hi, s, hs, hρ, e⟩ := key t (1 / 2) k hk
    have hside := hp i hi s (by rw [hs]; ring)
    have him : i < m := by
      by_contra hc
      rw [if_neg hc, hρ] at hside
      linarith
    refine ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 him), ?_⟩
    simp only
    rw [← e, hu.injective ((hτ (2 * i + 1)).trans (hs.trans (by push_cast; ring)).symm)]

end Canon.PretzelTwoThree

end
