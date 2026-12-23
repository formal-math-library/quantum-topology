import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingLevel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Transport
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnVector
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedCluster

/-!
# Levels of turned legs

Points that keep to their sides of a strip, in the order of a given level, with legs that, turned
back, stay in a disc of the radius of the strip in their order and framed as in a drawing, form a
convex set of levels. These sets go round with the legs, so turned legs are a reference family.

## Main definitions

* `Canon.Skein.RibbonLevel.turnedSet`: the levels of legs turned by an angle.
* `Canon.Skein.RibbonLevel.turnReference`: legs turned round a centre, as a reference family.

## Main statements

* `Canon.Skein.RibbonLevel.convex_turnedSet`, `Canon.Skein.RibbonLevel.isLevel_of_mem_turnedSet`
* `Canon.Skein.RibbonLevel.periodic_turnedSet`
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u w

variable {κ : Type u} {ι : Type w} {n : ℕ}

/-- The levels near the legs turned `θ` times clockwise round `z`: the other points keep to the
sides of the strip of half width `W` in the order of `o`, the legs lie in the disc of radius `W`
and, turned back, in their order, and turned back all are framed to the left. -/
def turnedSet (e : ι → TangleEnd κ) (f : Fin n → TangleEnd κ) (o : Level ι) (z : ℝ × ℝ) (W θ : ℝ) :
    Set (Level (ι ⊕ Fin n)) :=
  {c | IsLeft (Sum.elim e f) (Sum.elim (fun i => c (.inl i))
      fun j => (c (.inr j)).map id (rotate (-(2 * π * θ)))) ∧
    (∀ i, if (o i).1.1 < z.1 then (c (.inl i)).1.1 < z.1 - W else z.1 + W < (c (.inl i)).1.1) ∧
    (∀ i j, (o i).1.1 < (o j).1.1 → (c (.inl i)).1.1 < (c (.inl j)).1.1) ∧
    (∀ j, ((c (.inr j)).1.1 - z.1) ^ 2 + ((c (.inr j)).1.2 - z.2) ^ 2 < W ^ 2) ∧
    ∀ i j, i < j → (rotate (-(2 * π * θ)) ((c (.inr i)).1 - z)).1 <
      (rotate (-(2 * π * θ)) ((c (.inr j)).1 - z)).1}

variable {e : ι → TangleEnd κ} {f : Fin n → TangleEnd κ} {o : Level ι} {z : ℝ × ℝ} {W : ℝ}

private theorem combo_lt {x y x' y' a b : ℝ} (h : x < x') (h' : y < y') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * x + b * y < a * x' + b * y' := by
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  · linarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left h'.le hb]

/-- The levels of turned legs form a convex set. -/
theorem convex_turnedSet (θ : ℝ) : Convex ℝ (turnedSet e f o z W θ) := by
  intro c ⟨hc₀, hc₁, hc₂, hc₃, hc₄⟩ d ⟨hd₀, hd₁, hd₂, hd₃, hd₄⟩ a b ha hb hab
  have centred : ∀ j, ((a • c + b • d) j).1 - z = a • ((c j).1 - z) + b • ((d j).1 - z) :=
    fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst]
      obtain rfl : b = 1 - a := by linarith
      module
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_, fun i j hij => ?_⟩
  · have h₁ := hc₀ i
    have h₂ := hd₀ i
    rcases i with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.map_snd, Pi.add_apply,
      Pi.smul_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      rotate_combo, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h₁ h₂ ⊢
    · cases hv : (e i).2 <;> simp only [hv, cond_false, cond_true] at h₁ h₂ ⊢ <;>
        simpa using combo_lt h₁ h₂ ha hb hab
    · cases hv : (f j).2 <;> simp only [hv, cond_false, cond_true] at h₁ h₂ ⊢ <;>
        simpa using combo_lt h₁ h₂ ha hb hab
  · have h₁ := hc₁ i
    have h₂ := hd₁ i
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    split_ifs at h₁ h₂ ⊢ <;>
    · have := combo_lt h₁ h₂ ha hb hab
      rw [← add_mul, hab, one_mul] at this
      exact this
  · simpa using combo_lt (hc₂ i j hij) (hd₂ i j hij) ha hb hab
  · have e := centred (.inr j)
    have ex := congrArg Prod.fst e
    have ez := congrArg Prod.snd e
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at ex ez
    rw [ex, ez]
    have := combo_lt (hc₃ j) (hd₃ j) ha hb hab
    rw [← add_mul, hab, one_mul] at this
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (sq_nonneg ((c (.inr j)).1.1 - (d (.inr j)).1.1))
        (sq_nonneg ((c (.inr j)).1.2 - (d (.inr j)).1.2)))]
  · simp only [centred, rotate_combo, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact combo_lt (hc₄ i j hij) (hd₄ i j hij) ha hb hab

/-- The levels of turned legs are levels when the others are apart in `x`. -/
theorem isLevel_of_mem_turnedSet (hW : 0 ≤ W) (ho : Function.Injective fun i => (o i).1.1) {θ : ℝ}
    {c : Level (ι ⊕ Fin n)} (hc : c ∈ turnedSet e f o z W θ) : IsLevel c := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hc
  have apart : ∀ i j, (c (.inl i)).1 ≠ (c (.inr j)).1 := fun i j e => by
    have hi := h₁ i
    have hj := h₃ j
    rw [e] at hi
    have := sq_nonneg ((c (.inr j)).1.2 - z.2)
    split_ifs at hi <;> nlinarith
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) e
    · refine congrArg Sum.inl (ho ?_)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(h₂ i j h).ne (congrArg Prod.fst e), (h₂ j i h).ne (congrArg Prod.fst e).symm]
    · exact absurd e (apart i j)
    · exact absurd e.symm (apart j i)
    · refine congrArg Sum.inr ?_
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (h₄ i j h).ne (by rw [show (c (.inr i)).1 = (c (.inr j)).1 from e])
      · exact (h₄ j i h).ne (by rw [show (c (.inr i)).1 = (c (.inr j)).1 from e])
  · rintro (i | j) e'
    · have := h₀ (.inl i)
      simp only [Sum.elim_inl, e'] at this
      cases he : (e i).2 <;> simp [he] at this
    · have := h₀ (.inr j)
      simp only [Sum.elim_inr, Prod.map_snd, e', rotate] at this
      cases hf : (f j).2 <;> simp [hf] at this

/-- A whole turn does not change the levels of turned legs. -/
theorem periodic_turnedSet : Function.Periodic (turnedSet e f o z W) 1 := fun θ => by
  have h : ∀ p, rotate (-(2 * π * (θ + 1))) p = rotate (-(2 * π * θ)) p := fun p => by
    rw [show -(2 * π * (θ + 1)) = -(2 * π * θ) - 2 * π by ring]
    simp [rotate]
  simp only [turnedSet, funext h]

/-- Legs turned round a centre among other points, as a reference family. -/
def turnReference (e : ι → TangleEnd κ) (f : Fin n → TangleEnd κ) (o : Level ι) (z : ℝ × ℝ)
    (W : ℝ) (hW : 0 ≤ W) (b : Level (Fin n)) (ho : Function.Injective fun i => (o i).1.1)
    (hb : Sum.elim o (fun j => (z + (b j).1, (b j).2)) ∈ turnedSet e f o z W 0) :
    Reference (ι ⊕ Fin n) where
  level θ := Sum.elim o (turned (2 * π * θ) z b)
  near θ := turnedSet e f o z W θ
  continuous_level := continuous_pi fun i => by
    rcases i with i | j
    · exact continuous_const
    · simp only [Sum.elim_inr, turned, rotate]
      fun_prop
  convex_near := convex_turnedSet
  isLevel_near _ _ hc := isLevel_of_mem_turnedSet hW ho hc
  level_mem θ := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hb
    have back : ∀ p, rotate (-(2 * π * θ)) (rotate (2 * π * θ) p) = p := fun p => by
      rw [rotate_back, sub_self, mul_zero, rotate_zero]
    simp only [mul_zero, neg_zero, rotate_zero, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left]
      at h₁ h₂ h₃ h₄
    refine ⟨fun i => ?_, h₁, h₂, fun j => ?_, fun i j hij => ?_⟩
    · have := h₀ i
      rcases i with i | j
      · exact this
      · simpa [turned, back] using this
    · simp only [Sum.elim_inr, turned, rotate, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      have := h₃ j
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] at this
      linear_combination this + ((b j).1.1 ^ 2 + (b j).1.2 ^ 2) * sin_sq_add_cos_sq (2 * π * θ)
    · simpa [turned, back] using h₄ i j hij

/-- Legs evenly spread over the middle half of a segment, framed as in a drawing. -/
def spreadLegs (f : Fin n → TangleEnd κ) (W : ℝ) : Level (Fin n) := fun j =>
  ((W * ((2 * j.1 + 1 - n) / (2 * n)), 0), drawnFrame (f j))

/-- Spread legs among points that are apart from the strip and framed to the left are in the
sets of turned legs at time zero. -/
theorem spreadLegs_mem_turnedSet (hW : 0 < W) (hl : IsLeft e o)
    (ho : ∀ i, W < |(o i).1.1 - z.1|) :
    Sum.elim o (fun j => (z + (spreadLegs f W j).1, (spreadLegs f W j).2)) ∈
      turnedSet e f o z W 0 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j h => h, fun j => ?_, fun i j hij => ?_⟩
  · rcases i with i | j
    · exact hl i
    · cases hf : (f j).2 <;> simp [spreadLegs, drawnFrame, hf]
  · have := ho i
    simp only [Sum.elim_inl]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.2 h)] at this
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 h))] at this
      linarith
  · have hn : (0 : ℝ) < n := by exact_mod_cast j.pos
    have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hq : |(2 * (j.1 : ℝ) + 1 - n) / (2 * n)| < 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_lt_one (by positivity),
        abs_lt]
      constructor <;> linarith [j.1.cast_nonneg (α := ℝ)]
    simp only [Sum.elim_inr, spreadLegs, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
      add_zero, sub_self, mul_pow, zero_pow two_ne_zero]
    exact mul_lt_of_lt_one_right (by positivity) ((sq_lt_one_iff_abs_lt_one _).2 hq)
  · have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hij' : (i.1 : ℝ) < j.1 := by exact_mod_cast hij
    simp only [Sum.elim_inr, spreadLegs, add_sub_cancel_left, mul_zero, neg_zero, rotate_zero]
    gcongr

end Canon.Skein.RibbonLevel

end
