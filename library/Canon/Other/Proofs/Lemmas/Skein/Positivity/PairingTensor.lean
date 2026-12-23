import Canon.Other.Proofs.Lemmas.DiagramAlgebra.SpinWeight
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The tensors of pairings at loop value minus two

A pairing of points on a line has at loop value `-2` the tensor of the antisymmetric form on two
letters, with a minus sign for every crossing of two of its chords. The three pairings of four of
the points, the others being paired alike, have tensors with sum zero; this is the skein relation
at `A = ± 1`. The tensors of the pairings without crossings are linearly independent, being the
weights of the spin model at `q = -1`.

## Main definitions

* `Canon.PlanarMatching.pairingCrossings`: the number of crossings of the chords of a pairing.
* `Canon.PlanarMatching.pairingTensor`: the signed tensor of a pairing.

## Main statements

* `Canon.PlanarMatching.pairingTensor_three_term`
* `Canon.PlanarMatching.linearIndependent_pairingTensor`
-/

namespace Canon.PlanarMatching

open Finset Function

variable {l : ℕ}

/-- One if the chord at `x` starts first and crosses the chord at `y`, zero otherwise. -/
def crossingIndicator (f : Fin l → Fin l) (x y : Fin l) : ℕ :=
  if x < y ∧ y < f x ∧ f x < f y then 1 else 0

/-- The number of crossings of the chords of a pairing of points on a line, drawn above it. -/
def pairingCrossings (f : Fin l → Fin l) : ℕ :=
  ∑ x, ∑ y, crossingIndicator f x y

/-- The signed tensor of a pairing: the product of the antisymmetric form over its chords, with
a minus sign for every crossing. -/
def pairingTensor (f : Fin l → Fin l) (w : Fin l → Bool) : ℤ :=
  (-1) ^ pairingCrossings f * ∏ a, spinFactor (-1) (w a) (w (f a)) (f a < a)

/-- The chords of a matching do not cross. -/
theorem pairingCrossings_mate (D : PlanarMatching l 0) : pairingCrossings D.mate = 0 :=
  Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => if_neg fun ⟨h₁, h₂, h₃⟩ =>
    (D.mate_mem_of_mem h₁ h₂).2.asymm h₃

/-- The tensor of a pairing without crossings is the weight of the spin model at `q = -1`. -/
theorem pairingTensor_mate (D : PlanarMatching l 0) :
    pairingTensor D.mate = spinWeight (-1 : ℤ) D := by
  funext w
  rw [pairingTensor, pairingCrossings_mate, pow_zero, one_mul]
  rfl

/-- The weights of the spin model are linearly independent. -/
theorem linearIndependent_spinWeight {R : Type*} [CommRing R] [NoZeroDivisors R] (q : R) :
    LinearIndependent R fun D : PlanarMatching l 0 => spinWeight q D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg D₀
  by_contra hD₀
  obtain ⟨D, hD, hmin⟩ := (Finset.univ.filter fun D => g D ≠ 0).exists_min_image
    (fun D => plusSum fun a => decide (a < D.mate a)) ⟨D₀, by simp [hD₀]⟩
  have h0 := congrFun hg fun a => decide (a < D.mate a)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single D, spinWeight_leftEnds, mul_one] at h0
  · exact (Finset.mem_filter.1 hD).2 h0
  · intro E _ hE
    by_contra hne
    obtain ⟨hle, heq⟩ := plusSum_leftEnds_le (right_ne_zero_of_mul hne)
    have := heq (le_antisymm hle (hmin E (by simp [left_ne_zero_of_mul hne])))
    exact hE (eq_of_left_ends fun a => decide_eq_decide.1 (this a).symm)
  · simp

/-- The tensors of the pairings without crossings are linearly independent. -/
theorem linearIndependent_pairingTensor :
    LinearIndependent ℤ fun D : PlanarMatching l 0 => pairingTensor D.mate := by
  simpa only [pairingTensor_mate] using linearIndependent_spinWeight (l := l) (-1 : ℤ)

/-- Modulo two, a chord crosses the chord from `p` to `r` as often as it has one of their ends
inside. -/
theorem crossingIndicator_chord {f : Fin l → Fin l} {x p r : Fin l} (hp : f p = r) (hr : f r = p)
    (hpr : p < r) (hxp : x ≠ p) (hxr : x ≠ r) (hyp : f x ≠ p) (hyr : f x ≠ r) :
    ((crossingIndicator f x p + crossingIndicator f p x + crossingIndicator f x r +
      crossingIndicator f r x : ℕ) : ZMod 2) =
      (((if x < p ∧ p < f x then 1 else 0) + if x < r ∧ r < f x then 1 else 0 : ℕ) : ZMod 2) := by
  rw [ZMod.natCast_eq_natCast_iff']
  simp only [crossingIndicator, hp, hr, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  split_ifs <;> omega

/-- The sign of the pairing of four points that crosses is opposite to those of the other two. -/
theorem pairingCrossings_mod_two {a b c d : Fin l} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {f g h : Fin l → Fin l} (hf : Involutive f) (hg : Involutive g) (hh : Involutive h)
    (hfab : f a = b) (hfcd : f c = d) (hgac : g a = c) (hgbd : g b = d) (hhad : h a = d)
    (hhbc : h b = c) (hfg : ∀ x ∉ ({a, b, c, d} : Finset (Fin l)), g x = f x)
    (hfh : ∀ x ∉ ({a, b, c, d} : Finset (Fin l)), h x = f x) :
    (pairingCrossings g : ZMod 2) = pairingCrossings f + 1 ∧
      (pairingCrossings h : ZMod 2) = pairingCrossings f := by
  classical
  set Q : Finset (Fin l) := {a, b, c, d} with hQdef
  have hba : f b = a := by rw [← hfab, hf]
  have hdc : f d = c := by rw [← hfcd, hf]
  have hca : g c = a := by rw [← hgac, hg]
  have hdb : g d = b := by rw [← hgbd, hg]
  have hda : h d = a := by rw [← hhad, hh]
  have hcb : h c = b := by rw [← hhbc, hh]
  have hout : ∀ x ∈ Qᶜ, f x ∉ Q := by
    intro x hx hfx
    refine Finset.mem_compl.1 hx ?_
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hfx ⊢
    rcases hfx with e | e | e | e <;> rw [← hf x, e] <;> simp [hfab, hba, hfcd, hdc]
  have split : ∀ k : Fin l → Fin l, pairingCrossings k =
      (∑ x ∈ Qᶜ, ∑ y ∈ Qᶜ, crossingIndicator k x y) +
        (∑ x ∈ Qᶜ, ∑ y ∈ Q, (crossingIndicator k x y + crossingIndicator k y x)) +
        ∑ x ∈ Q, ∑ y ∈ Q, crossingIndicator k x y := by
    intro k
    rw [pairingCrossings, ← Finset.sum_add_sum_compl Q]
    simp only [← Finset.sum_add_sum_compl Q (fun y => crossingIndicator k _ y),
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Qᶜ) (t := Q) (f := fun x y => crossingIndicator k y x)]
    ring
  have hsum : ∀ u : Fin l → ℕ, ∑ y ∈ Q, u y = u a + u b + u c + u d := fun u => by
    rw [hQdef, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [hcd.ne]
    · simp [hbc.ne, (hbc.trans hcd).ne]
    · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
  have hmixed : ∀ k : Fin l → Fin l, (∀ x ∉ Q, k x = f x) →
      (k a = b ∧ k b = a ∧ k c = d ∧ k d = c) ∨ (k a = c ∧ k c = a ∧ k b = d ∧ k d = b) ∨
        (k a = d ∧ k d = a ∧ k b = c ∧ k c = b) →
      ∀ x ∈ Qᶜ, ((∑ y ∈ Q, (crossingIndicator k x y + crossingIndicator k y x) : ℕ) : ZMod 2) =
        ((∑ y ∈ Q, if x < y ∧ y < f x then 1 else 0 : ℕ) : ZMod 2) := by
    intro k hk hq x hx
    have hfx := hout x hx
    have hx' := Finset.mem_compl.1 hx
    have hkx := hk x hx'
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton, not_or] at hfx hx'
    obtain ⟨xa, xb, xc, xd⟩ := hx'
    obtain ⟨ya, yb, yc, yd⟩ := hfx
    rw [hsum, hsum]
    rcases hq with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂, e₃, e₄⟩
    · have h₁ := crossingIndicator_chord e₁ e₂ hab xa xb (hkx ▸ ya) (hkx ▸ yb)
      have h₂ := crossingIndicator_chord e₃ e₄ hcd xc xd (hkx ▸ yc) (hkx ▸ yd)
      rw [hkx] at h₁ h₂
      push_cast at h₁ h₂ ⊢
      linear_combination h₁ + h₂
    · have h₁ := crossingIndicator_chord e₁ e₂ (hab.trans hbc) xa xc (hkx ▸ ya) (hkx ▸ yc)
      have h₂ := crossingIndicator_chord e₃ e₄ (hbc.trans hcd) xb xd (hkx ▸ yb) (hkx ▸ yd)
      rw [hkx] at h₁ h₂
      push_cast at h₁ h₂ ⊢
      linear_combination h₁ + h₂
    · have h₁ := crossingIndicator_chord e₁ e₂ ((hab.trans hbc).trans hcd) xa xd (hkx ▸ ya)
        (hkx ▸ yd)
      have h₂ := crossingIndicator_chord e₃ e₄ hbc xb xc (hkx ▸ yb) (hkx ▸ yc)
      rw [hkx] at h₁ h₂
      push_cast at h₁ h₂ ⊢
      linear_combination h₁ + h₂
  have hcompl : ∀ k : Fin l → Fin l, (∀ x ∉ Q, k x = f x) →
      ∀ x ∈ Qᶜ, ∀ y ∈ Qᶜ, crossingIndicator k x y = crossingIndicator f x y :=
        fun k hk x hx y hy => by
    rw [crossingIndicator, crossingIndicator, hk x (Finset.mem_compl.1 hx),
      hk y (Finset.mem_compl.1 hy)]
  have i₁ : ∑ x ∈ Q, ∑ y ∈ Q, crossingIndicator f x y = 0 := by
    simp [hsum, crossingIndicator, hfab, hba, hfcd, hdc, hab, hbc, hcd, hab.trans hbc,
      hbc.trans hcd, (hab.trans hbc).trans hcd,
      hab.not_gt, hbc.not_gt, hcd.not_gt, (hab.trans hbc).not_gt, (hbc.trans hcd).not_gt,
      ((hab.trans hbc).trans hcd).not_gt]
  have i₂ : ∑ x ∈ Q, ∑ y ∈ Q, crossingIndicator g x y = 1 := by
    simp [hsum, crossingIndicator, hgac, hca, hgbd, hdb, hab, hbc, hcd, hab.trans hbc,
      hbc.trans hcd, (hab.trans hbc).trans hcd,
      hab.not_gt, hbc.not_gt, hcd.not_gt, (hab.trans hbc).not_gt, (hbc.trans hcd).not_gt,
      ((hab.trans hbc).trans hcd).not_gt]
  have i₃ : ∑ x ∈ Q, ∑ y ∈ Q, crossingIndicator h x y = 0 := by
    simp [hsum, crossingIndicator, hhad, hda, hhbc, hcb, hab, hbc, hcd, hab.trans hbc,
      hbc.trans hcd, (hab.trans hbc).trans hcd,
      hab.not_gt, hbc.not_gt, hcd.not_gt, (hab.trans hbc).not_gt, (hbc.trans hcd).not_gt,
      ((hab.trans hbc).trans hcd).not_gt]
  have key : ∀ k : Fin l → Fin l, (∀ x ∉ Q, k x = f x) →
      (k a = b ∧ k b = a ∧ k c = d ∧ k d = c) ∨ (k a = c ∧ k c = a ∧ k b = d ∧ k d = b) ∨
        (k a = d ∧ k d = a ∧ k b = c ∧ k c = b) →
      (pairingCrossings k : ZMod 2) =
        ((∑ x ∈ Qᶜ, ∑ y ∈ Qᶜ, crossingIndicator f x y : ℕ) : ZMod 2) +
          (∑ x ∈ Qᶜ, ((∑ y ∈ Q, if x < y ∧ y < f x then 1 else 0 : ℕ) : ZMod 2)) +
          ((∑ x ∈ Q, ∑ y ∈ Q, crossingIndicator k x y : ℕ) : ZMod 2) := fun k hk hq => by
    rw [split k, Nat.cast_add, Nat.cast_add,
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hcompl k hk x hx y hy,
      Nat.cast_sum (s := Qᶜ) (f := fun x =>
        ∑ y ∈ Q, (crossingIndicator k x y + crossingIndicator k y x)),
      Finset.sum_congr rfl (hmixed k hk hq)]
  rw [key f (fun _ _ => rfl) (.inl ⟨hfab, hba, hfcd, hdc⟩),
    key g hfg (.inr (.inl ⟨hgac, hca, hgbd, hdb⟩)),
    key h hfh (.inr (.inr ⟨hhad, hda, hhbc, hcb⟩)), i₁, i₂, i₃]
  simp

/-- The tensors of the three pairings of four points, the other points paired alike, sum to
zero. -/
theorem pairingTensor_three_term {a b c d : Fin l} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {f g h : Fin l → Fin l} (hf : Involutive f) (hg : Involutive g) (hh : Involutive h)
    (hfab : f a = b) (hfcd : f c = d) (hgac : g a = c) (hgbd : g b = d) (hhad : h a = d)
    (hhbc : h b = c) (hfg : ∀ x ∉ ({a, b, c, d} : Finset (Fin l)), g x = f x)
    (hfh : ∀ x ∉ ({a, b, c, d} : Finset (Fin l)), h x = f x) (w : Fin l → Bool) :
    pairingTensor f w + pairingTensor g w + pairingTensor h w = 0 := by
  classical
  obtain ⟨hgs, hhs⟩ := pairingCrossings_mod_two hab hbc hcd hf hg hh hfab hfcd hgac hgbd hhad
    hhbc hfg hfh
  have hpow : ∀ m n : ℕ, (m : ZMod 2) = n → (-1 : ℤ) ^ m = (-1) ^ n := fun m n e => by
    rw [neg_one_pow_eq_pow_mod_two, (ZMod.natCast_eq_natCast_iff' m n 2).1 e,
      ← neg_one_pow_eq_pow_mod_two]
  set Q : Finset (Fin l) := {a, b, c, d} with hQdef
  have hba : f b = a := by rw [← hfab, hf]
  have hdc : f d = c := by rw [← hfcd, hf]
  have hca : g c = a := by rw [← hgac, hg]
  have hdb : g d = b := by rw [← hgbd, hg]
  have hda : h d = a := by rw [← hhad, hh]
  have hcb : h c = b := by rw [← hhbc, hh]
  let F : (Fin l → Fin l) → Fin l → ℤ := fun k x => spinFactor (-1) (w x) (w (k x)) (k x < x)
  have hrest : ∀ k : Fin l → Fin l, (∀ x ∉ Q, k x = f x) →
      ∏ x, F k x = (F k a * F k b * F k c * F k d) * ∏ x ∈ Qᶜ, F f x := fun k hk => by
    rw [← Finset.prod_mul_prod_compl Q, hQdef, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_insert, Finset.prod_singleton]
    · rw [← hQdef, Finset.prod_congr rfl fun x hx =>
        (show F k x = F f x by simp only [F, hk x (Finset.mem_compl.1 hx)])]
      ring
    · simp [hcd.ne]
    · simp [hbc.ne, (hbc.trans hcd).ne]
    · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
  simp only [pairingTensor]
  rw [hpow (pairingCrossings g) (pairingCrossings f + 1) (by push_cast; exact hgs),
    hpow (pairingCrossings h) (pairingCrossings f) hhs, pow_succ,
    hrest f (fun _ _ => rfl), hrest g hfg, hrest h hfh]
  simp only [F, spinFactor, hfab, hba, hfcd, hdc, hgac, hca, hgbd, hdb, hhad, hda, hhbc, hcb, hab,
    hbc, hcd, hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd, hab.not_gt, hbc.not_gt,
    hcd.not_gt, (hab.trans hbc).not_gt, (hbc.trans hcd).not_gt, ((hab.trans hbc).trans hcd).not_gt]
  cases w a <;> cases w b <;> cases w c <;> cases w d <;> simp

end Canon.PlanarMatching
