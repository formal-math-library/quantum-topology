import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# The Rogers dilogarithm on flattenings of every parity

On a flattening `(z; p, q)` with integers of any parity the expression
`Li₂ z + Log z Log (1 - z) / 2 + π i / 2 (p Log (1 - z) + q Log z) - π² / 6` satisfies the
lifted five-term equation modulo `π²`.  At log parameters shifted by `s π i` and `t π i` to
a point of the curve `exp a + exp b = 1` it differs from the regulator modulo `π²` by the bilinear
term `π i / 2 (s b + t a)`, which cancels on the lifted five-term configurations.

## Main definitions

* `VolumeConjecture.Expansion.rogersTerm`: the expression at one flattening.

## Main results

* `VolumeConjecture.Expansion.mk_rogersTerm_eq`: comparison with `ExtendedBloch.regulator`.
* `VolumeConjecture.Expansion.sum_rogersTerm_fiveTerm`: the lifted five-term equation.
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion

open FlattenedBloch

/-- The Rogers dilogarithm of a flattening `(z; p, q)`, as a complex number. -/
def rogersTerm (F : Flattening) : ℂ :=
  dilog F.z.1 + log F.z.1 * log (1 - F.z.1) / 2 +
    π * I / 2 * (F.p * log (1 - F.z.1) + F.q * log F.z.1) - (π : ℂ) ^ 2 / 6

/-- A flattening shifted to a point of the curve `exp a + exp b = 1`: modulo `π²` the Rogers
dilogarithm changes by the bilinear term of the shift. -/
theorem mk_rogersTerm_eq (F : Flattening) {a b : ℂ} {s t : ℤ}
    (h₀ : F.logParam 0 = a + s * π * I) (h₁ : F.logParam 1 = -b + t * π * I)
    (ha : exp a = F.z.1) (hab : exp a + exp b = 1) :
    (rogersTerm F : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) =
      ExtendedBloch.modPiSq (ExtendedBloch.regulator ⟨(a, b), hab⟩) +
        ((π * I / 2 * (s * b + t * a) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) := by
  simp only [Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  have hz1 : (1 : ℂ) - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (ha.trans (exp_log F.z.2.1).symm)
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1
    ((eq_sub_of_add_eq' hab).trans ((congrArg (1 - ·) ha).trans (exp_log hz1).symm))
  rw [← QuotientAddGroup.mk'_apply, ExtendedBloch.regulator, ExtendedBloch.Cover.proj,
    ExtendedBloch.modPiSq, QuotientAddGroup.map_mk, AddMonoidHom.id_apply]
  simp only [ha, ← QuotientAddGroup.mk'_apply, ← map_add]
  refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
    ⟨k * t + l * s - 2 * k * l, ?_⟩)
  have hp : (F.p : ℂ) = 2 * k + s := mul_right_cancel₀
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) (by linear_combination h₀ + hk)
  have hq : (F.q : ℂ) = -2 * l + t := mul_right_cancel₀
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) (by linear_combination h₁ - hl)
  rw [rogersTerm, hk, hl, hp, hq, zsmul_eq_mul]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- Modulo `π²` the regulator satisfies the lifted five-term equation. -/
theorem sum_regulator_fiveTerm {w : Fin 5 → ExtendedBloch.Cover}
    (hw : ExtendedBloch.IsLiftedFiveTerm w) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      ExtendedBloch.modPiSq (ExtendedBloch.regulator (w i)) = 0 := by
  have h := congrArg ExtendedBloch.modPiSq
    (ExtendedBloch.fiveTermRelations_le_ker_regulatorSum
      (AddSubgroup.subset_closure ⟨w, hw, rfl⟩))
  simpa [ExtendedBloch.regulatorSum, map_sum, map_zsmul] using h

/-- The lifted five-term equation for flattenings of every parity. -/
theorem sum_rogersTerm_fiveTerm {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      (rogersTerm (F i) : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) = 0 := by
  obtain ⟨⟨x, y, hx0, hx1, hy0, hy1, hxy, hz⟩, e2, e3, k3, e4, k4⟩ := hF
  set L : Fin 5 → ℂ := fun i => log (F i).z.1 with hL
  set L' : Fin 5 → ℂ := fun i => log (1 - (F i).z.1) with hL'
  have hne0 : ∀ i, (F i).z.1 ≠ 0 := fun i => (F i).z.2.1
  have hne1 : ∀ i, 1 - (F i).z.1 ≠ 0 := fun i => sub_ne_zero.2 (F i).z.2.2.symm
  simp only [Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one] at e2 e3 k3 e4 k4
  -- the five points of the curve
  let A : Fin 5 → ℂ := ![L 0, L 1, L 1 - L 0, L 1 - L 0 + L' 0 - L' 1, L' 0 - L' 1]
  let B : Fin 5 → ℂ := ![L' 0, L' 1, L' 2, L' 2 - L' 1, L' 2 - L' 1 + L 0]
  let s : Fin 5 → ℤ := ![(F 0).p, (F 1).p, (F 1).p - (F 0).p,
    (F 1).p - (F 0).p + (F 1).q - (F 0).q, (F 1).q - (F 0).q]
  let t : Fin 5 → ℤ := ![(F 0).q, (F 1).q, (F 2).q, (F 2).q - (F 1).q,
    (F 2).q - (F 1).q - (F 0).p]
  have h0 : ∀ i, (F i).logParam 0 = A i + s i * π * I := by
    intro i
    fin_cases i <;>
      simp only [Flattening.logParam, A, s, hL, hL', Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · push_cast; linear_combination e2
    · push_cast; linear_combination e3
    · push_cast; linear_combination e4
  have h1 : ∀ i, (F i).logParam 1 = -B i + t i * π * I := by
    intro i
    fin_cases i <;>
      simp only [Flattening.logParam, B, t, hL, hL', Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · push_cast; linear_combination k3
    · push_cast; linear_combination k4
  have hyx : 1 - y / x ≠ 0 := by simpa [hz 2] using hne1 2
  have hy' : 1 - y ≠ 0 := sub_ne_zero.2 hy1.symm
  have hA : ∀ i, exp (A i) = (F i).z.1 ∧ exp (B i) = 1 - (F i).z.1 := by
    intro i
    fin_cases i <;>
      simp only [A, B, hL, hL', exp_sub, exp_add, exp_log (hne0 _), exp_log (hne1 _), Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, and_self] <;>
      simp only [hz, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      constructor <;> first | trivial | (field_simp; ring)
  have hc : ∀ i, exp (A i) + exp (B i) = 1 := fun i => by rw [(hA i).1, (hA i).2]; ring
  have hw : ExtendedBloch.IsLiftedFiveTerm fun i => ⟨(A i, B i), hc i⟩ :=
    ⟨⟨x, y, hx0, hx1, hy0, hy1, hxy, fun i => (hA i).1.trans (hz i)⟩,
      by simp [A], by simp [A, B], by simp [A, B], by simp [B], by simp [A, B]⟩
  have hR := sum_regulator_fiveTerm hw
  rw [Finset.sum_congr rfl fun (i : Fin 5) _ =>
    congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (mk_rogersTerm_eq (F i) (h0 i) (h1 i) (hA i).1 (hc i))]
  simp only [zsmul_add, Finset.sum_add_distrib, hR, zero_add]
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  convert AddSubgroup.zero_mem _
  simp only [Fin.sum_univ_five, A, B, s, t, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  simp only [zsmul_eq_mul, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  push_cast
  ring

end VolumeConjecture.Expansion

end
