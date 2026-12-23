/-
The twist round three holes braids with the sixth curve of the chain.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Lantern

/-!
# The curve after the chain of six

The twist round the holes `c 1`, `c 3` and `c 5` is the image of `x 0` under a word that carries
`x 4` to a conjugate of `x 6` by an element commuting with that twist. Hence it braids with `x 6`
as `x 0` does with `x 4`, by braid relations alone.

## Main statements

* `Surface.Wajnryb.Relations.braid_widen`: the twist round three holes braids with `x 6`.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G}

private theorem braid_six_widen :
    let S : Fin 6 → BraidGroup 7 := fun i => BraidGroup.σ i
    let P := S 0 * S 1 * S 2 * S 3
    let Q := S 3 * S 4 * S 5
    let T := S 4 * S 3 * S 5 * S 4 * (S 2 * S 3) * (S 1 * S 2) * P
    let a := S 4 * S 5 * (S 4)⁻¹
    Q * P * a = S 0 * S 1 * S 2 * (S 0 * S 1)⁻¹ * (Q * P) ∧
      T * a = P * S 3 * P⁻¹ * T := by
  constructor <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

namespace Relations

variable {g : ℕ} (R : Relations g x)
include R

/-- The twist round three holes braids with the sixth. -/
theorem braid_widen :
    x 6 * lanternWord x 2 * x 6 = lanternWord x 2 * x 6 * lanternWord x 2 := by
  have := R.three_le
  obtain ⟨h1, h2⟩ := braid_six_widen
  have e1 := congrArg R.sixHom h1
  have e2 := congrArg R.sixHom h2
  simp only [map_mul, map_inv, sixHom_σ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Nat.reduceAdd] at e1 e2
  set P := x 1 * x 2 * x 3 * x 4 with hP
  set Q := x 4 * x 5 * x 6
  set a := x 5 * x 6 * (x 5)⁻¹ with ha
  set T := x 5 * x 4 * x 6 * x 5 * (x 3 * x 4) * (x 2 * x 3)
  set q := x 1 * x 2 * x 3 * (x 1 * x 2)⁻¹ with hq
  have hK : x 0 * x 4 * x 5 * x 6 * (x 0 * x 4 * x 5)⁻¹ = Q⁻¹ * x 0 * Q := by
    have c60 : Commute (x 0) (x 6) := R.comm_zero 6 (by omega) (by omega) (by omega)
    have c50 : Commute (x 0) (x 5) := R.comm_zero 5 (by omega) (by omega) (by omega)
    have c46 : Commute (x 4) (x 6) := R.comm 4 6 (by omega) (by omega) (by omega)
    calc _ = x 0 * x 4 * (x 5 * x 6 * (x 5)⁻¹) * (x 4)⁻¹ * (x 0)⁻¹ := by group
      _ = x 0 * (x 4 * (x 6)⁻¹) * x 5 * (x 6 * (x 4)⁻¹) * (x 0)⁻¹ := by
          rw [conj_eq_inv_conj_of_braid (R.braid 5 (by omega) (by omega))]; group
      _ = (x 0 * (x 6)⁻¹) * (x 4 * x 5 * (x 4)⁻¹) * (x 6 * (x 0)⁻¹) := by
          rw [c46.inv_right.eq, ← c46.inv_left.eq]; group
      _ = (x 6)⁻¹ * (x 0 * (x 5)⁻¹) * x 4 * (x 5 * (x 0)⁻¹) * x 6 := by
          rw [conj_eq_inv_conj_of_braid (R.braid 4 (by omega) (by omega)), c60.inv_right.eq,
            ← c60.inv_left.eq]
          group
      _ = (x 6)⁻¹ * (x 5)⁻¹ * (x 0 * x 4 * (x 0)⁻¹) * x 5 * x 6 := by
          rw [c50.inv_right.eq, ← c50.inv_left.eq]; group
      _ = _ := by rw [conj_eq_inv_conj_of_braid R.braid_zero]; simp only [Q]; group
  have hcq : Commute (x 0) q := by
    have h1 := R.comm_zero 1 le_rfl (by omega) (by omega)
    have h2 := R.comm_zero 2 (by omega) (by omega) (by omega)
    exact ((h1.mul_right h2).mul_right (R.comm_zero 3 (by omega) (by omega) (by omega))).mul_right
      (h1.mul_right h2).inv_right
  have hc : Commute (Q⁻¹ * x 0 * Q) (P * a * P⁻¹) := by
    have h := hcq.map (MulAut.conj Q⁻¹).toMonoidHom
    rw [show P * a * P⁻¹ = Q⁻¹ * q * Q by
      rw [eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm, ← mul_assoc, mul_inv_eq_iff_eq_mul,
        ← mul_assoc, e1, ← mul_assoc]]
    simpa using h
  set w := widenMover x with hw'
  set h := (x 0 * x 4 * x 5)⁻¹ * (P * x 5) with hh
  have hw : w = (T * (x 0 * x 4 * x 5 * x 6))⁻¹ * P := by
    simp only [w, widenMover, T, hP]; group
  have key : w * x 4 * w⁻¹ = h * x 6 * h⁻¹ := by
    have e : T * P * a * (T * P)⁻¹ = P * x 4 * P⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul]; exact e2
    calc w * x 4 * w⁻¹ = (T * (x 0 * x 4 * x 5 * x 6))⁻¹ * (P * x 4 * P⁻¹) *
          (T * (x 0 * x 4 * x 5 * x 6)) := by rw [hw]; group
      _ = (x 0 * x 4 * x 5)⁻¹ * ((x 0 * x 4 * x 5 * x 6 * (x 0 * x 4 * x 5)⁻¹)⁻¹ *
          (P * a * P⁻¹) * (x 0 * x 4 * x 5 * x 6 * (x 0 * x 4 * x 5)⁻¹)) * (x 0 * x 4 * x 5) := by
          rw [← e]; group
      _ = _ := by
          rw [hK, mul_assoc (Q⁻¹ * x 0 * Q)⁻¹, ← hc.eq, inv_mul_cancel_left]
          simp only [hh, ha]; group
  have hce : Commute h (lanternWord x 2) := by
    have hi : ∀ i, i ≤ 5 → Commute (x i) (lanternWord x 2) := fun i hi =>
      R.commute_widen (.inl hi) (by omega)
    exact (((hi 0 (by omega)).mul_left (hi 4 (by omega))).mul_left (hi 5 le_rfl)).inv_left.mul_left
      (((((hi 1 (by omega)).mul_left (hi 2 (by omega))).mul_left (hi 3 (by omega))).mul_left
        (hi 4 (by omega))).mul_left (hi 5 le_rfl))
  have hb := braid_conj R.braid_zero w
  rw [key, show w * x 0 * w⁻¹ = lanternWord x 2 from rfl] at hb
  have := braid_conj hb h⁻¹
  rw [show h⁻¹ * lanternWord x 2 * h⁻¹⁻¹ = lanternWord x 2 by
      rw [hce.inv_left.eq, mul_inv_cancel_right],
    show h⁻¹ * (h * x 6 * h⁻¹) * h⁻¹⁻¹ = x 6 by group] at this
  exact this.symm

end Relations

end Surface.Wajnryb
