import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Limit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.GaussDivisibility

/-!
# Continuity of the twist functional at a root of unity

The denominator `δ_ε` times `1 - q ^ r` divides `(q; q)ₙ` for large `n`, and the Gauss functional
takes the ideal of the products of length `M` into multiples of `(q; q)_⌈M/2⌉`. So after the
square of the denominator it takes the deep ideals into multiples of `δ_ε (1 - q ^ r)`: the
quotient by `δ_ε` then vanishes at the roots with `q ^ r = 1`, also where `δ_ε` does.

## Main statements

* `Canon.CartanDatum.IsFiniteType.exists_forall_twistDenominator_mul_dvd_qPochhammer`
-/

noncomputable section

open Finset

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {R : Type*} [CommRing R]

/-- The Weyl vector is positive on the positive roots. -/
lemma weightPairing_weylVector_pos {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    0 < D.weightPairing D.weylVector β := by
  obtain ⟨⟨g, -, i, hg⟩, hpos⟩ := hβ
  refine weightPairing_pos (fun _ ↦ by simp [weylVector]) hpos fun e ↦ ?_
  rw [e, LinearEquiv.map_eq_zero_iff, Finsupp.single_eq_zero] at hg
  exact one_ne_zero hg

/-- The denominator times `1 - q ^ r` divides `(q; q)ₙ` for large `n`. -/
theorem IsFiniteType.exists_forall_twistDenominator_mul_dvd_qPochhammer (h : D.IsFiniteType)
    (q : Rˣ) (ε : ℤˣ) {r : ℕ} (hr : 0 < r) :
    ∃ n, ∀ N, n ≤ N →
      D.twistDenominator q ε * (1 - (q : R) ^ r) ∣ qPochhammer (q : R) N := by
  classical
  obtain ⟨n, hn⟩ := exists_forall_prod_dvd_qPochhammer (q : R)
    (insert none (h.finite_positiveRoots.toFinset.image some))
    (fun o ↦ o.elim r fun β ↦ (D.weightPairing D.weylVector β).toNat) (by
      intro o ho
      simp only [Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at ho
      obtain rfl | ⟨β, hβ, rfl⟩ := ho
      · exact hr
      · exact Int.pos_iff_toNat_pos.1 (weightPairing_weylVector_pos hβ))
  refine ⟨n, fun N hN ↦ dvd_trans ?_ (hn N hN)⟩
  rw [Finset.prod_insert (by simp), Finset.prod_image (by simp), mul_comm (D.twistDenominator q ε),
    twistDenominator, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots]
  refine mul_dvd_mul dvd_rfl (Finset.prod_dvd_prod_of_dvd _ _ fun β hβ ↦ ?_)
  have hpos := weightPairing_weylVector_pos (h.finite_positiveRoots.mem_toFinset.1 hβ)
  show _ ∣ 1 - (q : R) ^ (D.weightPairing D.weylVector β).toNat
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q, Int.toNat_of_nonneg hpos.le]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨((q ^ D.weightPairing D.weylVector β : Rˣ) : R), ?_⟩
    simp [sub_mul]
  · exact ⟨-1, by simp⟩

end Canon.CartanDatum

end
