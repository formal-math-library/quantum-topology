/-
The definition of the Ohtsuki series in the form of its source.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.OhtsukiSeries
import Canon.Lemmas.ComparisonTheorems.OhtsukiSeries.Evaluation

/-!
# The Ohtsuki series, as its source defines it

Habiro defines the Ohtsuki series of an integral homology sphere `M` by formula (12.4) of his
paper: `ev_ζ(τ^O(M)) = τ_ζ(M)` in `lim ℤ[ζ]/((ζ - 1)ⁿ)`, at every root of unity `ζ` of odd prime
power order.  The relation `WRT.IsOhtsukiSeries` is this property, and it singles out one series.

Ohtsuki's own definition is by congruences at large primes, for a series with rational
coefficients; on integral homology spheres it gives the same series.

## Main results

* `ComparisonTheorems.OhtsukiSeries.isOhtsukiSeries_iff_evalOhtsuki_eq`: formula (12.4).
* `ComparisonTheorems.OhtsukiSeries.existsUnique_isOhtsukiSeries`: there is exactly one such series.
* `ComparisonTheorems.OhtsukiSeries.isRationalOhtsukiSeries_iff_exists`: Ohtsuki's own definition.
-/

open WRT
open scoped Manifold ContDiff

universe u

namespace ComparisonTheorems.OhtsukiSeries

/-- A fourth root of `ζ` whose order is four times that of `ζ`, and its negative, are primitive
roots of unity of that order with fourth power `ζ`. -/
theorem neg_pow_four_eq_and_isPrimitiveRoot {ζ a : ℂˣ} (hζ : IsOfFinOrder ζ) (ha : a ^ 4 = ζ)
    (hord : orderOf a = 4 * orderOf ζ) :
    ((-a : ℂˣ) : ℂ) ^ 4 = ζ ∧ IsPrimitiveRoot ((-a : ℂˣ) : ℂ) (4 * orderOf (ζ : ℂ)) := by
  refine ⟨by rw [Units.val_neg, Even.neg_pow (by decide), ← ha, Units.val_pow_eq_pow_val], ?_⟩
  rw [Units.val_neg, orderOf_units]
  exact isPrimitiveRoot_neg_of_four_mul (orderOf_pos_iff.2 hζ).ne'
    (IsPrimitiveRoot.coe_units_iff.2 (hord ▸ IsPrimitiveRoot.orderOf a))

section HomologySphere

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
include hM

/-- The invariant of an integral homology sphere at a root of unity `ζ` is a number `τ_ζ(M)` in
`ℤ[ζ]`, the same for every fourth root `a` of `ζ` of order `4 ord(ζ)`. -/
theorem exists_forall_isValue_neg_iff (ζ : CommGroup.torsion ℂˣ) :
    ∃ t : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}, ∀ a : ℂˣ, a ^ 4 = ζ →
      orderOf a = 4 * orderOf (ζ : ℂˣ) →
        ∀ s : ℂ, IsValue (orderOf (ζ : ℂˣ)) (-a) M o s ↔ s = t := by
  obtain ⟨J, hJ, -⟩ := exists_habiroRing_forall_isValue_iff_eq_eval_proved M o hM
  have hfin : IsOfFinOrder ((ζ : ℂˣ) : ℂ) := Units.isOfFinOrder_val.2 ζ.2
  refine ⟨⟨_, HabiroRingB.eval_mem_adjoin hfin J⟩, fun a ha hord s => ?_⟩
  obtain ⟨h4, hprim⟩ := neg_pow_four_eq_and_isPrimitiveRoot ζ.2 ha hord
  rw [← hJ _ hfin (-a) h4 hprim, orderOf_units]

/-- **Formula (12.4) of Habiro's paper.**  A series `x` in `ℤ[[q - 1]]` is an Ohtsuki series of the
integral homology sphere `M` exactly when, at every root of unity `ζ` of odd prime power order,
`ev_ζ(x) = τ_ζ(M)` in `lim ℤ[ζ]/((ζ - 1)ⁿ)`.  Here `τ_ζ(M)` is the number `t` in `ℤ[ζ]` that is the
one value of the invariant at `ζ`, for every fourth root `a = ζ^{1/4}` of order `4 ord(ζ)`; the
Kauffman variable is `-a`. -/
theorem isOhtsukiSeries_iff_evalOhtsuki_eq (x : PowerSeries ℤ) :
    IsOhtsukiSeries M o x ↔
      ∀ ζ : CommGroup.torsion ℂˣ, IsPrimePow (orderOf (ζ : ℂˣ)) → Odd (orderOf (ζ : ℂˣ)) →
        ∃ t : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
          (∀ a : ℂˣ, a ^ 4 = ζ → orderOf a = 4 * orderOf (ζ : ℂˣ) →
            ∀ s : ℂ, IsValue (orderOf (ζ : ℂˣ)) (-a) M o s ↔ s = t) ∧
          HabiroRing.evalOhtsuki ζ x = AdicCompletion.of _ _ t := by
  constructor
  · intro h ζ hpow hodd
    obtain ⟨t, ht⟩ := exists_forall_isValue_neg_iff M o hM ζ
    refine ⟨t, ht, (evalAdic_eq_of_iff x t).2 ?_⟩
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).1 hpow
    obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq (Units.isOfFinOrder_val.2 ζ.2)
    have hodd' : Odd p := (Nat.odd_pow_iff hk.ne').1 (hpk ▸ hodd)
    rw [orderOf_units, ← hpk] at hprim
    obtain ⟨s, hs, hx⟩ := h.2 p k A hp hodd' hk.ne' hprim
    have hneg := isPrimitiveRoot_neg_of_four_mul (pow_ne_zero k hp.ne_zero) hprim
    rw [hpk, ← neg_neg A] at hs
    rw [← (ht (-A) _ _ s).1 hs, ← hA]
    · exact hx
    · exact Units.ext (by simp [Even.neg_pow (by decide : Even 4), hA])
    · rw [← orderOf_units, Units.val_neg, ← hneg.eq_orderOf, hpk]
  · intro h
    refine ⟨hM, fun p e A hp hodd he hA => ?_⟩
    have hpe : 0 < p ^ e := pow_pos hp.pos e
    have h4 : orderOf (A ^ 4) = p ^ e := by
      rw [← orderOf_units, Units.val_pow_eq_pow_val]
      exact (hA.pow (by omega) rfl).eq_orderOf.symm
    obtain ⟨ζ, hζ⟩ : ∃ ζ : CommGroup.torsion ℂˣ, (ζ : ℂˣ) = A ^ 4 :=
      ⟨⟨A ^ 4, orderOf_pos_iff.1 (h4.symm ▸ hpe)⟩, rfl⟩
    rw [← hζ] at h4
    obtain ⟨t, ht, hx⟩ := h ζ (h4.symm ▸ hp.isPrimePow.pow he) (h4.symm ▸ hodd.pow)
    have hneg := isPrimitiveRoot_neg_of_four_mul (pow_ne_zero e hp.ne_zero) hA
    have hval := (ht (-A) (by rw [hζ, Even.neg_pow (by decide)])
      (by rw [h4, ← orderOf_units, Units.val_neg, ← hneg.eq_orderOf]) t).2 rfl
    rw [neg_neg, h4] at hval
    refine ⟨t, hval, ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← hζ]
    exact (evalAdic_eq_of_iff x t).1 hx

/-- An integral homology sphere has exactly one Ohtsuki series. -/
theorem existsUnique_isOhtsukiSeries : ∃! x : PowerSeries ℤ, IsOhtsukiSeries M o x := by
  obtain ⟨⟨J, hJ⟩, ⟨x, hx⟩, h⟩ := map_eq_map_taylor_of_isOhtsukiSeries_proved M o hM
  exact ⟨x, hx, fun y hy => PowerSeries.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
    ((h J y hJ hy).trans (h J x hJ hx).symm)⟩

end HomologySphere

/-- **Ohtsuki's own definition.**  On an integral homology sphere the series with rational
coefficients that has Ohtsuki's congruences at the large primes is the Ohtsuki series of
`WRT.IsOhtsukiSeries`, read with rational coefficients. -/
theorem isRationalOhtsukiSeries_iff_exists (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (y : PowerSeries ℚ) :
    IsRationalOhtsukiSeries M.carrier M.orientation y ↔
      ∃ x : PowerSeries ℤ, IsOhtsukiSeries M.carrier M.orientation x ∧
        x.map (Int.castRingHom ℚ) = y := by
  have hs := SharedLemmasB.isOhtsukiSeries_ohtsukiSeries M.carrier M.orientation hM
  rw [SharedLemmasB.isRationalOhtsukiSeries_iff_eq M hM]
  refine ⟨fun h => ⟨_, hs, h.symm⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  rw [(existsUnique_isOhtsukiSeries M.carrier M.orientation hM).unique hx hs]

end ComparisonTheorems.OhtsukiSeries
