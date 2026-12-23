import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.SeriesValue

/-!
# Series identities at roots of unity

An element of the Habiro ring is determined by its value at a series other than `1`. So an
identity between such values of Laurent polynomials in a series `w` and of an element of the ring
in `w ^ N` holds at every root of unity `x`, with `x ^ N` in the element.

## Main results

* `Canon.HabiroRing.seriesValue_mapLaurent_eq_eval₂`: Laurent polynomials are read at the series.
* `Canon.HabiroRing.eval₂_eq_mul_eval_of_seriesValue`: the specialisation.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T C eval₂)

namespace Canon.HabiroRing

/-- A Laurent polynomial in `q` is read as that in the series. -/
theorem seriesValue_mapLaurent_eq_eval₂ {e : (PowerSeries ℂ)ˣ}
    (he : PowerSeries.constantCoeff (e : PowerSeries ℂ) = 1) (g : ℤ[T;T⁻¹]) :
    seriesValue he (mapLaurent g) = eval₂ (Int.castRingHom _) e g := by
  have hu : Units.map ((seriesValue he).toMonoidHom)
      (IsUnit.of_mul_eq_one _ (exists_q_mul_eq_one (R := ℤ)).choose_spec).unit = e := by
    ext1
    simp [seriesValue_q]
  induction g using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, mapLaurent, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, eq_intCast,
      map_intCast, eq_intCast]
    conv_rhs => rw [← hu, ← map_zpow]
    rfl

/-- An identity `P w = M w * f (w ^ N)` of series gives `P x = M x * f (x ^ N)` at a root of
unity. -/
theorem eval₂_eq_mul_eval_of_seriesValue {w : (PowerSeries ℂ)ˣ}
    (hw : PowerSeries.constantCoeff (w : PowerSeries ℂ) = 1) (hw1 : (w : PowerSeries ℂ) ≠ 1)
    {e : PowerSeries ℂ} (he : PowerSeries.constantCoeff e = 1) {N : ℕ}
    (h : e = (w : PowerSeries ℂ) ^ N) (P M : ℤ[T;T⁻¹]) (f : HabiroRing ℤ)
    (heq : eval₂ (Int.castRingHom _) w P = eval₂ (Int.castRingHom _) w M * seriesValue he f)
    {x : ℂˣ} (hx : IsOfFinOrder (x : ℂ)) :
    eval₂ (Int.castRingHom ℂ) x P =
      eval₂ (Int.castRingHom ℂ) x M * eval ((x : ℂ) ^ N) hx.pow f := by
  have key : mapLaurent P = mapLaurent M * expand N f := seriesValue_injective hw hw1 <| by
    rw [map_mul, seriesValue_mapLaurent_eq_eval₂ hw, seriesValue_mapLaurent_eq_eval₂ hw,
      seriesValue_expand hw he h, heq]
  rw [← eval_mapLaurent hx, ← eval_mapLaurent hx, key, map_mul, eval_expand hx]

end Canon.HabiroRing

end
