import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Elements of the Habiro ring as cyclotomic series

Every element is a sum `∑ aₙ (q; q)ₙ` with polynomial coefficients, in more than one way; its
values and its expansion at `q = 1` are computed term by term.
-/

open Polynomial Finset

namespace Canon

namespace HabiroRing

variable {R : Type*} [CommRing R]

/-- Every element of the Habiro ring is a sum `∑ aₙ (q; q)ₙ` with polynomial coefficients. -/
theorem exists_eq_series (f : HabiroRing R) :
    ∃ a : ℕ → R[X], f = series fun i => ofPolynomial (a i) := by
  choose p hp using fun n => Ideal.Quotient.mk_surjective (proj n f)
  have hd : ∀ i, qPochhammer X i ∣ p (i + 1) - p i := fun i => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hp i, ← factor_proj f i.le_succ,
      ← hp (i + 1), Ideal.Quotient.factor_mk]
  choose c hc using hd
  refine ⟨fun i => if i = 0 then p 1 else c i, HabiroRing.ext fun n => ?_⟩
  rw [proj_series, ← hp n]
  induction n with
  | zero => simp [Ideal.Quotient.eq_zero_iff_dvd, qPochhammer]
  | succ n ih =>
    simp only [proj_ofPolynomial, ← map_mul, ← map_sum]
    refine congrArg _ ?_
    clear ih
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      rw [sum_range_succ, ← ih, if_neg n.succ_ne_zero, mul_comm (c _), ← hc]
      ring

/-- A sum with polynomial coefficients is represented modulo `(q; q)ₙ` by its first `n` terms. -/
lemma proj_series_ofPolynomial (a : ℕ → R[X]) (n : ℕ) :
    proj n (series fun i => ofPolynomial (a i)) =
      Ideal.Quotient.mk _ (∑ i ∈ range n, a i * qPochhammer X i) := by
  simp only [proj_series, proj_ofPolynomial, map_sum, map_mul]

/-- Moving `(1 - q) (q; q)₀ = (q; q)₁` from the coefficient of index `1` to that of index `0`
does not change the sum. -/
theorem series_shift (a : ℕ → R[X]) :
    series (fun i => ofPolynomial (a i + if i = 0 then 1 - X else if i = 1 then -1 else 0)) =
      series fun i => ofPolynomial (a i) := by
  refine HabiroRing.ext fun n => ?_
  rw [proj_series_ofPolynomial, proj_series_ofPolynomial, Ideal.Quotient.eq]
  match n with
  | 0 => simp
  | 1 => simp [Ideal.mem_span_singleton, qPochhammer]
  | n + 2 =>
    simp [sum_range_succ', qPochhammer]
    ring_nf
    simp

/-- The expansion at `q = 1` of a sum with polynomial coefficients, up to degree `N`, is that of
the first `N` terms with `q = 1 + X`. -/
theorem coeff_taylorOne_series (a : ℕ → R[X]) {k N : ℕ} (hk : k < N) :
    PowerSeries.coeff k (taylorOne (series fun i => ofPolynomial (a i))) =
      PowerSeries.coeff k (∑ i ∈ range N,
        eval₂ (PowerSeries.C (R := R)) (1 + PowerSeries.X) (a i) *
          qPochhammer (1 + PowerSeries.X) i) := by
  rw [coeff_taylorOne _ hk (proj_series_ofPolynomial a N), ← Polynomial.coeff_coe]
  have h (p : R[X]) : ((taylor 1 p : R[X]) : PowerSeries R) =
      eval₂ (PowerSeries.C (R := R)) (1 + PowerSeries.X) p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial i r => simp [taylor_monomial, add_comm]
  rw [h, eval₂_finsetSum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [eval₂_mul, ← coe_eval₂RingHom, map_qPochhammer, coe_eval₂RingHom, eval₂_X]

/-- The value of a sum with polynomial coefficients at an element of order `r` is that of its
first `r` terms. -/
theorem eval_series {A : Type*} [CommRing A] [Algebra R A] {x : A} (hx : IsOfFinOrder x)
    (a : ℕ → R[X]) :
    eval x hx (series fun i => ofPolynomial (a i)) =
      ∑ i ∈ range (orderOf x), aeval x (a i) * qPochhammer x i := by
  rw [eval_eq_aeval hx _ le_rfl (proj_series_ofPolynomial a _), map_sum]
  simp [map_qPochhammer]

/-- A value of an element of the Habiro ring over `ℤ` at a root of unity `x` lies in `ℤ[x]`. -/
theorem eval_mem_adjoin {A : Type*} [CommRing A] {x : A} (hx : IsOfFinOrder x)
    (f : HabiroRing ℤ) : eval x hx f ∈ Algebra.adjoin ℤ ({x} : Set A) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (orderOf x) f)
  rw [eval_eq_aeval hx f le_rfl hp.symm]
  exact aeval_mem_adjoin_singleton ℤ x

end HabiroRing

end Canon
