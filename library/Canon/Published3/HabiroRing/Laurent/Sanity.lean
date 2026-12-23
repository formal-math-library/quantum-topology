import Canon.Published3.HabiroRing.CyclotomicCompletion.Sanity
import Canon.Published3.HabiroRing.Laurent
import Mathlib.Data.Finsupp.Encodable

/-!
# Tests for the canonical map from Laurent polynomials to the Habiro ring

The map sends the indeterminate to `q` and its inverse to the series `∑ₙ qⁿ (q)_n`.  It is the only
extension of the canonical map from polynomials, it is injective and not surjective, and for integer
coefficients its composition with the evaluation at a root of unity `ζ` is the evaluation of Laurent
polynomials at `ζ`.
-/

namespace Published3.CyclotomicCompletion

open Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The image of a polynomial in `q` is its canonical image in the completion. -/
theorem ofLaurent_toLaurent (f : R[X]) :
    ofLaurent R (toLaurent f) = toCyclotomicCompletion R f :=
  (LaurentPolynomial.eval₂_toLaurent _ _ f).trans (eval₂_q f)

/-- The indeterminate is sent to the element `q` of the completion. -/
theorem ofLaurent_T_one : ofLaurent R (T 1) = q R := by
  rw [← toLaurent_X, ofLaurent_toLaurent, q]

/-- The inverse of the indeterminate is sent to the series `∑ₙ qⁿ (q)_n`. -/
theorem ofLaurent_T_neg_one : ofLaurent R (T (-1)) = series fun n => X ^ n := by
  have h : q R * ofLaurent R (T (-1)) = 1 := by
    rw [← ofLaurent_T_one, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  calc ofLaurent R (T (-1))
      = series (fun n => X ^ n) * (q R * ofLaurent R (T (-1))) := by
        rw [← mul_assoc, mul_comm (series _), q_mul_series_X_pow, one_mul]
    _ = series fun n => X ^ n := by rw [h, mul_one]

/-- There is exactly one ring homomorphism from Laurent polynomials to the completion that extends
the canonical map from polynomials. -/
theorem existsUnique_comp_toLaurent :
    ∃! φ : R[T;T⁻¹] →+* CyclotomicCompletion R,
      φ.comp (toLaurent : R[X] →+* R[T;T⁻¹]) = toCyclotomicCompletion R := by
  refine ⟨ofLaurent R, RingHom.ext ofLaurent_toLaurent, fun φ hφ => ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers (X : R[X])) (RingHom.ext fun f => ?_)
  exact (RingHom.congr_fun hφ f).trans (ofLaurent_toLaurent f).symm

/-- Different Laurent polynomials have different images. -/
theorem ofLaurent_injective : Function.Injective (ofLaurent R) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have h : toCyclotomicCompletion R p = 0 := by
    rw [← ofLaurent_toLaurent, hp, map_mul, hf, zero_mul]
  have h0 : p = 0 := by
    have h1 : p ∈ ⨅ n, qPochhammerIdeal R n := (Submodule.mem_iInf _).mpr fun n =>
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (proj R n) h)
    rwa [iInf_qPochhammerIdeal, Submodule.mem_bot] at h1
  have h2 : f * T n * T (-n) = 0 := by rw [← hp, h0, map_zero, zero_mul]
  rwa [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] at h2

open scoped Classical in
/-- The Habiro ring is uncountable, so it has elements that are not Laurent polynomials. -/
theorem not_surjective_ofLaurent : ¬ Function.Surjective (ofLaurent ℤ) := fun h => by
  have h1 : Function.Injective fun s : Set ℕ => series (R := ℤ) fun n => if n ∈ s then 1 else 0 := by
    intro s t hst
    have hd (s : Set ℕ) (n : ℕ) : (if n ∈ s then 1 else 0 : ℤ[X]).natDegree ≤ n := by
      split_ifs <;> simp
    have h2 := (existsUnique_series_eq _).unique ⟨hd s, hst⟩ ⟨hd t, rfl⟩
    ext n
    have h3 := congrFun h2 n
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp [hs, ht] at h3 ⊢
  have h4 : Countable ℤ[T;T⁻¹] := AddMonoidAlgebra.coeff_injective.countable
  have h5 := h.countable
  obtain ⟨g, hg⟩ := h1.countable.exists_injective_nat
  exact Function.cantor_injective g hg

/-- The value of the image of a Laurent polynomial at a root of unity is the value of the Laurent
polynomial there. -/
theorem evalRootOfUnity_ofLaurent (ζ : CommGroup.torsion ℂˣ) (f : ℤ[T;T⁻¹]) :
    (HabiroRing.evalRootOfUnity ζ (ofLaurent ℤ f) : ℂ) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (ζ : ℂˣ) f := by
  refine RingHom.congr_fun (f := (Subalgebra.val _).toRingHom.comp
    ((HabiroRing.evalRootOfUnity ζ).comp (ofLaurent ℤ))) ?_ f
  refine IsLocalization.ringHom_ext (Submonoid.powers (X : ℤ[X])) (Polynomial.ringHom_ext' ?_ ?_)
  · exact RingHom.ext_int _ _
  · change (HabiroRing.evalRootOfUnity ζ (ofLaurent ℤ (toLaurent X)) : ℂ) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (ζ : ℂˣ) (toLaurent X)
    rw [ofLaurent_toLaurent, LaurentPolynomial.eval₂_toLaurent, eval₂_X]
    exact congrArg Subtype.val (aeval_X (R := ℤ)
      (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
        Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}))

end Published3.CyclotomicCompletion
