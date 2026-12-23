import Canon.RingTheory.Ideal.Arithmetic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace IdealArithmeticSanity

open Polynomial

/-- The elements of `I + J` are
exactly the sums `a + b` with `a ∈ I`, `b ∈ J`, and `3ℤ + 5ℤ = ℤ`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 14.
See more: Stevenhagen, Number Rings, §2, Ideals; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652.
See more: shoup-computational-intro, §1.2, unnumbered (definition of I1 + I2).
Catalogue: nt-def-sum-of-ideals. -/
theorem mem_add_iff_and_span_three_add_span_five (A : Type*) [CommRing A] :
    (∀ (I J : Ideal A) (x : A), x ∈ I + J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      Ideal.span {(3 : ℤ)} + Ideal.span {5} = ⊤ := by
  refine ⟨fun I J x => by rw [Ideal.add_eq_sup]; exact Submodule.mem_sup, ?_⟩
  rw [Ideal.add_eq_sup, Ideal.eq_top_iff_one]
  exact Submodule.mem_sup.2 ⟨6, Ideal.mem_span_singleton.2 ⟨2, rfl⟩, -5,
    Ideal.mem_span_singleton.2 ⟨-1, rfl⟩, by norm_num⟩

/-- `(2)(3) = (6)` in `ℤ`; and `(2)(2) = (4)`, which
separates the product from the intersection (`(2) ∩ (2) = (2)`).
Original citation: Milne, Algebraic Number Theory (course notes), p. 10.
See more: Sharifi, Abstract Algebra, Definition 3.8.19; Kopp and Lagarias, Ray class groups and ray
class fields for orders of number fields, arXiv:2212.09177.
Catalogue: nt-def-product-of-ideals. -/
theorem span_two_mul_span_three :
    Ideal.span {(2 : ℤ)} * Ideal.span {3} = Ideal.span {6} ∧
      Ideal.span {(2 : ℤ)} * Ideal.span {2} = Ideal.span {4} := by
  constructor <;> (rw [Ideal.span_singleton_mul_span_singleton]; norm_num)

/-- `(2)` and `(3)` are relatively prime ideals of `ℤ`, and
`(2) + (3) = ℤ`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 19.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), Definition 5.1.1; Sharifi,
Abstract Algebra, Definition 3.8.21; Stevenhagen, Number Rings.
Catalogue: nt-def-comaximal-ideals. -/
theorem isCoprime_span_two_span_three :
    IsCoprime (Ideal.span {(2 : ℤ)}) (Ideal.span {3}) ∧
      Ideal.span {(2 : ℤ)} + Ideal.span {3} = ⊤ := by
  have h : IsCoprime (Ideal.span {(2 : ℤ)}) (Ideal.span {3}) :=
    (Ideal.isCoprime_span_singleton_iff 2 3).2 ⟨-1, 1, by norm_num⟩
  exact ⟨h, Ideal.add_eq_sup.trans h.sup_eq⟩

/-- `A ⧸ a` is an integral domain iff `a` is prime; `{0}` is a
prime ideal of `ℤ`; `(4)` is not prime in `ℤ`, since `2 · 2 ∈ (4)` but `2 ∉ (4)`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 15.
See more: Stacks Project, Tag 00AR, items (37), (38).
See more: shoup-computational-intro, Exercise 7.38, unnumbered (definition of prime ideal).
Catalogue: nt-def-prime-ideal. -/
theorem isPrime_test (A : Type*) [CommRing A] :
    (∀ a : Ideal A, IsDomain (A ⧸ a) ↔ a.IsPrime) ∧ (⊥ : Ideal ℤ).IsPrime ∧
      ¬ (Ideal.span {(4 : ℤ)}).IsPrime := by
  refine ⟨fun a => Ideal.Quotient.isDomain_iff_prime a, Ideal.isPrime_bot, fun h => ?_⟩
  have h22 : (2 : ℤ) * 2 ∈ Ideal.span {(4 : ℤ)} := Ideal.mem_span_singleton.2 (by norm_num)
  have h2 : (2 : ℤ) ∉ Ideal.span {(4 : ℤ)} := fun h2 => by
    have := Ideal.mem_span_singleton.1 h2
    norm_num at this
  exact h2 ((h.mem_or_mem h22).elim id id)

/-- Test of the duplicate `nt-def-prime-ideal-2`, for `p ≠ 0`: for a natural number `p ≠ 0`,
the ideal `(p)` of `ℤ` is prime exactly when `p` is a prime number.
Original citation: Milne, Algebraic Number Theory (course notes), p. 9.
See more: Sharifi, Abstract Algebra, Examples 3.10.13(b).
Catalogue: nt-def-prime-ideal. -/
theorem span_natCast_isPrime_iff (p : ℕ) (hp : p ≠ 0) :
    (Ideal.span {(p : ℤ)}).IsPrime ↔ p.Prime := by
  rw [Ideal.span_singleton_prime (by exact_mod_cast hp)]
  exact Nat.prime_iff_prime_int.symm

/-- `A ⧸ a` is a field iff `a` is maximal; for a prime `p`,
`pℤ` is maximal in `ℤ` and `(X, p)` is maximal in `ℤ[X]`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 15.
See more: Stacks Project, Tag 00AR, items (37), (38).
See more: shoup-computational-intro, Exercise 7.38, unnumbered (definition of maximal ideal).
Catalogue: nt-def-maximal-ideal. -/
theorem isMaximal_test (A : Type*) [CommRing A] (p : ℕ) (hp : p.Prime) :
    (∀ a : Ideal A, a.IsMaximal ↔ IsField (A ⧸ a)) ∧ (Ideal.span {(p : ℤ)}).IsMaximal ∧
      (Ideal.span {X, C (p : ℤ)} : Ideal ℤ[X]).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Ideal.Quotient.maximal_ideal_iff_isField_quotient, inferInstance, ?_⟩
  let φ : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (Polynomial.evalRingHom 0)
  have hφ : Function.Surjective φ := fun z => ⟨C (z.val : ℤ), by
    simp only [ZMod.natCast_val, eq_intCast, ZMod.intCast_cast, ZMod.ringHom_map_cast, φ]⟩
  have hker : RingHom.ker φ = Ideal.span {X, C (p : ℤ)} := by
    apply le_antisymm
    · intro f hf
      have h0 : ((f.eval 0 : ℤ) : ZMod p) = 0 := by
        simpa only [RingHom.mem_ker, RingHom.coe_comp, Int.coe_castRingHom, coe_evalRingHom,
          Function.comp_apply, φ] using hf
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
      have hf' : f = g * X + C k * C (p : ℤ) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero] at hk
        rw [← C_mul, mul_comm (k : ℤ), ← hk, mul_comm g, ← hg, sub_add_cancel]
      rw [hf']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le]
      rintro f (rfl | rfl) <;>
        simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_comp, Int.coe_castRingHom,
          coe_evalRingHom, Function.comp_apply, eval_X, Int.cast_zero, map_natCast,
          CharP.cast_eq_zero, φ]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hφ

end IdealArithmeticSanity
