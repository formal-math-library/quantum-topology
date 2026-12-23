/-
Tests of Vogel's polynomial.
-/
import Canon.Published3.Jacobi.VogelPolynomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Tests of Vogel's polynomial

* The polynomial is symmetric and homogeneous of degree `15`.
* It vanishes at the parameters of the simple Lie algebras: those of the families `sl`, `so` and
  `sp` and those of the exceptional Lie algebras.
* It does not vanish at the parameters `1`, `2`, `-3` of a Lie superalgebra `D(2,1;α)`.
-/

namespace Published3.VogelPolynomialSanity

open MvPolynomial Published3.Jacobi

variable {R : Type*} [CommRing R]

/-- The value of the polynomial at `(a, b, c)`. -/
theorem eval_vogelPolynomial (a b c : R) : eval ![a, b, c] (vogelPolynomial R) =
    (2 * a + b + c) * (a + 2 * b + c) * (a + b + 2 * c) * ((b + c) * (a + c) * (a + b)) *
      ((a + 2 * b) * (a + 2 * c) * (b + 2 * a) * (b + 2 * c) * (c + 2 * a) * (c + 2 * b)) *
      ((a - 2 * b - 2 * c) * (b - 2 * a - 2 * c) * (c - 2 * a - 2 * b)) := by
  have h : (Finset.univ : Finset (Fin 3)).offDiag = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by
    decide
  rw [vogelPolynomial, h]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, Finset.prod_insert]
  ring

/-- The polynomial is symmetric. -/
theorem isSymmetric_vogelPolynomial : (vogelPolynomial R).IsSymmetric := by
  intro e
  have h1 : ∑ j, (X (e j) : MvPolynomial (Fin 3) R) = ∑ j, X j := Equiv.sum_comp e X
  have h2 : ∏ p ∈ (Finset.univ : Finset (Fin 3)).offDiag,
      (X (e p.1) + 2 * X (e p.2) : MvPolynomial (Fin 3) R) =
      ∏ p ∈ Finset.univ.offDiag, (X p.1 + 2 * X p.2) :=
    Finset.prod_equiv (e.prodCongr e) (fun p => by simp) fun p _ => rfl
  simp only [vogelPolynomial, map_mul, map_prod, map_add, map_sub, map_sum, rename_X, map_ofNat, h1,
    h2]
  rw [Equiv.prod_comp e fun i => ∑ j, X j + X i, Equiv.prod_comp e fun i => ∑ j, X j - X i,
    Equiv.prod_comp e fun i => 3 * X i - 2 * ∑ j, X j]

/-- The polynomial is homogeneous of degree `15`. -/
theorem isHomogeneous_vogelPolynomial : (vogelPolynomial R).IsHomogeneous 15 := by
  have ht : (∑ j : Fin 3, (X j : MvPolynomial (Fin 3) R)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X R i
  have hc : ∀ (n : R) (p : MvPolynomial (Fin 3) R), p.IsHomogeneous 1 →
      (C n * p).IsHomogeneous 1 := fun n p hp => by
    simpa using (isHomogeneous_C (Fin 3) n).mul hp
  have h2 : (2 : MvPolynomial (Fin 3) R) = C 2 := (map_ofNat C 2).symm
  have h3 : (3 : MvPolynomial (Fin 3) R) = C 3 := (map_ofNat C 3).symm
  have key := (((IsHomogeneous.prod Finset.univ (fun i => ∑ j, X j + X i) (fun _ => 1)
    fun i _ => ht.add (isHomogeneous_X R i)).mul
    (IsHomogeneous.prod Finset.univ (fun i => ∑ j, X j - X i) (fun _ => 1)
      fun i _ => ht.sub (isHomogeneous_X R i))).mul
    (IsHomogeneous.prod (Finset.univ : Finset (Fin 3)).offDiag (fun p => X p.1 + C 2 * X p.2)
      (fun _ => 1) fun p _ => (isHomogeneous_X R p.1).add (hc 2 _ (isHomogeneous_X R p.2)))).mul
    (IsHomogeneous.prod Finset.univ (fun i => C 3 * X i - C 2 * ∑ j, X j) (fun _ => 1)
      fun i _ => (hc 3 _ (isHomogeneous_X R i)).sub (hc 2 _ ht))
  rw [← h2, ← h3] at key
  exact key

/-- The polynomial vanishes at the parameters `-2`, `2`, `n` of the Lie algebra `sl(n)`. -/
theorem eval_sl (n : R) : eval ![-2, 2, n] (vogelPolynomial R) = 0 := by
  rw [eval_vogelPolynomial]
  ring

/-- The polynomial vanishes at the parameters `-2`, `4`, `n - 4` of the Lie algebra `so(n)`, and so
at the parameters `-2`, `4`, `-2 n - 4` of `sp(2 n)`. -/
theorem eval_so (n : R) : eval ![-2, 4, n - 4] (vogelPolynomial R) = 0 := by
  rw [eval_vogelPolynomial]
  ring

/-- The polynomial vanishes at the parameters `-2`, `m + 4`, `2 m + 4` of the exceptional Lie
algebras, where `3 m` is `-2`, `3`, `6`, `12` and `24` for `G₂`, `F₄`, `E₆`, `E₇` and `E₈`. -/
theorem eval_exceptional (m : R) : eval ![-2, m + 4, 2 * m + 4] (vogelPolynomial R) = 0 := by
  rw [eval_vogelPolynomial]
  ring

/-- The polynomial does not vanish at the parameters `1`, `2`, `-3`, whose sum is zero and which are
those of a Lie superalgebra `D(2,1;α)`. -/
theorem eval_dTwoOne : eval ![1, 2, -3] (vogelPolynomial ℤ) = -2332800 := by
  rw [eval_vogelPolynomial]
  norm_num

end Published3.VogelPolynomialSanity
