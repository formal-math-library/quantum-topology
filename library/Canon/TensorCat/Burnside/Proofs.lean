import Canon.TensorCat.Burnside.Statements
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.TensorCat.FPdimCatEquivalence

/-!
# Burnside's theorem for fusion categories: proofs

Proofs of the statements of `Canon.TensorCat.Burnside.Statements`: a fusion category of
Frobenius–Perron dimension `p ^ r * q ^ s` over an algebraically closed field of characteristic
zero is solvable, and hence weakly group-theoretical.

The proof is an induction on `r + s` in which categorical Morita equivalence is carried by
algebras: a fusion category has a solvable algebra (`TensorCat.HasSolvableAlgebra`) when the
bimodules over some special Frobenius algebra of it form a cyclically nilpotent fusion
category.  Such an algebra exists for every category of dimension `p ^ r * q ^ s`
(`TensorCat.hasSolvableAlgebra_of_FPdimCat_eq`), and the bimodules over a separable algebra are
the dual category with respect to its right modules
(`TensorCat.isSolvable_of_hasSolvableAlgebra`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Burnside's theorem for fusion categories.** Over an algebraically closed field `k` of
characteristic zero, a fusion category `C` with `FPdim(C) = p ^ r * q ^ s`, for primes `p`,
`q` and natural numbers `r`, `s`, is solvable.

Route: Induction on `r + s` as in the published proof, with categorical Morita equivalence carried
by special Frobenius algebras: `TensorCat.hasSolvableAlgebra_of_FPdimCat_eq` gives an algebra whose
bimodules form a cyclically nilpotent fusion category (`TensorCat.HasSolvableAlgebra`), for a model
of the category in the universes of its bimodules
(`TensorCat.exists_small_isFusion_isTensorEquivalent`,
`TensorCat.FPdimCat_eq_of_isTensorEquivalent`), and `TensorCat.isSolvable_of_hasSolvableAlgebra`
gives the module category of the definition: the bimodules are the dual category with respect to the
right modules (`TensorCat.BimodCatB.exists_isExactModuleCategory`), with small models
(`TensorCat.exists_small_isExactModuleCategory`). The reduction to integral categories: a category
that is not integral is graded by a group with two elements,
`TensorCat.exists_grading_card_two_of_not_isIntegral`; for Proposition 9.8.4 and Lemma 9.8.3
(extensions) `TensorCat.HasSolvableAlgebra.of_grading`, whose proof is that of Lemma 9.8.3 (the
algebra of the trivial component, seen in the category), with
`TensorCat.Grading.card_mul_FPdimCat_component_one`, `TensorCat.isIntegral_FPdimCat` and
`TensorCat.exists_prime_pow_mul_prime_pow_of_prime_mul_eq` for the dimension of the trivial
component. The Tannakian subcategory `Rep(G)` of the centre with `G` cyclic of prime order is an
invertible object of prime order of the centre whose braiding with itself is the identity,
`TensorCat.DrinfeldCenter.exists_isInvertible_prime_order_braiding_eq_id`. Departure: none of the
citations of that part of the published proof is used; Proposition 9.15.7, Theorem 8.21.4(i),
Proposition 9.15.4(ii), Lemma 9.15.8, and Deligne's theorem and Burnside's theorem for finite groups
behind them, are replaced by Burnside's theorem for the fusion subcategories of a pre-modular
category (`TensorCat.IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed`, applied in the
spherical cover of the centre) and a numerical theorem on ribbon data with trivial Müger centre
(`ModularData.IsRibbonData.exists_ne_one_natDim_eq_one_twist_eq_one`); a pointed centre is treated
by `TensorCat.DrinfeldCenter.exists_boson_of_isPointed`. The dichotomy for the forgetful functor: if
the object lies over the unit object the category is graded,
`TensorCat.exists_grading_of_forget_iso_unit`, for Theorem 9.13.1. Otherwise, departure from Theorem
8.23.3: no equivariantization is formed; the sum of the powers of the underlying object is a
separable connected algebra whose bimodules carry a twist
(`TensorCat.BimodCatB.exists_twist_of_boson`), hence a faithful grading by a group of prime order
(`TensorCat.exists_grading_of_twist`), and have the dimension of the category
(`TensorCat.BimodCatB.FPdimCat_eq`), together `TensorCat.BimodCatB.exists_grading_of_boson`;
`TensorCat.HasSolvableAlgebra.of_bimodCat` (an algebra of the bimodules is an algebra of the
category) returns to the category. -/
theorem isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow_proved
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s) :
    IsSolvable k C := by
  obtain ⟨C', _, _, _, _, hC', e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v} k C
  have h' : FPdimCat k C' = (p : ℝ) ^ r * (q : ℝ) ^ s :=
    (FPdimCat_eq_of_isTensorEquivalent k e).trans h
  exact isSolvable_of_hasSolvableAlgebra k C C' e.symm
    (hasSolvableAlgebra_of_FPdimCat_eq k (r + s) C' p q r s hp hq rfl h')

set_option linter.unusedVariables false in
/-- Over an algebraically closed field `k` of characteristic zero, a weakly integral fusion
category `C` whose Frobenius–Perron dimension has at most two prime divisors, that is
`FPdim(C) = p ^ a * q ^ b` for primes `p`, `q` and natural numbers `a`, `b`, is weakly
group-theoretical.

Route: As in the source, from Theorem 9.15.9, here
`TensorCat.isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow_proved`: the category is solvable, its
dual category with respect to the module category is cyclically nilpotent, and a cyclically
nilpotent fusion category is nilpotent (`TensorCat.IsCyclicallyNilpotent.isNilpotent`). The
hypothesis that the category is weakly integral is not used: it follows from the dimension. -/
theorem isWeaklyGroupTheoretical_of_isWeaklyIntegral_of_FPdimCat_eq_proved
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (hC : IsWeaklyIntegral k C) (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    IsWeaklyGroupTheoretical k C := by
  obtain ⟨hF, D, _, _, _, _, hD, hN, hM⟩ :=
    isSolvable_of_FPdimCat_eq_prime_pow_mul_prime_pow_proved k C p q a b hp hq h
  exact ⟨hF, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    IsCyclicallyNilpotent.isNilpotent k hN, hM⟩

end TensorCat
