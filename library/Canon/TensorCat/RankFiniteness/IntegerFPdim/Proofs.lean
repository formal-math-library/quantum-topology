import Canon.TensorCat.RankFiniteness.IntegerFPdim.Statements
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.Lemmas.QuasiHopf.Finiteness

/-!
# Proof of finiteness for integer Frobenius–Perron dimension

Finitely many fusion categories of a given rank have integer Frobenius–Perron dimension, and
finitely many semisimple quasi-Hopf algebras have a given number of matrix blocks, up to twist
equivalence.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u x

/-- Finiteness of the fusion categories of rank `N` with integer Frobenius–Perron dimension,
and of the semisimple quasi-Hopf algebras with `N` matrix blocks up to twist equivalence.

Route: Etingof–Nikshych–Ostrik, *On fusion categories*, Proposition 8.38. The published proof
bounds the dimension by the rank and then counts. For the bound it makes the category spherical
by pseudo-unitarity (ENO Proposition 8.24), uses that the Drinfeld centre is modular with the
square of the dimension, writes the class equation `FPdim C = ∑ [F Z : 1] dim Z` over the simple
objects `Z` of the centre lying over the unit (ENO Proposition 5.4), in which `FPdim C / dim Z`
are integers (Etingof–Gelaki: the squared dimension of a simple object of a modular category
divides its dimension; ENO Proposition 8.27), and concludes by Landau's bound for sums of unit
fractions equal to `1`. Here the bound is `TensorCat.exists_FPdimCat_le_of_rank`, from
`TensorCat.natCast_FPdimCat_le_of_isSpherical` and `ModularData.natCast_le_of_classEquation`:
the centre is modular by `TensorCat.DrinfeldCenter.isModular_pivotalTwist`; the class equation
is `CenterInduction.sum_forgetMult_mul_forgetMult'` in the forms
`ModularData.sum_mul_pushforward_eq` and `ModularData.sum_pushforward_sq`; the divisibility is
`ModularData.isIntegral_sum_dim_sq_div_sq`; ENO Proposition 8.27 is
`ModularData.exists_natCast_eq_of_fusionCoeff_dual_ne_zero`; Landau's bound is
`Nat.exists_bound_of_sum_div_eq_one`. Departure: the spherical structure does not come from ENO
Proposition 8.24 for the category itself but from its spherical cover, which doubles the rank
and the dimension (`TensorCat.SphericalCover.isFusion`,
`TensorCat.SphericalCover.rank_eq_two_mul`, `TensorCat.SphericalCover.FPdimCat_eq_two_mul`), and
pseudo-unitarity is proved for the centre of the cover only
(`ModularData.IsCenterData.sq_eq_ofReal_sq_complex`). For the count the published proof says
that a bounded dimension leaves finitely many fusion rings, each with finitely many
categorifications by Ocneanu rigidity (ENO Theorem 2.28). Here the fusion multiplicities are at
most the dimension (`TensorCat.FrobeniusPerron.fusionCoeff_le_FPdimCat`), so the fusion rules,
read in a labelling of the simple classes by `Fin N`, form one of finitely many tables
(`TensorCat.Ocneanu.exists_hasFusionTable`); Ocneanu rigidity enters as
`TensorCat.Ocneanu.exists_finset_constraint`, finitely many associativity constraints on a fixed
tensor product, with `TensorCat.Ocneanu.exists_constraint_of_simpleClass_equiv` to carry a
category with the same table to that tensor product; the pigeonhole principle gives
`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le` and
`TensorCat.exists_bound_fusion_of_rank_of_integer_FPdimCat`. Departure: finiteness is proved in
the form of a bound, over tables instead of fusion rings. The quasi-Hopf half, which the
published proof states as a special case without argument, is
`Hopf.QuasiBialgebra.exists_bound_isTwistEquivalent`, applied to the first half for the
categories of representations: the representations of a quasi-bialgebra form a monoidal
category, rigid when there is an antipode (`Hopf.QuasiBialgebra.Rep.nonempty_rigidCategory`), a
fusion category of rank `N` for a product of `N` matrix algebras
(`Hopf.QuasiBialgebra.Rep.isFusion`, `Hopf.QuasiBialgebra.Rep.rank_eq`), with Frobenius–Perron
dimension the dimension of the algebra (`Hopf.QuasiBialgebra.Rep.exists_int_FPdimCat_eq`); a
tensor equivalence preserves the dimensions of the underlying spaces, so it carries the regular
representation to the regular representation
(`Hopf.QuasiBialgebra.Rep.nonempty_iso_map_regular`), and then its tensor structure, read on the
regular representation, is a twist that makes the two quasi-bialgebras twist equivalent
(`Hopf.QuasiBialgebra.Rep.isTwistEquivalent_of_iso_regular`,
`Hopf.QuasiBialgebra.isTwistEquivalent_of_isTensorEquivalent`). The hypotheses `0 < N` and
semisimplicity are not used: a product of matrix algebras is semisimple. -/
theorem finite_fusion_of_rank_of_integer_FPdimCat_proved (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (N : ℕ) (_hN : 0 < N) :
    (∃ B : ℕ, ∀ (D : Fin (B + 1) → Type u) [∀ i, Category.{v} (D i)]
        [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
        [∀ i, IsFusion k (D i)],
        (∀ i, rank (D i) = N) → (∀ i, ∃ n : ℤ, FPdimCat k (D i) = n) →
        ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j)) ∧
      ∃ B : ℕ, ∀ (H : Fin (B + 1) → Type x) [∀ i, Ring (H i)] [∀ i, Algebra k (H i)]
        (Q : ∀ i, Hopf.QuasiBialgebra k (H i)),
        (∀ i, (Q i).IsQuasiHopf) → (∀ i, IsSemisimpleRing (H i)) →
        (∀ i, Module.Finite k (H i)) →
        (∀ i, ∃ d : Fin N → ℕ, (∀ j, 0 < d j) ∧
          Nonempty (H i ≃ₐ[k] ∀ j, Matrix (Fin (d j)) (Fin (d j)) k)) →
        ∃ i j, i ≠ j ∧ (Q i).IsTwistEquivalent (Q j) :=
  ⟨exists_bound_fusion_of_rank_of_integer_FPdimCat k N,
    Hopf.QuasiBialgebra.exists_bound_isTwistEquivalent k N
      (exists_bound_fusion_of_rank_of_integer_FPdimCat k N)⟩

end TensorCat
