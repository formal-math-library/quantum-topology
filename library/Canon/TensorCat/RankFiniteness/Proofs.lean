/-
Proofs of rank-finiteness for modular categories and for braided fusion categories.
-/
import Canon.TensorCat.RankFiniteness.Statements
import Canon.Lemmas.SUnitEquation.UnitEquation
import Canon.Lemmas.TensorCat.RankFiniteness.Assembly
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedAssemblyField
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedBound

/-!
# Rank-finiteness: the proofs

The theorem of Bruillard, Ng, Rowell and Wang that Wang had conjectured: for each rank there
are, up to ribbon equivalence, only finitely many modular categories over the complex numbers.
The categorical part of the proof is
`TensorCat.exists_bound_isRibbonEquivalent_of_finite_unitEquation`; the arithmetic part is
Evertse's finiteness theorem for the unit equation, in the form
`SUnitEquation.finite_sum_eq_one_of_mem_adjoin`.

The theorem of Jones, Morrison, Nikshych and Rowell: for each rank there are, up to braided
equivalence, only finitely many braided fusion categories over an algebraically closed field of
characteristic zero.  The Frobenius–Perron dimension of a braided fusion category is bounded in
terms of its rank (`TensorCat.exists_FPdimCat_le_of_rank_braided`), and a bound of the dimension
leaves finitely many categories
(`TensorCat.exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Rank-finiteness for modular categories** (conjectured by Wang; Rowell–Wang 6.8).  For a
positive integer `n` some bound `N` exists such that whenever `N + 1` modular categories
over `ℂ` are given, each with twist `θ i` and with exactly `n` isomorphism classes of simple
objects, two of them are ribbon equivalent.

Route: the proof of Bruillard, Ng, Rowell and Wang, which the source sums up as Theorems 6.4 and 6.5
combined with a result of analytic number theory. Theorem 6.5, the Cauchy theorem, is
`TensorCat.IsModular.exists_isIntegral_pow_div_premodularDim`: the global dimension divides a power
of any number that kills the twists. The result of analytic number theory is Evertse's theorem that
the unit equation `x_1 + ⋯ + x_n = 1` has finitely many solutions without vanishing subsum in the
`S`-units of a number field, `SUnitEquation.finite_sum_eq_one`; it is applied as
`SUnitEquation.finite_sum_eq_one_of_mem_adjoin` to the numbers `d_a² / D²`
(`ModularData.IsPremodularData.unitEquation`), which bounds the Frobenius–Perron dimension, one of
the numbers `D² / d_a²` (`ModularData.IsPremodularData.exists_sum_sq_eq_div`,
`TensorCat.IsModular.FPdimCat_le_of_finite_unitEquation`). Ocneanu rigidity then leaves finitely
many fusion categories (`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`), each with finitely
many braidings (`TensorCat.finite_braidedCategory_and_card_le`) and twists
(`TensorCat.finite_setOf_isTwist_and_ncard_le`); all is assembled in
`TensorCat.exists_bound_isRibbonEquivalent_of_finite_unitEquation`. Departure: Theorem 6.4 on the
Galois group of the modular data, which the published proof uses to bound the primes dividing the
order of the T-matrix, is not used; instead the order of the T-matrix itself is bounded in terms of
the rank, `TensorCat.IsModular.twistScalar_pow_factorial`, from the congruence property of the
kernel of the modular representation (the source's Theorem 6.3), so that one cyclotomic field and
one set of places serve all categories of rank `n`. -/
theorem rank_finiteness_modular_proved (n : ℕ) (_hn : 0 < n) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear ℂ (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
      (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i)),
      (∀ i, IsModular ℂ (θ i)) → (∀ i, rank (D i) = n) →
      ∃ i j, i ≠ j ∧ IsRibbonEquivalent ℂ (θ i) (θ j) :=
  exists_bound_isRibbonEquivalent_of_finite_unitEquation n
    (SUnitEquation.finite_sum_eq_one_of_mem_adjoin _ (Nat.factorial_pos _) n)

/-- **Rank-finiteness for braided fusion categories** (Jones–Morrison–Nikshych–Rowell 4.6).
Let `k` be algebraically closed with `CharZero k` and let `r` be a positive integer.  Some bound
`N` exists such that whenever `N + 1` braided fusion categories over `k` are given, each with
exactly `r` isomorphism classes of simple objects, two of them are braided equivalent.

Route: the Frobenius–Perron dimension of a braided fusion category is bounded in terms of its rank,
`TensorCat.exists_FPdimCat_le_of_rank_braided`; then Ocneanu rigidity leaves finitely many fusion
categories (`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`), each with finitely many
braidings (`TensorCat.finite_braidedCategory_and_card_le`); this is
`TensorCat.exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le`. Of the results that the
published proof cites, the theorem of Bruillard, Ng, Rowell and Wang is used as the bound of the
dimension of a modular category by its rank, `TensorCat.exists_FPdimCat_le_of_rank_modular`, and the
sphericalization of Proposition 4.3 is `TensorCat.SphericalCover.isPremodular_pivotalTwist`, of
twice the rank (`TensorCat.SphericalCover.rank_eq_two_mul`) and twice the dimension
(`TensorCat.SphericalCover.FPdimCat_eq_two_mul`). As in Propositions 4.3 and 4.4 the pre-modular
category is then compared with its Drinfeld centre, which is modular
(`TensorCat.DrinfeldCenter.isModular_pivotalTwist`) of dimension the square
(`TensorCat.DrinfeldCenter.FPdimCat_eq_sq`). Departure: the published proof writes the category as
an equivariantization `D^G` of a non-degenerate or slightly degenerate category by Deligne's theorem
on the maximal Tannakian subcategory of the symmetric centre, bounds the rank of `D` (Lemma 4.2),
and counts the choices of `D` (Propositions 4.3 and 4.4, which the proof calls Lemmas 4.3 and 4.4
and which rest on Corollary 4.1 and Lemma 4.2), of `G` (Landau's theorem) and of the actions of `G`
on `D` (cited from Etingof, Nikshych and Ostrik). None of these is used. Instead the rank of the
centre is bounded for an arbitrary symmetric centre `C'`, `TensorCat.rank_drinfeldCenter_le`: it is
at most `(rank C)² FPdim(C')²`, by the bound for a fusion subcategory and its centralizer
(`TensorCat.IsModular.rank_le_of_centralizer_eq`), which rests on Müger's double centralizer theorem
(`TensorCat.centralizer_centralizer_eq_of_isModular`), applied to the two copies of the category in
its centre; and `FPdim(C')` is bounded in terms of the rank
(`TensorCat.exists_finsum_mugerCenter_le`) because the dimension of a symmetric fusion category is
an integer, `TensorCat.exists_int_FPdimCat_eq_of_symmetric`, proved from the cyclic permutations of
the tensor powers (`TensorCat.exists_ribbonScalarDim_pow_add_eq`) without Deligne's theorem, and a
fusion category of integral dimension has its dimension bounded by its rank
(`TensorCat.exists_FPdimCat_le_of_rank`, which for the representations of a group is Landau's
theorem). -/
theorem rank_finiteness_braided_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (r : ℕ) (_hr : 0 < r) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = r) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent k (D i) (D j) := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_braided.{w, v, u} k r
  exact exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le k r L hL

end TensorCat
