/-
Proofs of the finiteness results for fusion categories over the complex numbers.
-/
import Canon.TensorCat.RankFiniteness.Fusion.Statements
import Canon.TensorCat.RankFiniteness.Proofs
import Canon.TensorCat.GCrossed.Proofs
import Canon.Lemmas.TensorCat.RankFiniteness.RankTwo
import Canon.Lemmas.TensorCat.RankFiniteness.RankThree

/-!
# Finiteness of fusion categories of small rank, and of braided ones of any rank

Proofs of the results of `Canon.TensorCat.RankFiniteness.Fusion.Statements` other than the
conjecture: rank at most two, pivotal categories of rank three, and braided and braided
`G`-crossed categories of any rank.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **Finiteness of fusion categories of rank at most two**, proof of
`TensorCat.rank_finiteness_fusion_of_rank_le_two`.

Route: as in the source, the Drinfeld centre, which is a fusion category
(`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`), is shown to have at most four
classes of simple objects (`TensorCat.DrinfeldCenter.rank_le_four_of_rank_eq_two`).  Departures:
the source finds them as bimodules over Müger's Frobenius algebra; here the induction identity of
the forgetful functor counts them (`CenterInduction.sum_forgetMult_mul_forgetMult'`).  The source
then makes the category braided and modular, as symmetric fusion categories have integral
dimensions, compares its Gauss sums by Vafa's theorem, and settles the two fusion rings that are
left by group cohomology (Moore and Seiberg) and by the pentagon equation.  None of this is used:
rank-finiteness for braided fusion categories (`TensorCat.exists_FPdimCat_le_of_rank_braided`),
applied to the centre, bounds the dimension (`TensorCat.exists_FPdimCat_le_of_rank_center`), and
Ocneanu rigidity (`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`) finishes
(`TensorCat.exists_bound_fusion_of_rank_le_two`). -/
theorem rank_finiteness_fusion_of_rank_le_two_proved (r : ℕ) (hr : r = 1 ∨ r = 2) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion ℂ (C i)],
      (∀ i, rank (C i) = r) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (C i) (C j) := by
  obtain ⟨B, hB⟩ := exists_bound_fusion_of_rank_le_two.{0, v, u} ℂ
  exact ⟨B, fun C _ _ _ _ _ hC => hB C fun i => by rw [hC i]; omega⟩

/-- **Finiteness of pivotal fusion categories of rank three**, proof of
`TensorCat.rank_finiteness_pivotal_rank_three`.

Route: as in the source, the dimension is an integer if some simple object is not self-dual
(`TensorCat.exists_int_FPdimCat_eq_of_rank_three_of_dual_ne`).  Otherwise the pivotal structure is
spherical (`TensorCat.isSpherical_of_forall_dual_eq`), the dimensions are moved to the
Frobenius–Perron dimensions by a Galois automorphism, unless the latter are integers
(`TensorCat.exists_int_FPdimCat_eq_or_le_of_rank_three`), and the twists of the Drinfeld centre
enter through the formula of Ng and Schauenburg for the first two Frobenius–Schur indicators
(`FrobeniusSchur.categoryDim_mul_indicator`).  Departure: the source lists the possible rings by
means of formal codegrees, its pseudo-unitary inequality and case checks with the cyclotomic and the
d-number test, treats near-group rings apart, and quotes the classifications for the five rings that
are left.  Here the two indicator equations together bound the dimension by `24`
(`ModularData.sum_le_twentyfour_of_twist_eqs`), the class equation bounds it when it is an integer
(`TensorCat.exists_FPdimCat_le_of_rank`), and Ocneanu rigidity, in the form
`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`, finishes. -/
theorem rank_finiteness_pivotal_rank_three_proved :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, RightRigidCategory (C i)] [∀ i, IsFusion ℂ (C i)],
      (∀ i, Nonempty (PivotalStructure (C i))) → (∀ i, rank (C i) = 3) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent ℂ (C i) (C j) :=
  exists_bound_fusion_of_rank_three_pivotal.{v, u}

/-- **Rank-finiteness for braided and for braided `G`-crossed fusion categories over `ℂ`**,
proof of `TensorCat.rank_finiteness_braided_and_gCrossed`.

Route: the two parts are `TensorCat.rank_finiteness_braided_proved` and
`TensorCat.rank_finiteness_gCrossed_proved` at the field `ℂ`, whose docstrings give every step.

(a) Of the results that the published proof of Theorem 4.6 cites, rank-finiteness for modular
categories, beneath Proposition 4.3, is used as a bound of the dimension by the rank,
`TensorCat.exists_FPdimCat_le_of_rank_modular`, and so is the sphericalization,
`TensorCat.SphericalCover.isPremodular_pivotalTwist`.  Departure: the braided category is not
written as an equivariantization `D^G`, so that Lemma 4.2, Proposition 4.4, Landau's theorem for `G`
and the finite number of actions of `G` on `D` are not used.  Instead the rank of the Drinfeld
centre is bounded, `TensorCat.rank_drinfeldCenter_le`, and with it the dimension,
`TensorCat.exists_FPdimCat_le_of_rank_braided`; this leaves finitely many categories,
`TensorCat.exists_bound_isBraidedEquivalent_of_forall_FPdimCat_le`.

(b) The published proof deduces Corollary 4.7 from Theorem 4.6, Lemma 4.2 and de-equivariantization,
a theorem of Drinfeld, Gelaki, Nikshych and Ostrik.  Departure: of these only the bound of the
dimension in Theorem 4.6 is used, for the component of the trivial degree,
`TensorCat.BraidedGCrossed.exists_FPdimCat_le`; a fusion category has finitely many braided
`G`-crossed structures up to equivalence, `TensorCat.BraidedGCrossed.exists_bound_isEquivalent`. -/
theorem rank_finiteness_braided_and_gCrossed_proved (n : ℕ) (hn : 0 < n) :
    (∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, BraidedCategory (C i)] [∀ i, IsFusion ℂ (C i)],
      (∀ i, rank (C i) = n) →
      ∃ i j, i ≠ j ∧ IsBraidedEquivalent ℂ (C i) (C j)) ∧
    ∀ (G : Type w) [Group G] [Finite G],
      ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
        [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)]
        [∀ i, IsFusion ℂ (C i)] (S : ∀ i, BraidedGCrossed ℂ G (C i)),
        (∀ i, rank (C i) = n) →
        ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) :=
  ⟨rank_finiteness_braided_proved.{0, v, u} ℂ n hn,
    fun G _ _ => rank_finiteness_gCrossed_proved.{0, w, v, u} ℂ G n hn⟩

end TensorCat
