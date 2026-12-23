/-
Proof of rank-finiteness for braided G-crossed fusion categories.
-/
import Canon.TensorCat.GCrossed.Statements
import Canon.Lemmas.TensorCat.GCrossed.FPdimBound
import Canon.Lemmas.TensorCat.GCrossed.Assembly

/-!
# Rank-finiteness for braided G-crossed fusion categories: the proof

The corollary of Jones, Morrison, Nikshych and Rowell: for a finite group `G` and each rank
there are, up to equivalence, only finitely many braided `G`-crossed fusion categories over an
algebraically closed field `k` with `CharZero k`.  The Frobenius–Perron dimension of such a
category is bounded in terms of `G` and the rank
(`TensorCat.BraidedGCrossed.exists_FPdimCat_le`), and a bound of the dimension leaves finitely
many braided `G`-crossed categories (`TensorCat.exists_bound_isEquivalent_of_FPdimCat_le`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

/-- **Rank-finiteness for braided G-crossed fusion categories**
(Jones–Morrison–Nikshych–Rowell 4.7).  Let `k` be algebraically closed with `CharZero k`, let
`G` be a finite group and `r` a positive integer.  Some bound `N` exists such that whenever
`N + 1` fusion categories over `k` are given, each with a braided `G`-crossed structure and
with exactly `r` isomorphism classes of simple objects, two of them are equivalent as
braided `G`-crossed categories.

Route: the component `C_e` of the trivial degree of a braided `G`-crossed fusion category `C`
is a braided fusion category
(`TensorCat.BraidedGCrossed.nonempty_braidedCategory_component_one`) with at most as many
classes of simple objects as `C`, and `FPdim C ≤ |G| FPdim C_e`
(`TensorCat.Grading.FPdimCat_le_card_mul`); the dimension of a braided fusion category over `k`
is bounded in terms of its rank, which is Theorem 4.6 in the form of a bound
(`TensorCat.exists_FPdimCat_le_of_rank_braided`), so the dimension of `C` is bounded in terms
of `G` and the rank: `TensorCat.BraidedGCrossed.exists_FPdimCat_le`.  Ocneanu rigidity then
leaves finitely many fusion categories
(`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`).  A braided `G`-crossed structure is
carried along a tensor equivalence to an equivalent one
(`TensorCat.BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent`), and a fixed fusion
category carries finitely many of them up to equivalence
(`TensorCat.BraidedGCrossed.exists_bound_isEquivalent`): it has finitely many gradings
(`TensorCat.Grading.finite`); its monoidal autoequivalences form finitely many classes of
monoidal isomorphism (`TensorCat.exists_bound_isMonoidalIso_equivalence`), which is Ocneanu
rigidity for the monoidal structures of the identity functor
(`TensorCat.exists_bound_isMonoidalIso_id`); between two monoidal functors there are finitely
many monoidal isomorphisms (`TensorCat.finite_setOf_isMonoidal_iso`), which leaves finitely
many choices of the isomorphisms `T_g T_h ≅ T_{gh}`; a simple object has finitely many
half-braidings twisted by a monoidal functor (`TensorCat.finite_setOf_isTwistedHalfBraiding`),
which leaves finitely many crossed braidings; and two structures that agree in these data are
equivalent (`TensorCat.BraidedGCrossed.isEquivalent_of_iso`).  All is assembled in
`TensorCat.exists_bound_isEquivalent_of_FPdimCat_le`.  Departure: the published proof deduces
the corollary from Theorem 4.6 and Lemma 4.2 by equivariantization: `C^G` is a braided fusion
category whose rank is bounded in terms of `G` and the rank of `C` (Lemma 4.2), and `C` is
recovered from `C^G` by de-equivariantization, which is determined by one of the finitely many
Tannakian subcategories `Rep(G)` of `C^G` (the theorem of Drinfeld, Gelaki, Nikshych and
Ostrik that the source cites as Theorem 4.4).  Neither Lemma 4.2 nor equivariantization is
used; of Theorem 4.6 only the bound of the dimension is. -/
theorem rank_finiteness_gCrossed_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Type w') [Group G] [Finite G] (r : ℕ) (_hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion k (C i)] (S : ∀ i, BraidedGCrossed k G (C i)),
      (∀ i, rank (C i) = r) →
      ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) := by
  obtain ⟨L, hL⟩ := BraidedGCrossed.exists_FPdimCat_le.{w, w', v, u} k G r
  exact exists_bound_isEquivalent_of_FPdimCat_le k G r L hL

end TensorCat
