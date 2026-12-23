import Canon.Topology.Knot.Braid.Group
import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.PresentedMonoid.Basic

namespace BraidGroup

variable {n : ℕ}

/-- Artin's defining relations (1), (2) of `B_n`, read as relations between positive words in
`σ_1, …, σ_{n-1}` (0-indexed letters: `i : Fin (n - 1)` is the source's `σ_{i+1}`): far
commutativity `σ_i σ_j = σ_j σ_i` for `i + 2 ≤ j`, and the braid relation
`σ_i σ_j σ_i = σ_j σ_i σ_j` for `j = i + 1`. All `n`; there is no relation for `n ≤ 2`. Each
relation is listed once, in one direction, with `i < j`.
Not claimed: `ArtinRelation` is not the equality of positive braids and is not an equivalence
relation; the equality of `B_n^+` is the congruence `conGen ArtinRelation` it generates, which
is symmetric, so the reversed relations hold in `ArtinPositiveMonoid n`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1 (introduction), eqs. (1)–(2), prose and eq. (3).
Catalogue: qt-def-artin-positive-braid-monoid. -/
inductive ArtinRelation : FreeMonoid (Fin (n - 1)) → FreeMonoid (Fin (n - 1)) → Prop
  /-- Far commutativity: `σ_i σ_j = σ_j σ_i` when `i + 2 ≤ j`. -/
  | commute (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      ArtinRelation (.of i * .of j) (.of j * .of i)
  /-- The braid relation: `σ_i σ_j σ_i = σ_j σ_i σ_j` when `j = i + 1`. -/
  | braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      ArtinRelation (.of i * .of j * .of i) (.of j * .of i * .of j)

/-- Garside's positive braid monoid `B_n^+` on the Artin generators: the monoid presented by
the letters `σ_1, …, σ_{n-1}` and Artin's relations (1), (2), whose elements are positive
words in the `σ_i` (the empty word included) modulo those relations; multiplication is
concatenation (composition of braids). The generator `σ_{i+1}` is
`PresentedMonoid.of ArtinRelation i` for `i : Fin (n - 1)`. All `n`: `B_0^+` and `B_1^+` are
trivial and `B_2^+` is the free monoid on `σ_1`. The source (pdf p. 3) defines the positive
braids in a sentence that is silent on the identity braid. As this library reads that sentence,
the images under `ArtinPositiveMonoid.toBraidGroup` of the classes of non-empty words are its
positive braids, and the empty word gives the identity braid. Together they form
`ArtinPositiveMonoid.positiveBraids n`.
The positive braid monoid is also described in González-Meneses, Basic results on braid groups,
pdf p. 27. Garside's embedding is stated in González-Meneses, pdf p. 28. No element `Δ` of
`B_n^+` is declared; Garside's `Δ ∈ B_n` is `BraidGroup.halfTwist n`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1 (introduction), eqs. (1)–(2), prose and eq. (3); the same recipe for their band generators,
§2, pdf p. 7 (positive words modulo positive equivalence), whose
embedding in `B_n` is their Theorem 2.7, pdf p. 13.
Catalogue: qt-def-artin-positive-braid-monoid. -/
abbrev ArtinPositiveMonoid (n : ℕ) : Type := PresentedMonoid (ArtinRelation (n := n))

/-- The natural homomorphism `B_n^+ → B_n`, `σ_i ↦ σ_i`, i.e.
`PresentedMonoid.of ArtinRelation i ↦ BraidGroup.sigma i`, well defined because Artin's
relations hold in `B_n` (they are the braid relations of the Coxeter matrix of type `A_{n-1}`
with entries `2` and `3`). All `n`; for `n ≤ 1` both monoids are trivial.
Not claimed: injectivity.
Garside's embedding is printed in González-Meneses, pdf p. 28.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1 (introduction), eqs. (1)–(2), prose and eq. (3).
Catalogue: qt-def-artin-positive-braid-monoid. -/
def ArtinPositiveMonoid.toBraidGroup : ArtinPositiveMonoid n →* BraidGroup n :=
  PresentedMonoid.lift sigma fun (a b : FreeMonoid (Fin (n - 1))) (h : ArtinRelation a b) => by
    have key (i j : Fin (n - 1)) :
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map sigma).prod =
          ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map sigma).prod := by
      have hw : ∀ w : List (Fin (n - 1)), (w.map (sigma (n := n))).prod =
          PresentedGroup.mk (CoxeterMatrix.A (n - 1)).braidRelationsSet
            (w.map FreeGroup.of).prod := by
        intro w
        rw [map_list_prod, List.map_map]
        rfl
      rw [hw, hw]
      exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨(i, j), rfl⟩
    cases h with
    | commute i j h =>
      have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
        show (if i = j then 1 else _) = 2
        rw [if_neg (by rintro rfl; omega), if_neg (by omega)]
      have hk := key i j
      rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord,
        (CoxeterMatrix.A (n - 1)).symmetric j i, hm] at hk
      simpa only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_mul, FreeMonoid.lift_eval_of] using hk
    | braid i j h =>
      have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
        show (if i = j then 1 else _) = 3
        rw [if_neg (by rintro rfl; omega), if_pos (Or.inr h)]
      have hk := key i j
      rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord,
        (CoxeterMatrix.A (n - 1)).symmetric j i, hm] at hk
      simpa only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_mul, FreeMonoid.lift_eval_of, mul_assoc] using hk.symm

/-- The positive braids of `B_n`: the braids which are products of the generators `σ_i`, i.e.
the image of `ArtinPositiveMonoid.toBraidGroup`, a submonoid of `B_n` (the identity braid, the
image of the empty word, included). It is the submonoid of `B_n` generated by the `σ_i`,
`Submonoid.closure (Set.range sigma)`. All `n`; for `n ≤ 1` it is `⊥`.
Not claimed: that `ArtinPositiveMonoid.toBraidGroup` maps `B_n^+` isomorphically onto it, i.e.
that `B_n^+` embeds in `B_n` (Garside's theorem;
Garside's embedding is printed in González-Meneses, pdf p. 28.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1 (introduction), prose (pdf p. 3); band-generator analogue only: §2, prose (pdf p. 7) and
Theorem 2.7 (pdf p. 13).
Catalogue: qt-def-artin-positive-braid-monoid. -/
def ArtinPositiveMonoid.positiveBraids (n : ℕ) : Submonoid (BraidGroup n) :=
  MonoidHom.mrange (ArtinPositiveMonoid.toBraidGroup (n := n))

end BraidGroup
