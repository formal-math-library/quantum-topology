/-
Tests for the diagrams of shuffles.
-/
import Canon.Lemmas.Links3.KLR.ShuffleDiagram
import Canon.Published3.KLR.Shuffle

/-!
# Tests for `Published3.KLR.Shuffle`

* The shuffles of two sequences correspond to the sets of positions for the first of them.
* The diagram of a shuffle `k` of `i` and `j` goes from `k` to `i j` and has the degree of the
  shuffle.
* For the ring of a graph the restriction of modules is free on the diagrams of shuffles.
* The shuffle `i j` has no crossing, and the shuffle `b a` of two strands `a` and `b` has one.
-/

namespace Published3.KLR.ShuffleSanity

universe u v

open KLRAlgebra

open scoped TensorProduct

variable {I : Type u} {ν ν' : Multiset I} {i : Seq ν} {j : Seq ν'} (s : Shuffle i j) {k : Type v}

/-- **Property of the source.** The shuffles of `i` and `j` correspond to the sets of positions for
the entries of `i`, and with them to the cosets of the permutations of the two blocks. -/
theorem existsUnique_positions (i : Seq ν) (j : Seq ν')
    {S : Finset (Fin (Multiset.card (ν + ν')))} (hS : S.card = Multiset.card ν) :
    ∃! s : Shuffle i j, s.positions = S :=
  Shuffle.existsUnique_positions i j hS

/-- **Property of the source.** The diagram of a shuffle `k` of `i` and `j` has `k` at the bottom
and `i j` at the top. -/
theorem idem_mul_diagram_mul_idem [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) :
    idem Q (i.append j) * s.diagram Q * idem Q s.seq = s.diagram Q := by
  rw [s.idem_append_mul_diagram, Shuffle.diagram, mul_assoc, idem_mul_idem]

/-- **Property of the source.** The degree of a shuffle is the degree of its diagram. -/
theorem diagram_mem_grading [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : I → I → ℤ) :
    s.diagram Q ∈ grading c Q (ν + ν') (s.degree c) :=
  s.diagram_mem_grading Q c

/-- **Property of the source.** For the ring of a graph, `1_{ν,ν'} R(ν + ν')` is free over
`R(ν) ⊗ R(ν')` on the diagrams of shuffles: each of its elements is in exactly one way a combination
of them with coefficients in `R(ν) 1_i ⊗ R(ν') 1_j`. -/
theorem existsUnique_finsum_juxt_mul_diagram [Field k] (G : SimpleGraph I)
    {y : KLRAlgebra (graphDatum (k := k) G) (ν + ν')}
    (hy : splitIdem (graphDatum G) ν ν' * y = y) :
    ∃! x : (i : Seq ν) × (j : Seq ν') × Shuffle i j →
        KLRAlgebra (graphDatum (k := k) G) ν ⊗[k] KLRAlgebra (graphDatum G) ν',
      (∀ s, x s * (idem (graphDatum G) s.1 ⊗ₜ[k] idem (graphDatum G) s.2.1) = x s) ∧
      ∑ᶠ s, juxt (graphDatum G) ν ν' (x s) * s.2.2.diagram (graphDatum G) = y :=
  Shuffle.existsUnique_finsum_juxt_mul_diagram (graphForm G) (graphDatum G) (graphForm_self_pos G)
    (graphDatum_ne_zero_and_symm G) hy

/-- **Example.** The sequence `i j` is the shuffle of `i` and `j` without crossings. -/
theorem diagram_of_forall_lt [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : I → I → ℤ)
    (h : ∀ p ∈ s.positions, p.1 < Multiset.card ν) :
    s.seq = i.append j ∧ s.diagram Q = idem Q (i.append j) ∧ s.degree c = 0 := by
  have hcard : s.positions.card = Multiset.card ν := by
    simpa using congrArg List.length s.map_positions
  have hS : s.positions = Finset.univ.filter fun p => p.1 < Multiset.card ν := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => by simpa using h p hp) ?_
    rw [hcard, ← Finset.card_range (Multiset.card ν)]
    exact Finset.card_le_card_of_injOn Fin.val (by intro p; simp) Fin.val_injective.injOn
  have hlt : ∀ p q : Fin (Multiset.card (ν + ν')), p < q → q ∈ s.positions → p ∈ s.positions := by
    intro p q hpq hq
    rw [hS, Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, (Fin.lt_def.1 hpq).trans hq.2⟩
  have hw : shuffleWord (fun x => decide (x ∈ s.positions)) = [] := by
    rw [← List.length_eq_zero_iff, ← invCount_wordPerm_shuffleWord, wordPerm_shuffleWord]
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
    obtain ⟨h1, h2, h3⟩ := mem_inversions_shufflePerm.1 hp
    exact of_decide_eq_false h2 (hlt _ _ h1 (of_decide_eq_true h3))
  have hseq : s.seq = i.append j := by
    rw [s.seq_eq, ← wordPerm_shuffleWord, hw, wordPerm_nil, Seq.comp_one]
  refine ⟨hseq, by rw [s.diagram_eq, hw, tauWord_nil, one_mul, hseq], ?_⟩
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hx
  exact absurd (hlt _ _ hx.2 hx.1.2) hx.1.1

/-- **Example.** For one strand `a` and one strand `b`, the diagram of the shuffle `b a` is a
crossing, of degree `-(b · a)`. -/
theorem diagram_two_strands [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : I → I → ℤ)
    {a b : I} {i : Seq {a}} {j : Seq {b}} (s : Shuffle i j) (h : s.positions = {pairSnd a b}) :
    s.diagram Q = cross Q ⟨0, by rw [card_pairSum]; exact Nat.one_pos⟩ s.seq ∧
      s.degree c = -c b a := by
  have hc : s.positionsᶜ = {pairFst a b} := by
    rw [h]
    ext x
    rw [Finset.mem_compl, Finset.mem_singleton, Finset.mem_singleton]
    rcases pair_pos_cases x with rfl | rfl <;> simp [pairFst, pairSnd, Fin.ext_iff]
  have hi : ∀ (a : I) (i : Seq {a}), List.ofFn i = [a] := fun a i => by
    rw [← Multiset.coe_eq_singleton, ← Fin.univ_val_map]
    exact i.2
  have h1 := s.map_positions
  have h2 := s.map_compl
  rw [h, hi, Finset.sort_singleton, List.map_singleton, List.singleton_inj] at h1
  rw [hc, hi, Finset.sort_singleton, List.map_singleton, List.singleton_inj] at h2
  constructor
  · rw [Shuffle.diagram, h, Finset.sort_singleton, List.flatMap_singleton, ← crossSum_mul_idem,
      Finset.filter_singleton, if_neg (lt_irrefl _), ← tau_of_lt]
    exact congrArg (· * _) (mul_one _)
  · rw [Shuffle.degree, hc, h, Finset.singleton_product_singleton, Finset.filter_singleton,
      if_pos (show pairFst a b < pairSnd a b from Nat.one_pos), Finset.sum_singleton, h1, h2]

end Published3.KLR.ShuffleSanity
