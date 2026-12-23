import Canon.Lemmas.SmallIndexSubfactors.FiveTransitive
import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Subfactor.GroupSubgroup
import Canon.Subfactor.SmallIndex.Proofs.DualRealisation
import Canon.Subfactor.SmallIndex.Proofs.GroupSubgroupExistence
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Index five: the classification from its two halves

Seven classes of standard tracial λ-lattices and seven models that no isomorphism relates give
the classification of the irreducible subfactors of index five. The models are the subfactors
`R ^ G ⊆ R ^ S` of the five transitive groups of degree five with a point stabiliser `S`,
and duals of those of the alternating and of the symmetric group; so it is enough to tell the five
apart, to see that none is Temperley–Lieb–Jones, and that the dual of neither of the last two is
among the five.

## Main results

* `SmallIndexSubfactors.seven_of_classification`: classes and models give the classification.
* `SmallIndexSubfactors.exists_fivePointModels`: the five group–subgroup subfactors in every
  universe.
* `SmallIndexSubfactors.exists_sevenModels`: the seven models from the separation of the five.
-/

open VonNeumannAlgebra (jonesIndex)
open Subfactor MulAction

universe u

namespace SmallIndexSubfactors

/-- The classification at index five from seven classes `C i` of standard tracial lattices,
which cover all those of irreducible inclusions of index five except the Temperley–Lieb–Jones
ones and consist of isomorphic lattices, and from seven models of which no two are isomorphic. -/
theorem seven_of_classification
    (C : Fin 7 → ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄],
      LambdaLattice 𝔄 → Prop)
    (hcover : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      (L : LambdaLattice 𝔄), L.IsStandard → L.alg 0 1 = ⊥ → L.modulus = √5 →
        ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones → ∃ i, C i 𝔄 L)
    (hsame : ∀ i (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅), L.IsStandard → L'.IsStandard →
        L.alg 0 1 = ⊥ → L'.alg 0 1 = ⊥ → L.modulus = √5 → L'.modulus = √5 →
        C i 𝔄 L → C i 𝔅 L' → L.Isomorphic L')
    (models : ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      ∀ k, ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactor P Q 5 ∧
          (HaveIsomorphicStandardInvariants (N k) (M k) P Q ∨
            HaveDualStandardInvariants P Q (N k) (M k))) :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → IsIrreducible P Q →
        VonNeumannAlgebra.jonesIndex P Q = 5 →
        IsTemperleyLiebJones P Q ∨ ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      ∀ k, ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactor P Q 5 ∧
          (HaveIsomorphicStandardInvariants (N k) (M k) P Q ∨
            HaveDualStandardInvariants P Q (N k) (M k)) := by
  obtain ⟨H, iH₁, iH₂, iH₃, N, M, hmodel, hne, hgroup⟩ := models
  refine ⟨H, iH₁, iH₂, iH₃, N, M, hmodel, hne, ?_, hgroup⟩
  intro K _ _ _ P Q hP hQ hirr hidx
  by_cases hT : IsTemperleyLiebJones P Q
  · exact .inl hT
  right
  -- every inclusion in question has its lattice in one of the classes
  have key : ∀ {J : Type u} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
      (A B : VonNeumannAlgebra J), A.IsIIOneFactor → B.IsIIOneFactor → IsIrreducible A B →
      jonesIndex A B = 5 → ¬ IsTemperleyLiebJones A B →
      ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
        (L : LambdaLattice 𝔄), L.IsStandard ∧ L.alg 0 1 = ⊥ ∧ L.modulus = √5 ∧
          IsStandardInvariant A B L.toCommutingSquareLattice ∧ ∃ i, C i 𝔄 L := by
    intro J _ _ _ A B hA hB hAB h5 hAT
    obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hbot, hmod, hL⟩ :=
      exists_lambdaLattice_of_isIrreducible hAB hA hB (r := 5) (by norm_num)
        (by rw [h5]; norm_num)
    exact ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hbot, hmod, hL, hcover 𝔄 L hst hbot hmod
      fun h => hAT ((isTemperleyLiebJones_iff hL).2 h)⟩
  choose 𝔄 i₁ i₂ i₃ i₄ L hst hbot hmod hL c hc using fun k =>
    key (N k) (M k) (hmodel k).1 (hmodel k).2.1 (hmodel k).2.2.1 (hmodel k).2.2.2.1
      (hmodel k).2.2.2.2
  have hinj : Function.Injective c := fun k l hkl => hne k l ((haveIsomorphic_iff (hL k) (hL l)).2
    (hsame (c k) _ _ (L k) (L l) (hst k) (hst l) (hbot k) (hbot l) (hmod k) (hmod l) (hc k)
      (hkl ▸ hc l)))
  obtain ⟨𝔅, _, _, _, _, L', hst', hbot', hmod', hL', i, hi⟩ := key P Q hP hQ hirr hidx hT
  obtain ⟨k, rfl⟩ := Finite.injective_iff_surjective.1 hinj i
  exact ⟨k, (haveIsomorphic_iff hL' (hL k)).2
    (hsame (c k) _ _ L' (L k) hst' (hst k) hbot' (hbot k) hmod' (hmod k) hi (hc k))⟩

/-- The five groups act transitively. -/
theorem isPretransitive_fivePointGroup (k : Fin 5) :
    IsPretransitive (fivePointGroup k) (Fin 5) :=
  (isPretransitive_iff_base (G := fivePointGroup k) (0 : Fin 5)).2 fun a => by
    obtain ⟨g, hg, hga⟩ := exists_mem_fivePointGroup_apply_eq_zero k a
    exact ⟨⟨g, hg⟩⁻¹, inv_smul_eq_iff.2 hga.symm⟩

/-- The stabiliser of the point `0` in each of the five groups has index five. -/
theorem index_stabilizer_fivePointGroup (k : Fin 5) :
    (stabilizer (fivePointGroup k) (0 : Fin 5)).index = 5 := by
  have := isPretransitive_fivePointGroup k
  rw [index_stabilizer_of_transitive, Nat.card_fin]

/-- In every universe the five transitive groups of degree five give group–subgroup subfactors
`R ^ G ⊆ R ^ S`, `S` the stabiliser of a point, which are irreducible inclusions of factors of
type II₁ of index five, each given with the action that defines it. -/
theorem exists_fivePointModels :
    ∃ (H : Fin 5 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        jonesIndex (N k) (M k) = 5 ∧ IsGroupSubgroupSubfactor (N k) (M k) 5) ∧
      ∀ k, ∃ (R : VonNeumannAlgebra (H k))
        (α : fivePointGroup k →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
        R.IsIIOneFactor ∧ R.IsHyperfiniteB ∧ IsOuterAction R α ∧
          IsFixedPointAlgebra R α Set.univ (N k) ∧
          IsFixedPointAlgebra R α
            (stabilizer (fivePointGroup k) (0 : Fin 5) : Set (fivePointGroup k)) (M k) := by
  choose H i₁ i₂ i₃ R N M α hR hhyp hα hN hM hGS using fun k =>
    exists_fixedPoint_groupSubgroupSubfactor.{u} (fivePointGroup k)
      (stabilizer (fivePointGroup k) (0 : Fin 5))
  refine ⟨H, i₁, i₂, i₃, N, M, fun k => ?_,
    fun k => ⟨R k, α k, hR k, hhyp k, hα k, hN k, hM k⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    isIrreducible_and_jonesIndex_of_isFixedPointAlgebra (hα k) (hR k) (hN k) (hM k)
  refine ⟨h₁, h₂, h₃, ?_, index_stabilizer_fivePointGroup k ▸ hGS k⟩
  rw [h₄, index_stabilizer_fivePointGroup]
  norm_num

/-- **Seven models from five.** Five irreducible group–subgroup subfactors of index five, none
Temperley–Lieb–Jones and no two with isomorphic standard invariants, such that none of the five
has the dual invariant of the fourth or of the fifth, give seven models: the five and duals of
these two. -/
theorem exists_sevenModels {H : Fin 5 → Type u} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)]
    (N M : ∀ k, VonNeumannAlgebra (H k))
    (hbase : ∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
      jonesIndex (N k) (M k) = 5 ∧ IsGroupSubgroupSubfactor (N k) (M k) 5)
    (hTLJ : ∀ k, ¬ IsTemperleyLiebJones (N k) (M k))
    (hne : ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l)
    (hdual : ∀ i ∈ ({3, 4} : Finset (Fin 5)), ∀ j,
      ¬ HaveDualStandardInvariants (N i) (M i) (N j) (M j)) :
    ∃ (H' : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H' k))
      (_ : ∀ k, InnerProductSpace ℂ (H' k)) (_ : ∀ k, CompleteSpace (H' k))
      (N' M' : ∀ k, VonNeumannAlgebra (H' k)),
      (∀ k, (N' k).IsIIOneFactor ∧ (M' k).IsIIOneFactor ∧ IsIrreducible (N' k) (M' k) ∧
        jonesIndex (N' k) (M' k) = 5 ∧ ¬ IsTemperleyLiebJones (N' k) (M' k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N' k) (M' k) (N' l) (M' l) → k = l) ∧
      ∀ k, ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactor P Q 5 ∧
          (HaveIsomorphicStandardInvariants (N' k) (M' k) P Q ∨
            HaveDualStandardInvariants P Q (N' k) (M' k)) := by
  have hfin : ∀ k, jonesIndex (N k) (M k) ≠ ⊤ := fun k => by
    rw [(hbase k).2.2.2.1]; exact ENNReal.ofNat_ne_top
  have hext : ∀ k, IsExtremal (N k) (M k) := fun k =>
    isExtremal_of_isIrreducible (hbase k).2.2.1 (hbase k).1 (hbase k).2.1 (hfin k)
  choose P Q hP hQ hPQ hidx hd using fun k => exists_haveDualStandardInvariants (hbase k).1
    (hbase k).2.1 (hbase k).2.2.1 (hfin k)
  -- model `k` is the inclusion of group `s k`, or its dual if `b k` holds
  let s : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 3, 4]
  let b : Fin 7 → Bool := ![false, false, false, false, false, true, true]
  have hsb : ∀ k l, s k = s l → b k = b l → k = l := by decide
  have hb : ∀ k, b k = true → s k ∈ ({3, 4} : Finset (Fin 5)) := by decide
  let N' : ∀ k, VonNeumannAlgebra (H (s k)) := fun k => bif b k then P (s k) else N (s k)
  let M' : ∀ k, VonNeumannAlgebra (H (s k)) := fun k => bif b k then Q (s k) else M (s k)
  refine ⟨fun k => H (s k), fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    N', M', fun k => ?_, fun k l hkl => ?_, fun k => ?_⟩
  · cases hk : b k <;> simp only [N', M', hk, cond_true, cond_false]
    · exact ⟨(hbase _).1, (hbase _).2.1, (hbase _).2.2.1, (hbase _).2.2.2.1, hTLJ _⟩
    · exact ⟨hP _, hQ _, hPQ _, (hidx _).trans (hbase _).2.2.2.1, fun hT =>
        hTLJ _ (isTemperleyLiebJones_of_haveDual (haveDual_symm (hd _) (hext _)) hT)⟩
  · cases hk : b k <;> cases hl : b l <;> simp only [N', M', hk, hl, cond_true, cond_false] at hkl
    · exact hsb k l (hne _ _ hkl) (hk.trans hl.symm)
    · exact absurd (haveDual_congr (hd _) (haveIsomorphic_refl (hbase _).1 (hbase _).2.1
        (hbase _).2.2.1.1 (hfin _)) (haveIsomorphic_symm hkl)) (hdual _ (hb l hl) _)
    · exact absurd (haveDual_congr (hd _) (haveIsomorphic_refl (hbase _).1 (hbase _).2.1
        (hbase _).2.2.1.1 (hfin _)) hkl) (hdual _ (hb k hk) _)
    · refine hsb k l (hne _ _ ?_) (hk.trans hl.symm)
      exact haveDual_unique (haveDual_symm (hd _) (hext _))
        (haveDual_congr (haveDual_symm (hd _) (hext _)) (haveIsomorphic_symm hkl)
          (haveIsomorphic_refl (hbase _).1 (hbase _).2.1 (hbase _).2.2.1.1 (hfin _)))
  · refine ⟨H (s k), inferInstance, inferInstance, inferInstance, N (s k), M (s k),
      (hbase _).2.2.2.2, ?_⟩
    cases hk : b k <;> simp only [N', M', hk, cond_true, cond_false]
    · exact .inl (haveIsomorphic_refl (hbase _).1 (hbase _).2.1 (hbase _).2.2.1.1 (hfin _))
    · exact .inr (hd _)

end SmallIndexSubfactors
