import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Invariance
import Canon.Lemmas.SmallIndexSubfactors.OrbitCounts
import Canon.Lemmas.SmallIndexSubfactors.TemperleyLiebJones
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Assembly

/-!
# Index five: the seven models from the dimensions of one box

The dimension of the box `A 0 4` of the five group–subgroup subfactors, the number of orbits of
the group on quadruples of points, takes five values, none of them the Catalan number `14` of the
Temperley–Lieb–Jones invariant. A dual has the same dimensions, since `A (i + 1) (j + 1)` has the
dimension of `A i j`. So seven models need, beyond these dimensions, only that the fourth and
the fifth subfactor are not self-dual.

## Main results

* `SmallIndexSubfactors.not_isTemperleyLiebJones_of_finrank_ne`
* `SmallIndexSubfactors.finrank_box_of_haveDual`
* `SmallIndexSubfactors.exists_sevenModels_of_finrank`
-/

open Module MulAction
open VonNeumannAlgebra (jonesIndex)
open Subfactor

universe u v

namespace SmallIndexSubfactors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- An extremal inclusion of index at least four whose standard invariant has a box `A 0 k` of
dimension other than `catalan k` is not Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones_of_finrank_ne (hext : IsExtremal N M)
    (hfour : 4 ≤ jonesIndex N M) {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G) {k : ℕ}
    (hk : finrank ℂ (G.alg 0 k) ≠ catalan k) : ¬ IsTemperleyLiebJones N M := fun hT => hk <| by
  obtain ⟨𝔅, _, _, _, _, L, -, hL, hidx⟩ := exists_lambdaLattice_of_isExtremal hext
  rw [hidx, show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hfour
  obtain ⟨f⟩ := boxEquiv_of_isomorphic (standardInvariant_isomorphic hG hL) 0 k
  exact (f.toLinearEquiv.finrank_eq).trans
    ((isTemperleyLiebJones_iff_finrank L (by nlinarith [L.modulus_pos])).1
      ((isTemperleyLiebJones_iff hL).1 hT) k)

/-- A dual has boxes of the same dimensions. -/
theorem finrank_box_of_haveDual (h : HaveDualStandardInvariants N M P Q) {𝔄 : Type*} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {G : CommutingSquareLattice 𝔄} {G' : CommutingSquareLattice 𝔅}
    (hG : IsStandardInvariant N M G) (hG' : IsStandardInvariant P Q G') {i j : ℕ} (hij : i ≤ j) :
    finrank ℂ (G'.alg i j) = finrank ℂ (G.alg i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, hd⟩ := h
  obtain ⟨f⟩ := boxEquiv_of_isDual
    (hd.congr (standardInvariant_isomorphic h₁ hG) (standardInvariant_isomorphic h₂ hG')) i j
  rw [f.toLinearEquiv.finrank_eq]
  exact (G.finrank_alg_succ i j hij).symm

/-- **Seven models from the dimensions of one box.** Five group–subgroup subfactors of index five
whose boxes `A 0 4` have the numbers of orbits of the five groups on quadruples as dimensions,
the fourth and the fifth not self-dual, give seven models. -/
theorem exists_sevenModels_of_finrank {H : Fin 5 → Type u} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℂ (H k)] [∀ k, CompleteSpace (H k)]
    (N M : ∀ k, VonNeumannAlgebra (H k))
    (hbase : ∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
      jonesIndex (N k) (M k) = 5 ∧ IsGroupSubgroupSubfactor (N k) (M k) 5)
    (hdim : ∀ k, ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant (N k) (M k) G ∧
        finrank ℂ (G.alg 0 4) =
          Nat.card (orbitRel.Quotient (fivePointGroup k) (Fin 4 → Fin 5)))
    (hself : ∀ i ∈ ({3, 4} : Finset (Fin 5)),
      ¬ HaveDualStandardInvariants (N i) (M i) (N i) (M i)) :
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
  choose 𝔄 i₁ i₂ i₃ i₄ G hG hdimG using hdim
  refine exists_sevenModels N M hbase (fun k => ?_) (fun k l h => ?_) fun i hi j h => ?_
  · refine not_isTemperleyLiebJones_of_finrank_ne ?_ ?_ (hG k) (k := 4) ?_
    · exact isExtremal_of_isIrreducible (hbase k).2.2.1 (hbase k).1 (hbase k).2.1
        (by rw [(hbase k).2.2.2.1]; exact ENNReal.ofNat_ne_top)
    · rw [(hbase k).2.2.2.1]; norm_num
    · rw [hdimG k, natCard_orbits_four, show catalan 4 = 14 by
        rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]; rfl]
      fin_cases k <;> decide
  · refine natCard_orbits_four_injective ?_
    simpa only [hdimG] using (finrank_box_congr h (hG k) (hG l) 0 4).1
  · obtain rfl : i = j := natCard_orbits_four_injective (by
      simpa only [hdimG] using (finrank_box_of_haveDual h (hG i) (hG j) (Nat.zero_le 4)).symm)
    exact hself i hi h

end SmallIndexSubfactors
