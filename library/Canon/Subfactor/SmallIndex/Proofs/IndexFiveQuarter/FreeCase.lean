/-
A composite without a coincidence of words is a free composition.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.FreeCount
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeWords
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.IntermediateDual
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Rank
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionModel
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.OrthogonalProjection

/-!
# Composites without a coincidence

In a composite of indices `φ ^ 2` below and `2` above the boxes are counted by the words in `g`
and `τ`. The free composition with loop values `φ`, `√2` has a projection at depth two orthogonal
to the Jones projection with the same trace, hence an intermediate factor of index two and, on the
basic construction, a composite of this kind; so its boxes are not smaller than the count of free
words. A composite whose words have no coincidence has boxes of exactly that size, so its dual
has the standard invariant of the free composition.

## Main results

* `FarTopology.Subfactor.exists_isFreeComposition_dual_of_noCoincidence`
-/

open LambdaLattice SmallIndexSubfactors Subfactor
open Subfactor.StandardInvariantSanity (isIIOneFactor_and_index_ne_top)
open VonNeumannAlgebra (jonesIndex)
open Module
open scoped ENNReal goldenRatio

universe u z

namespace FarTopology.Subfactor

open FreeComposition

/-- **A composite without a coincidence is free.** If the boxes of a composite realising `L` of
indices `φ + 1` and `2` are counted by word data without a coincidence, the dual of `L` is the
standard invariant of a free composition with loop values `φ`, `√2`. -/
theorem exists_isFreeComposition_dual_of_noCoincidence
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N P M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (hirr : IsIrreducible N M)
    (hPN : jonesIndex N P = ENNReal.ofReal (φ + 1)) (hMP : jonesIndex P M = 2) {𝔅 : Type}
    [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔅}
    (hL : IsStandardInvariant N M L.toCommutingSquareLattice) {I : Type z} (W : WordData I)
    (hW : ∀ k, W.NoCoincidence k) (hbox : ∀ n, finrank ℂ (L.alg 0 n) = W.boxCount n) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N' M' : VonNeumannAlgebra K), IsFreeComposition φ √2 N' M' ∧
        IsStandardInvariant N' M' L.dual.toCommutingSquareLattice := by
  have hφ : 0 < φ + 1 := by linarith [Real.goldenRatio_pos]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hs : (3 + √5) / 2 = φ + 1 := by rw [Real.goldenRatio]; ring
  -- the dual composite
  obtain ⟨M₁, Q, hM₁, hQ, hMQ, hQM₁, hd, hiQ, hiM₁⟩ := exists_intermediate_dual hN hP hM hNP hPM
    hirr hφ two_pos hPN (hMP.trans (ENNReal.ofReal_ofNat 2).symm)
  have hD := isStandardInvariant_dual_of_haveDual hL hd
  -- the free composition and its composite on the basic construction
  obtain ⟨K, _, _, _, N', M', hF, hN', hM', hirr', hidx', -, -, -⟩ :=
    exists_models_three_add_sqrt_five.{u} (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨B, _, _, _, _, T, e, tr, g, hJ, hg, hgp, heg, hte, htg, hdim⟩ :=
    hF.exists_orthogonal_projection Real.goldenRatio_pos h2
  obtain ⟨Q', hQ', hNQ', hQM', hiQ', hiM'⟩ := exists_intermediate_of_orthogonal hJ hirr' hg hgp heg
    (by
      rw [htg, hte, mul_pow, Real.sq_sqrt two_pos.le, mul_inv, Complex.ofReal_inj]
      ring) hdim (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]) hidx'
  rw [hs] at hiM'
  obtain ⟨M₂, P', hM₂, hP', hMP', hPM₂, hd', hiP', hiM₂⟩ := exists_intermediate_dual hN' hQ' hM'
    hNQ' hQM' hirr' two_pos hφ hiQ' hiM'
  have hirr₂ := isIrreducible_of_haveDual hd' hirr'
  obtain ⟨ℭ, 𝔇, _, _, _, _, _, _, _, _, G', G'', hG', hG'', hdual⟩ := hd'
  obtain ⟨I', W', -, hW'⟩ := exists_wordData_finrank_alg hM' hP' hM₂ hMP' hPM₂ hirr₂ hiP'
    (hiM₂.trans (ENNReal.ofReal_ofNat 2))
  have hle : ∀ n, finrank ℂ (L.dual.toCommutingSquareLattice.alg 0 n) ≤
      finrank ℂ (G'.alg 0 n) := fun n => by
    rw [(isDual_toCommutingSquareLattice_dual L).finrank_alg_eq (Nat.zero_le n),
      ← hdual.finrank_alg_eq (Nat.zero_le n), hW' G'' hG'' n]
    exact (hbox n).trans_le (W.boxCount_le W' hW n)
  have hfin := (isIIOneFactor_and_index_ne_top hD).2.2.2
  obtain ⟨𝔈, 𝔉, _, _, _, _, _, _, _, _, G₁, G₂, hG₁, hG₂, hiso⟩ :=
    hF.haveIsomorphic_of_finrank_le hM hQ hM₁ hMQ hQM₁ Real.goldenRatio_pos h2
      (by rw [hiQ, Real.sq_sqrt two_pos.le]) (by rw [hiM₁, hsq])
      (isExtremal_of_isIrreducible (isIrreducible_of_haveDual hd hirr) hM hM₁ hfin) hD hG' hle
  exact ⟨K, inferInstance, inferInstance, inferInstance, N', M', hF,
    StandardInvariantSanity.of_isomorphic hG₂
      (hiso.symm.trans (StandardInvariantSanity.isomorphic hG₁ hD))⟩

end FarTopology.Subfactor
