import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FlatPosition

/-!
# Reduction to standard position

At fixed positions in the bands every transversal diagram is isotopic to one that is straight in
the bands and crosses the seams transversally.

## Main definitions

* `Canon.rowPositions`: increasing positions of modulus less than `1/4000`.

## Main results

* `Canon.FramedLink.IsTransverseFlat.exists_seamPosition`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Equally spaced positions near zero, one for each of `m` strands. -/
def rowPositions (m : ℕ) (j : Fin m) : ℝ := ((j : ℝ) + 1) / (4000 * ((m : ℝ) + 1))

lemma strictMono_rowPositions (m : ℕ) : StrictMono (rowPositions m) := fun i j h => by
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have : (i : ℝ) < j := by exact_mod_cast h
  linarith

lemma abs_rowPositions_lt {m : ℕ} (j : Fin m) {a : ℝ} (ha : 1 / 4000 ≤ a) :
    |rowPositions m j| < a := by
  refine lt_of_lt_of_le ?_ ha
  have h : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.2
  rw [rowPositions, abs_of_nonneg (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {P : SimpleDiagram I F}
  {b : Fin P.numComponents → ℝ × ℝ → F} {n : ℕ} {S : Fin n → Seam P b}

/-- A transversal diagram is isotopic to one straight in the bands at the standard positions that
crosses the seams transversally. -/
theorem FramedLink.IsTransverseFlat.exists_seamPosition (hL : L.IsTransverseFlat P)
    (hb : ∀ i, IsAnnularBand I (b i)) (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hdisj : Pairwise (Disjoint on fun i => range (b i))) (hS : IsSeamFamily S) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧
      L'.IsTransverseFlat P ∧ crossingNumbers P L' = crossingNumbers P L ∧
      (∀ i, L'.IsStraightAt (b i) (rowPositions (crossingNumbers P L i))) ∧
      IsSeamTransverse S L' := by
  obtain ⟨L₁, hiso₁, hL₁, hn₁, hst₁⟩ := hL.exists_isStraightAt hb hcore hdisj
    (fun i => rowPositions (crossingNumbers P L i)) (fun i => strictMono_rowPositions _)
    fun i j => abs_rowPositions_lt j (by norm_num)
  obtain ⟨L₂, hiso₂, hL₂, hst₂, hn₂, hT⟩ := exists_isSeamTransverse hb hcore hS
    (fun i j => abs_rowPositions_lt (m := crossingNumbers P L i) j (by norm_num)) hL₁ hst₁
  exact ⟨L₂, .trans _ _ _ hiso₁ hiso₂, hL₂, hn₂.trans hn₁, hst₂, hT⟩

end Canon

end
