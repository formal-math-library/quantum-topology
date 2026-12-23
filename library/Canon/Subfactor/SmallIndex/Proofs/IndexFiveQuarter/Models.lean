/-
The fifteen models of index in (5, 21/4].
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeLowerBound
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FiniteGraphModels
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FourArmsExistence
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ModelPair

/-!
# Fifteen models of index in `(5, 21/4]`

Below `3 + √5` there are two models. At `3 + √5` there are five composites, seven models with known
finite graphs and the `4442` model. The composites with `A 0 2` of dimension four or `A 0 4` of at
least `45` differ from the graph models by these counts, the free composition and its dual by
having infinite depth on one side; the `4442` model has at most `14` dimensions in `A 0 4`, all
the others at least `15`.

## Main results

* `FarTopology.Subfactor.exists_fifteen_models`
-/

open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors
open Module
open scoped ENNReal goldenRatio

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- The index of a model lies in `(5, 21/4]`. -/
theorem IsModel.index_mem (h : IsModel N M) :
    5 < jonesIndex N M ∧ jonesIndex N M ≤ ENNReal.ofReal (21 / 4) := by
  have h5lo : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : √5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [h.2.2.2.1]
  refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith)⟩
  rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  linarith

/-- **A free composition has no pair of finite graphs**, and neither has its dual. -/
theorem HasFreeInvariant.not_haveIsomorphic_graphs {c : ℕ × ℕ} (h : HasFreeInvariant N M)
    (hm : IsModel N M) (hg : HasGraphs c P Q) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := fun e => by
  obtain ⟨L, _, _, _, R, S, hfree, hRS, h⟩ := h
  obtain ⟨V, W, _, _, Γ, Δ, hΓ, hΔ, -, -, -⟩ := hg
  have h2 : 1 < √2 := one_lt_sqrt_two_and_ne.1
  rcases h with hiso | hd
  · exact (hfree.infinite_of_isPrincipalGraph Real.one_lt_goldenRatio h2
      ((isPrincipalGraph_congr hRS.isExtremal (haveIsomorphic_trans hiso e) Γ).2 hΓ)).not_finite ‹_›
  · exact (hfree.infinite_of_isPrincipalGraph Real.one_lt_goldenRatio h2
      ((isPrincipalGraph_of_haveDual hm.isExtremal (haveDual_symm hd hRS.isExtremal) Δ).2
        ((isDualPrincipalGraph_congr hm.2.2.1 hm.isExtremal e Δ).2 hΔ))).not_finite ‹_›

/-- The box `A 0 4` of a composite model has dimension above `14`. -/
theorem fifteen_le_finrank_composite (hm : IsModel N M)
    (h : HasFreeInvariant N M ∨ HasTensorBoxes N M ∨ HasFlipBoxes N M) {𝔄 : Type} [Ring 𝔄]
    [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) : 15 ≤ finrank ℂ (G.alg 0 4) := by
  rcases h with ⟨L, _, _, _, R, S, hfree, hRS, h⟩ | h | h
  · obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := hRS.exists_standardInvariant
    have h27 := hfree.le_finrank_alg_four Real.one_lt_goldenRatio one_lt_sqrt_two_and_ne.1 hG'
    rcases h with hiso | hd
    · rw [← (finrank_box_congr hiso hG' hG 0 4).1]
      omega
    · rw [finrank_box_of_haveDual hd hG' hG 4]
      omega
  · have h4 := (h 𝔄 G hG).1
    have h16 := Nat.pow_le_pow_left h4 2
    have := hm.sq_finrank_two_le hG
    omega
  · have := (h.1 𝔄 G hG).1
    omega

/-- **The composite models differ from the graph models.** -/
theorem not_haveIsomorphic_composite_graphs {c : ℕ × ℕ} (hm : IsModel N M)
    (h : HasFreeInvariant N M ∨ HasTensorBoxes N M ∨ HasFlipBoxes N M) (hP : IsModel P Q)
    (hg : HasGraphs c P Q) : ¬ HaveIsomorphicStandardInvariants N M P Q := fun e => by
  rcases h with h | h | h
  · exact h.not_haveIsomorphic_graphs hm hg e
  all_goals
    obtain ⟨𝔄, _, _, _, _, G, hG⟩ := hm.exists_standardInvariant
    obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := hP.exists_standardInvariant
    obtain ⟨h2, -, h4⟩ := hg.finrank_bounds hG'
    rw [← (finrank_box_congr e hG hG' 0 2).1] at h2
    rw [← (finrank_box_congr e hG hG' 0 4).1] at h4
  · exact absurd ((h 𝔄 G hG).1.trans h2) (by norm_num)
  · exact absurd ((h.1 𝔄 G hG).1.trans h4) (by norm_num)

/-- **The fifteen models**: irreducible inclusions of index in `(5, 21/4]`, none
Temperley–Lieb–Jones, with pairwise different standard invariants. -/
theorem exists_fifteen_models :
    ∃ (H : Fin 15 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        5 < jonesIndex (N k) (M k) ∧ jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨L, _, _, _, A, B, hA, hB, hirr, hidx, hT, h14⟩ := exists_fourArms.{u}
  -- twelve models: the composites and those with known graphs
  have h12 := exists_family_append (m := 5) (n := 7)
    (P := fun _ _ _ _ R T => IsModel R T ∧
      (HasFreeInvariant R T ∨ HasTensorBoxes R T ∨ HasFlipBoxes R T))
    (Q := fun _ _ _ _ R T => IsModel R T ∧ ∃ c : ℕ × ℕ, HasGraphs c R T)
    (R := fun _ _ _ _ R T => IsModel R T ∧ ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
      [StarModule ℂ 𝔄] (G : CommutingSquareLattice 𝔄), IsStandardInvariant R T G →
        15 ≤ finrank ℂ (G.alg 0 4))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hc hg => by
      obtain ⟨hP, d, hd⟩ := hg
      exact not_haveIsomorphic_composite_graphs hc.1 hc.2 hP hd)
    (fun _ _ _ _ _ _ hc => ⟨hc.1, fun _ _ _ _ _ _ hG => fifteen_le_finrank_composite hc.1 hc.2 hG⟩)
    (fun _ _ _ _ _ _ hg => ⟨hg.1, fun _ _ _ _ _ _ hG => by
      obtain ⟨-, d, hd⟩ := hg
      exact (hd.finrank_bounds hG).2.1⟩)
    exists_composite_models.{u} exists_seven_graph_models.{u}
  -- thirteen: the `4442` model
  have h13 := exists_family_append (m := 12) (n := 1)
    (P := fun _ _ _ _ R T => IsModel R T ∧ ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
      [StarModule ℂ 𝔄] (G : CommutingSquareLattice 𝔄), IsStandardInvariant R T G →
        15 ≤ finrank ℂ (G.alg 0 4))
    (Q := fun _ _ _ _ R T => IsModel R T ∧ ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
      [StarModule ℂ 𝔄] (G : CommutingSquareLattice 𝔄), IsStandardInvariant R T G →
        finrank ℂ (G.alg 0 4) ≤ 14)
    (R := fun _ _ _ _ R T => IsModel R T)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hl hs e => by
      obtain ⟨𝔄, _, _, _, _, G, hG⟩ := hl.1.exists_standardInvariant
      obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := hs.1.exists_standardInvariant
      have h15 := hl.2 𝔄 G hG
      rw [(finrank_box_congr e hG hG' 0 4).1] at h15
      exact absurd (h15.trans (hs.2 𝔅 G' hG')) (by norm_num))
    (fun _ _ _ _ _ _ hl => hl.1) (fun _ _ _ _ _ _ hs => hs.1) h12
    (exists_family_single (N := A) (M := B)
      (P := fun _ _ _ _ R T => IsModel R T ∧ ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
        [StarModule ℂ 𝔄] (G : CommutingSquareLattice 𝔄), IsStandardInvariant R T G →
          finrank ℂ (G.alg 0 4) ≤ 14)
      ⟨⟨hA, hB, hirr, hidx, hT⟩, h14⟩)
  -- fifteen: the two models below `3 + √5`
  refine exists_family_append (m := 2) (n := 13)
    (P := fun _ _ _ _ R T => R.IsIIOneFactor ∧ T.IsIIOneFactor ∧ IsIrreducible R T ∧
      5 < jonesIndex R T ∧ jonesIndex R T ≤ ENNReal.ofReal (21 / 4) ∧
      ¬ IsTemperleyLiebJones R T ∧ jonesIndex R T = ENNReal.ofReal ((SpinOne.root ^ 2 - 1) ^ 2))
    (Q := fun _ _ _ _ R T => IsModel R T)
    (R := fun _ _ _ _ R T => R.IsIIOneFactor ∧ T.IsIIOneFactor ∧ IsIrreducible R T ∧
      5 < jonesIndex R T ∧ jonesIndex R T ≤ ENNReal.ofReal (21 / 4) ∧ ¬ IsTemperleyLiebJones R T)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hp hm e => ?_)
    (fun _ _ _ _ _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩)
    (fun _ _ _ _ _ _ hm => ⟨hm.1, hm.2.1, hm.2.2.1, hm.index_mem.1, hm.index_mem.2, hm.2.2.2.2⟩)
    exists_pairModels.{u} h13
  have hidx := (jonesIndex_congr e).trans hm.2.2.2.1
  rw [hp.2.2.2.2.2.2, ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)] at hidx
  exact spinOneIndex_lt.ne hidx

end FarTopology.Subfactor
