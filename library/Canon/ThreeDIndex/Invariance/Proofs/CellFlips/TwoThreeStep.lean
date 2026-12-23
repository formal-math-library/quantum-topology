/-
The layout data of a flip between two and three simplices.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.SolidStep

/-!
# A flip between two and three simplices in an orbit of cells

When the triangulations of a layout change on one orbit of cells by a flip between two and three
simplices, the change is the substitution of the two simplices on a triangle by the three round
the segment of their apexes, which crosses the interior of the triangle.

## Main results

* `SpineCalculus.CellFlips.IsTriStep.exists_isSolidStep`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {L : Layout ι}
  {tri' : Finset ι → Finset (Finset ι)} {A : Finset ι}

/-- **A flip between two and three simplices in one orbit of cells** is a step of simplices, and
the segment of the two apexes crosses the interior of the triangle. -/
theorem IsTriStep.exists_isSolidStep (hstep : IsTriStep (S := S) (G := G) L tri' A)
    (hf : IsTwoThree S.site (L.tri A) (tri' A)) :
    ∃ (p : Fin 2 → ι) (c : Finset ι), IsSolidStep G S L tri' A p c ∧
      ∃ (μ : Fin 2 → ℝ) (γ : ι → ℝ), (∀ j, 0 < μ j) ∧
        ∑ j, μ j • S.site (p j) = ∑ x ∈ c, γ x • S.site x ∧ ∀ x ∈ c, 0 < γ x := by
  obtain ⟨a, b, c₀, c₁, c₂, α, β, γ₀, γ₁, γ₂, S₀, hnd, hα, hβ, hγ₀, hγ₁, hγ₂, hrel, hT, hT',
    hold, hnew⟩ := hf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, ha₀, ha₁, ha₂⟩, ⟨hb₀, hb₁, hb₂⟩, ⟨h01, h02⟩, h12, -⟩ := hnd
  have hthree : (solidSubstitution A ![a, b] {c₀, c₁, c₂}).three =
      {{a, b, c₁, c₂}, {a, b, c₀, c₂}, {a, b, c₀, c₁}} := by
    simp only [Substitution.three, solidSubstitution, Finset.image_insert, Finset.image_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    congr 1
    · ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    · congr 1
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  refine ⟨![a, b], {c₀, c₁, c₂},
    ⟨hstep.cell, Finset.card_eq_three.2 ⟨c₀, c₁, c₂, h01, h02, h12, rfl⟩,
    hab, fun j => ?_, fun j => ?_, fun s hs => ?_, ?_, hstep.tri_eq, hstep.tri_move⟩,
    ![α, β], fun x => if x = c₀ then γ₀ else if x = c₁ then γ₁ else γ₂, fun j => ?_, ?_,
    fun x _ => ?_⟩
  · fin_cases j <;> simp [ha₀, ha₁, ha₂, hb₀, hb₁, hb₂]
  · rw [hT]
    fin_cases j <;> simp
  · rw [hthree] at hs
    rw [hT, Finset.mem_union, not_or]
    refine ⟨fun h => Finset.disjoint_left.1 hnew h hs, fun h => ?_⟩
    have hb : a ∈ s ∧ b ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · simp [Ne.symm hab, hb₀, hb₁, hb₂] at hb
    · simp [hab, ha₀, ha₁, ha₂] at hb
  · rw [hT', hT, hthree, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hold]
  · fin_cases j <;> simpa
  · rw [Fin.sum_univ_two, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simpa [Ne.symm h01, Ne.symm h02, Ne.symm h12, add_assoc] using hrel
  · show 0 < if x = c₀ then γ₀ else if x = c₁ then γ₁ else γ₂
    split_ifs <;> assumption

end SpineCalculus.CellFlips

end
