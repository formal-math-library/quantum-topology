import Canon.TangleGeneral.Excision.Proofs.Existence
import Canon.TangleGeneral.Excision.Proofs.Top

/-!
# Small pieces from neighbourhoods of times

In a cut model let every time of the box of a member trimmed by one half have a neighbourhood
such that the pieces of the member with all spans in it lie in a subdiagram.  Then by a Lebesgue
number so do all pieces over boxes small enough, and if the member is thin some trimming of it
lies in the last member of the tower over the subdiagram.

## Main results

* `TangleGeneral.Excision.CutModel.exists_containsPieces_of_nhds`.
* `TangleGeneral.Excision.CutModel.isTrimmable_lastStage_of_nhds`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {Y : Local.Sub M.diagram}
  {d : (Fin N → SimplexCategory)ᵒᵖ} {v : (M.diagram.obj d) _⦋0⦌}

/-- **Small pieces.** If near each time of the half box the pieces lie in a subdiagram, so do the
pieces over all small boxes there. -/
theorem exists_containsPieces_of_nhds
    (hloc : ∀ t ∈ Icc (halfLo v) (halfHi v), ∃ U ∈ 𝓝 t,
      ∀ lo hi : Fin N → ℝ, Icc lo hi ⊆ U → halfLo v ≤ lo → hi ≤ halfHi v →
        ContainsPieces Y 0 (L := op ⦋0⦌) v lo hi) :
    ∃ δ > 0, ∀ lo hi : Fin N → ℝ, (∀ j, hi j - lo j ≤ δ) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces Y 0 (L := op ⦋0⦌) v lo hi := by
  choose U hU hY using hloc
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := halfLo v)
    (b := halfHi v)) (c := fun t : ↥(Icc (halfLo v) (halfHi v)) ↦ interior (U t.1 t.2))
    (fun _ ↦ isOpen_interior) fun t ht ↦
      mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU t ht)⟩
  refine ⟨ε / 2, half_pos hε, fun lo hi hd hlo hhi d' L' w c hw hbox ↦ ?_⟩
  have hle : lo ≤ hi := fun j ↦
    (hbox j (Nat.zero_le _) (stdSimplex.vertex 0)).1.trans
      (((intervals w j).lo_lt_hi 0 _).le.trans
        ((((intervals w j).monotone_hi _) (Fin.zero_le _)).trans
        (hbox j (Nat.zero_le _) (stdSimplex.vertex 0)).2))
  obtain ⟨⟨t, ht⟩, hball⟩ := hleb lo ⟨hlo, hle.trans hhi⟩
  refine hY t ht lo hi (fun y hy ↦ interior_subset (hball ?_)) hlo hhi w c hw hbox
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hd j, hy.1 j, hy.2 j]

/-- A member thin over its half box whose pieces near each time there lie in a subdiagram
hereditary in all directions has a trimming in the last member of the tower over it. -/
theorem isTrimmable_lastStage_of_nhds (hY : IsHereditary Y 0)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    (hloc : ∀ t ∈ Icc (halfLo v) (halfHi v), ∃ U ∈ 𝓝 t,
      ∀ lo hi : Fin N → ℝ, Icc lo hi ⊆ U → halfLo v ≤ lo → hi ≤ halfHi v →
        ContainsPieces Y 0 (L := op ⦋0⦌) v lo hi) :
    M.trimming.IsTrimmable (lastStage Y) v := by
  obtain ⟨δ, hδ, h⟩ := exists_containsPieces_of_nhds hloc
  exact isTrimmable_stageTower v hthin hδ fun lo hi hd hlo hhi d' L' w c hw hbox ↦
    le_smallBase hY w (h lo hi hd hlo hhi w c hw hbox)

end TangleGeneral.Excision.CutModel
