import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Generation.Proofs.Arc.Member
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member
import Canon.TangleGeneral.Higher.Proofs.TuplePoints

/-!
# The members of a marked family as members of a family in the times alone

A marked family of curves gives a family of members in the times alone, all of whose heights
vanish.  Its points and its horizontal points are those of the marked family.

## Main results

* `TangleGeneral.Generation.mem_part_member_iff`: the points of a member.
* `TangleGeneral.Generation.isHorizontalIn_member_iff`: its horizontal points.
* `TangleGeneral.Generation.isExtremumIn_member_iff`: its extrema.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous (stableTuple mem_union_stableTuple)
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) (s : ExtSimplex l)

/-- The points of a member of a marked family in the times alone. -/
theorem mem_part_member_iff {e : Canon.Bordism.Ambient (k + 1)} :
    e ∈ ((stableTuple σ.toPBordSimplex).toFamily.member s).part 0 ↔
      e.1 = 0 ∧ e.2 ∈ memberSet σ s :=
  Higher.mem_part_stableTuple_iff σ.toPBordSimplex s

/-- A point with vanishing heights is included from the box. -/
theorem mk_mem_part_member {y : Fin (k + 1) → ℝ} (hy : y ∈ memberSet σ s) :
    ((0 : ℕ → ℝ), y) ∈ ((stableTuple σ.toPBordSimplex).toFamily.member s).part 0 :=
  (mem_part_member_iff σ s).2 ⟨rfl, hy⟩

/-- **The horizontal points of a member are those of the marked family.** -/
theorem isHorizontalIn_member_iff {e : Canon.Bordism.Ambient (k + 1)} :
    IsHorizontalIn ((stableTuple σ.toPBordSimplex).toFamily.member s) e ↔
      e.1 = 0 ∧ e.2 ∈ memberSet σ s ∧ IsHorizontal σ.M ((0 : Fin 0 → ℝ), e.2, s) :=
  Higher.isHorizontalIn_stableTuple_iff σ.toPBordSimplex s

/-- An extremum of a member is a horizontal point which is least nearby for the signed height. -/
theorem isExtremumIn_member_iff {ε : ℝ} {e : Canon.Bordism.Ambient (k + 1)} :
    IsExtremumIn ε ((stableTuple σ.toPBordSimplex).toFamily.member s) e ↔
      e.1 = 0 ∧ e.2 ∈ memberSet σ s ∧ IsHorizontal σ.M ((0 : Fin 0 → ℝ), e.2, s) ∧
        IsLocalMinOn (fun y ↦ ε * y (Fin.last k)) (memberSet σ s) e.2 := by
  rw [IsExtremumIn, isHorizontalIn_member_iff, and_assoc, and_assoc]
  refine and_congr_right fun h0 ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show e = ((0 : ℕ → ℝ), e.2) from Prod.ext h0 rfl]
  have hincl : Continuous fun y : Fin (k + 1) → ℝ ↦ ((0 : ℕ → ℝ), y) := by fun_prop
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (tendsto_nhdsWithin_iff.2 ⟨(hincl.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun y hy ↦ mk_mem_part_member σ s hy⟩).eventually h
  · exact ((tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun y hy ↦ ((mem_part_member_iff σ s).1 hy).2⟩).eventually h)

end TangleGeneral.Generation
