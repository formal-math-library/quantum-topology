import Canon.TangleGeneral.Generation.Proofs.Pair.Curves
import Canon.TangleGeneral.Generation.Proofs.Pair.Gluing

/-!
# The curves with extrema or the form of a pair, member by member

A marked family has the form of a pair exactly when each of its members is a pair member, so the
curves with only extrema or the form of a pair are the families whose members all have only
extrema or are all pair members.

## Main results

* `TangleGeneral.Generation.mem_pairPart_univ_iff`: the forms, member by member.
* `TangleGeneral.Generation.mem_pairCurves_iff`: the curves of the step to the births.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (σ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len)

/-- **A family has the form of a pair exactly when each member is a pair member.** -/
theorem mem_pairPart_univ_iff : σ ∈ (pairPart univ K).obj L ↔
    ∀ s, IsPairMember (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) (memberSet σ s)
      (memberMark σ s) :=
  ⟨fun ⟨_, _, hA, _⟩ s ↦ hA.isPairMember s, fun h ↦
    let ⟨c, A, hA⟩ := exists_isFormOf_of_isPairMember h
    ⟨c, A, hA, fun _ ↦ mem_univ _⟩⟩

/-- **The curves of the step to the births:** only extrema in all members, or a pair member at
each parameter. -/
theorem mem_pairCurves_iff : (pairCurves k).Mem (K := K) (l := L) σ ↔
    σ.HasPoints extremumPoint ∨
      ∀ s, IsPairMember (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) (memberSet σ s)
        (memberMark σ s) :=
  or_congr_right (mem_pairPart_univ_iff σ)

end TangleGeneral.Generation
