import Canon.TangleGeneral.Higher.Proofs.Pairs.IdleMembers

/-!
# Faces of the outer edges of configurations

A face over the cube on the bottom or top edge of the configuration of a pair keeps this property
in its last two directions, where the member of a birth has no turns from the axis on.

## Main results

* `TangleGeneral.Higher.forall_lastFace_prefixFace`: the last two directions of such a face.
-/

open Simplicial
open CobordismGeneral.Generation (lastFace)
open TangleGeneral.Generation (spannedFace)
open TangleGeneral.Values (pairMap prefixFace labelledFace)

noncomputable section

namespace TangleGeneral.Higher

/-- The last two directions of a face over the cube have the vertices of the face. -/
theorem forall_lastFace_prefixFace {j b d : ℕ} {α : ⦋b⦌ ⟶ ⦋3⦌} {β : ⦋d⦌ ⟶ ⦋2⦌} (u : Fin 4)
    (v : Fin 3) (h : (∀ x, α.toOrderHom x ≠ u) ∧ ∀ z, β.toOrderHom z = v) :
    (∀ x ∈ (lastFace j (spannedFace (prefixFace j (pairMap α β)).unop)).1 0, x ≠ u) ∧
      ∀ z ∈ (lastFace j (spannedFace (prefixFace j (pairMap α β)).unop)).1 1, z = v := by
  have e : lastFace j (spannedFace (prefixFace j (pairMap α β)).unop) =
      labelledFace (pairMap α β) := Values.lastFace_prefixFace j _
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (show x ∈ Finset.image α.toOrderHom Finset.univ from
      (congrArg (fun F ↦ x ∈ F.1 0) e).mp hx)
    exact h.1 t
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (show z ∈ Finset.image β.toOrderHom Finset.univ from
      (congrArg (fun F ↦ z ∈ F.1 1) e).mp hz)
    exact h.2 t

end TangleGeneral.Higher

end
