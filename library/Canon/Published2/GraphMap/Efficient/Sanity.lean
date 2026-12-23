import Canon.Lemmas.Links2.Graph.SmallMaps
import Canon.Published2.GraphMap.Efficient
import Canon.Published2.GraphMap.Tight

/-!
# Tests for efficient maps of graphs

The map `a ↦ a b`, `b ↦ a` of the rose with two petals is efficient: its powers run through the
petals in one direction.  The map `a ↦ b a b⁻¹ a`, `b ↦ a` does not backtrack, but its square does.
A map is efficient exactly if all its powers are tight.
-/

namespace Published2.GraphMap.EfficientSanity

/-- Example. The map `a ↦ a b`, `b ↦ a` is efficient. -/
theorem isEfficient_positiveMap : positiveMap.IsEfficient :=
  isReduced_iterate_positiveMap

/-- Non-example. The map `a ↦ b a b⁻¹ a`, `b ↦ a` is tight, but it is not efficient: its square runs
along `a` over `a b a b⁻¹ a a⁻¹ b a b⁻¹ a`. -/
theorem not_isEfficient_exampleMap : exampleMap.IsTight ∧ ¬ exampleMap.IsEfficient := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> simp [Graph.IsReduced, exampleMap, Graph.rose]
  · have := h 2 (false, true)
    simp [Graph.IsReduced, mapPath, exampleMap, Graph.rose] at this

variable {V L : Type*} {Γ : LinkGraph V L}

/-- Value. The identity of a graph is efficient. -/
theorem isEfficient_id : (id Γ).IsEfficient := fun n e => by
  have h : (id Γ).mapPath = fun p => p := funext mapPath_id
  rw [h, show (fun p : List L => p)^[n] [e] = [e] from Function.iterate_fixed rfl n]
  exact .singleton e

/-- Give-back. A map of a graph to itself is efficient exactly if all its powers are tight. -/
theorem isEfficient_iff_isTight (f : GraphMap Γ Γ) :
    f.IsEfficient ↔ ∀ n, ((f.comp ·)^[n] (id Γ)).IsTight := by
  have h : ∀ n e, ((f.comp ·)^[n] (id Γ)).onEdge e = f.mapPath^[n] [e] := fun n e => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  simp only [IsTight, IsEfficient, h]

end Published2.GraphMap.EfficientSanity
