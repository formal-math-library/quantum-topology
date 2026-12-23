import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Counting components under maps

A space covered by the images of one or two spaces with finitely many components has at most as
many components as these together.

## Main results

* `Canon.exists_card_components_le`, `Canon.exists_card_components_le_add`
-/

open Set Function

namespace Canon

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- A space covered by the images of two spaces with finitely many components has at most as many
components as these together. -/
theorem exists_card_components_le_add {f : A → C} {g : B → C} (hf : Continuous f)
    (hg : Continuous g) (hcov : ∀ c, (∃ a, f a = c) ∨ ∃ b, g b = c)
    (hA : (range (connectedComponent : A → Set A)).Finite)
    (hB : (range (connectedComponent : B → Set B)).Finite) :
    ∃ hC : (range (connectedComponent : C → Set C)).Finite,
      hC.toFinset.card ≤ hA.toFinset.card + hB.toFinset.card := by
  classical
  rcases isEmpty_or_nonempty C with hE | ⟨⟨c₀⟩⟩
  · refine ⟨Set.toFinite _, ?_⟩
    simp [range_eq_empty]
  let F : Set A → Set C := fun T =>
    if h : T.Nonempty then connectedComponent (f h.choose) else connectedComponent c₀
  let G : Set B → Set C := fun T =>
    if h : T.Nonempty then connectedComponent (g h.choose) else connectedComponent c₀
  have key : range (connectedComponent : C → Set C) ⊆
      F '' range connectedComponent ∪ G '' range connectedComponent := by
    rintro _ ⟨c, rfl⟩
    rcases hcov c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine .inl ⟨_, ⟨a, rfl⟩, ?_⟩
      have h : (connectedComponent a).Nonempty := ⟨a, mem_connectedComponent⟩
      simp only [F, dif_pos h]
      exact (connectedComponent_eq ((isPreconnected_connectedComponent.image f
        hf.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩
        ⟨h.choose, h.choose_spec, rfl⟩)).symm
    · refine .inr ⟨_, ⟨b, rfl⟩, ?_⟩
      have h : (connectedComponent b).Nonempty := ⟨b, mem_connectedComponent⟩
      simp only [G, dif_pos h]
      exact (connectedComponent_eq ((isPreconnected_connectedComponent.image g
        hg.continuousOn).subset_connectedComponent ⟨b, mem_connectedComponent, rfl⟩
        ⟨h.choose, h.choose_spec, rfl⟩)).symm
  have hfin := ((hA.image F).union (hB.image G)).subset key
  refine ⟨hfin, ?_⟩
  rw [← ncard_eq_toFinset_card _ hfin, ← ncard_eq_toFinset_card _ hA,
    ← ncard_eq_toFinset_card _ hB]
  exact (ncard_le_ncard key ((hA.image F).union (hB.image G))).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_image_le hA) (ncard_image_le hB)))

/-- The image of a space with finitely many components has at most as many. -/
theorem exists_card_components_le {f : A → C} (hf : Continuous f) (hs : Surjective f)
    (hA : (range (connectedComponent : A → Set A)).Finite) :
    ∃ hC : (range (connectedComponent : C → Set C)).Finite,
      hC.toFinset.card ≤ hA.toFinset.card := by
  obtain ⟨hC, hle⟩ := exists_card_components_le_add (B := Empty) (g := Empty.elim) hf
    continuous_of_discreteTopology (fun c => Or.inl (hs c)) hA (Set.toFinite _)
  exact ⟨hC, by simpa [range_eq_empty] using hle⟩

end Canon
