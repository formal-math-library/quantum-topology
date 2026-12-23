/-
Subordinate triangulations and their layerings.
-/
import Canon.ThreeDIndex.Subordinate

/-!
# What subordination provides

A subordinate triangulation comes with ideal vertices of its lifts that fill the canonical cells,
and the lifts laid on a 2-cell have their vertices there.

## Main results

* `SpineCalculus.exists_isFilled_of_isSubordinate`: the vertices that fill the canonical cells.
* `SpineCalculus.injective_and_range_subset_of_isLayered`: the vertices of the lifts laid down.
-/

noncomputable section

open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold MatrixGroups

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- The lifts of a subordinate triangulation have ideal vertices that fill the canonical cells. -/
theorem exists_isFilled_of_isSubordinate (h : T.IsSubordinate S) :
    ∃ (k : ℕ) (g : Fin k → SL(2, ℂ)) (v : T.Lift S → Fin 4 → OnePoint ℂ),
      S.IsEqualVolumeSystem g ∧ (∀ L : T.Lift S, L.HasIdealVertices (v L)) ∧
        IsFilled v {P | S.IsCanonicalCell g P} := by
  obtain ⟨-, k, g, v, hv⟩ := h
  exact ⟨k, g, v, by tauto⟩

/-- A lift glued along two of its sides onto two sides of a triangulated polygon has four
different vertices, all of them on the polygon. -/
theorem injective_and_range_subset_of_isGluedSide {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {F : Set (OnePoint ℂ)} {X : Set (T.Lift S × Fin 4)} (hX : IsPolygonTriangulation v F X)
    {L : T.Lift S} {s s' : T.Lift S × Fin 4} {a a' : Fin 4} (hs : s ∈ X) (hs' : s' ∈ X)
    (hne : a ≠ a') (ha : IsGluedSide v s (L, a)) (ha' : IsGluedSide v s' (L, a')) :
    Function.Injective (v L) ∧ Set.range (v L) ⊆ F := by
  obtain ⟨-, hinj, hcard, -⟩ := hX
  have hss : s ≠ s' := by
    rintro rfl
    exact hne (ha.2.1.symm.trans ha'.2.1)
  have hA := hcard s hs
  have hA' := hcard s' hs'
  rw [ha.2.2] at hA
  rw [ha'.2.2] at hA'
  have hoff : ∀ {c : Fin 4}, (sideVertices v (L, c)).ncard = 3 →
      Set.InjOn (v L) {i | i ≠ c} := fun {c} h => by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.toFinite _)
    rw [show {i : Fin 4 | i ≠ c} = {c}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h
  have hpair : v L a ≠ v L a' := fun e => hss <| hinj hs hs' <| by
    rw [ha.2.2, ha'.2.2]
    ext z
    constructor <;> rintro ⟨i, hi, rfl⟩
    · by_cases h : i = a'
      exacts [⟨a, hne, h ▸ e⟩, ⟨i, h, rfl⟩]
    · by_cases h : i = a
      exacts [⟨a', hne.symm, h ▸ e.symm⟩, ⟨i, h, rfl⟩]
  refine ⟨fun i j e => ?_, ?_⟩
  · by_contra hij
    have hia : i = a ∨ j = a := not_and_or.1 (fun h => hij (hoff hA.2 h.1 h.2 e)) |>.imp
      not_ne_iff.1 not_ne_iff.1
    have hia' : i = a' ∨ j = a' := not_and_or.1 (fun h => hij (hoff hA'.2 h.1 h.2 e)) |>.imp
      not_ne_iff.1 not_ne_iff.1
    rcases hia with rfl | rfl <;> rcases hia' with h | h
    exacts [hne h, hpair (h ▸ e), hpair (h ▸ e.symm), hne h]
  · rintro _ ⟨i, rfl⟩
    by_cases h : i = a
    · exact hA'.1 ⟨i, h ▸ hne, rfl⟩
    · exact hA.1 ⟨i, h, rfl⟩

/-- The lifts of a layering have four different vertices on the 2-cell. -/
theorem injective_and_range_subset_of_isLayered {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {F : Set (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (hl : IsLayered v F X l Y) : ∀ L ∈ l, Function.Injective (v L) ∧ Set.range (v L) ⊆ F := by
  induction hl with
  | nil => simp
  | cons hX hs hs' hne ha ha' _ ih =>
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact injective_and_range_subset_of_isGluedSide hX hs hs' hne ha ha'
    · exact ih M hM

end SpineCalculus

end
