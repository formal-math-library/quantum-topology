import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.PrTensor.Presentation.Proofs.TensPort.KanSquare
import Mathlib.CategoryTheory.Equivalence

/-!
# Weak equivalences between Kan complexes

They are homotopy equivalences, so they induce equivalences of path groupoids.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

variable {X Y : SSet.{w}}

namespace PathGroupoid

open Canon.PathGroupoid

variable {Z : SSet.{w}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- Homotopic maps induce isomorphic functors of path groupoids. -/
theorem nonempty_iso_map {u v : X ⟶ Y} (h : IsHomotopic u v) : Nonempty (map u ≅ map v) := by
  obtain ⟨H, hu, hv⟩ := h.exists_homotopy
  subst hu hv
  refine ⟨NatIso.ofComponents
    (fun a ↦ @asIso _ _ _ _ (cls (homotopyEdge H a.pt)) (IsGroupoid.all_isIso _)) fun {a b} c ↦ ?_⟩
  obtain ⟨e, rfl⟩ := cls_surjective c
  exact homotopyEdge_natural H e

/-- The functor induced by a composite. -/
theorem map_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ⋙ map g := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b c ↦ ?_
  obtain ⟨e, rfl⟩ := cls_surjective c
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The functor induced by the identity. -/
theorem map_id_eq : map (𝟙 X) = 𝟭 (PathGroupoid X) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b c ↦ ?_
  obtain ⟨e, rfl⟩ := cls_surjective c
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A weak equivalence of Kan complexes induces an equivalence of path groupoids. -/
theorem isEquivalence_map {f : X ⟶ Y} (hf : IsWeakEquivalence f) : (map f).IsEquivalence := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopy_inverse
  obtain ⟨η⟩ := nonempty_iso_map h₁
  obtain ⟨ε⟩ := nonempty_iso_map h₂
  rw [map_comp_eq, map_id_eq] at η ε
  exact (CategoryTheory.Equivalence.mk (map f) (map g) η.symm ε).isEquivalence_functor

end PathGroupoid

end BraidedDualizability.BrTensModel.Universe
