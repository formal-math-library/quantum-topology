/-
Tests for dominating families.
-/
import Canon.TensorCat.Dominates
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Tests: dominating families

* All objects together dominate; it is enough to reach the identities.
* The line dominates the finite-dimensional spaces over `ℚ`, though few morphisms factor through it.
* Over vector spaces over `ℚ` the plane is dominated by the line, whereas no objects at all, and
  the zero object alone, do not dominate.
-/

noncomputable section

namespace TensorCat.DominatesTest

open CategoryTheory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : Type*} (S : J → C)

/-- The family of all objects dominates. -/
theorem dominates_id : Dominates k (id : C → C) :=
  fun X _ f => Submodule.subset_span ⟨X, 𝟙 X, f, (Category.id_comp f).symm⟩

/-- A family dominates as soon as every identity is a combination of morphisms through it. -/
theorem dominates_iff_id :
    Dominates k S ↔ ∀ X : C, 𝟙 X ∈
      Submodule.span k {g : X ⟶ X | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), g = a ≫ b} := by
  refine ⟨fun h X => h X X _, fun h X Y f => ?_⟩
  have h1 := Submodule.mem_map_of_mem (f := Linear.rightComp k X f) (h X)
  rw [Submodule.map_span] at h1
  have h2 : Linear.rightComp k X f (𝟙 X) = f := Category.id_comp f
  rw [h2] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨j, a, b, rfl⟩, rfl⟩
  exact ⟨j, a, b ≫ f, Category.assoc a b f⟩

/-- The line over `ℚ`. -/
abbrev line (_ : Unit) : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The identity of the plane is a combination of two morphisms through the line. -/
theorem plane_through_line :
    𝟙 (ModuleCat.of ℚ (ℚ × ℚ)) ∈ Submodule.span ℚ
      {g : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) |
        ∃ (j : Unit) (a : _ ⟶ line j) (b : line j ⟶ _), g = a ≫ b} := by
  have e : 𝟙 (ModuleCat.of ℚ (ℚ × ℚ)) =
      ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) +
        ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) := by
    ext <;> simp
  rw [e]
  exact add_mem
    (Submodule.subset_span ⟨(), ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ),
      ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ), rfl⟩)
    (Submodule.subset_span ⟨(), ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ),
      ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ), rfl⟩)

/-- No objects at all do not dominate, and neither does the zero object alone. -/
theorem not_dominates :
    ¬ Dominates ℚ (fun e : Empty => (e.elim : ModuleCat.{0} ℚ)) ∧
      ¬ Dominates ℚ (fun _ : Unit => ModuleCat.of ℚ (Fin 0 → ℚ)) := by
  have key : ∀ {J : Type} (S : J → ModuleCat.{0} ℚ),
      (∀ (j : J) (x : S j), x = 0) → ¬ Dominates ℚ S := by
    intro J S hS h
    have h0 : (Submodule.span ℚ {g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ |
        ∃ (j : J) (a : _ ⟶ S j) (b : S j ⟶ _), g = a ≫ b}) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, a, b, rfl⟩
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change b.hom (a.hom x) = 0
      rw [hS j (a.hom x), map_zero]
    have h1 := h0 (h _ _ (𝟙 (ModuleCat.of ℚ ℚ)))
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero (α := ℚ)
      (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h1)
  exact ⟨key _ fun e => e.elim, key _ fun _ x => funext fun i => i.elim0⟩

/-- The line dominates the finite-dimensional vector spaces over `ℚ`. -/
theorem dominates_line :
    Dominates ℚ (fun _ : Unit => FGModuleCat.of.{0} ℚ ℚ) := by
  rw [dominates_iff_id]
  intro V
  let b := Module.finBasis ℚ V
  have e : 𝟙 V = ∑ i, (FGModuleCat.ofHom (b.coord i) ≫
      FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (b i)) : V ⟶ V) := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hsum : ∀ g : Fin (Module.finrank ℚ V) → (V ⟶ V), (∑ i, g i).hom = ∑ i, (g i).hom :=
      fun g => (ModuleCat.isFG ℚ).ι.map_sum g Finset.univ
    rw [hsum]
    simp [ModuleCat.hom_sum]
    exact (b.sum_repr x).symm
  rw [e]
  exact sum_mem fun i _ => Submodule.subset_span ⟨(), _, _, rfl⟩

end TensorCat.DominatesTest

end
