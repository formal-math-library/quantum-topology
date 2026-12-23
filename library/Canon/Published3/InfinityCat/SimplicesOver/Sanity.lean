/-
Tests for the simplices over a vertex.
-/
import Canon.Published3.InfinityCat.SimplicesOver
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Tests for `Published3.simplicesOver`

* The objects over `x` are the edges that end in `x`, and the morphisms are the 2-simplices with
  last vertex `x`, from the edge `0 → 2` to the edge `1 → 2`.
* Over the first vertex of the interval there is one object, and over the second there are two.
-/

namespace Published3.SimplicesOverSanity

open CategoryTheory Simplicial Opposite AugmentedSimplexCategory

universe u

variable {C : SSet.{u}} {x : C _⦋0⦌}

/-- Property: the objects over `x` are the edges that end in `x`. -/
theorem exists_object_iff (x : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ σ : (simplicesOver x) _⦋0⦌, σ.1 = e) ↔ C.δ 0 e = x := by
  have h : inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl
  constructor
  · rintro ⟨σ, rfl⟩
    exact (congrArg (fun g => C.map (Quiver.Hom.op g) σ.1) h).symm.trans σ.2
  · exact fun he => ⟨⟨e, (congrArg (fun g => C.map (Quiver.Hom.op g) e) h).trans he⟩, rfl⟩

/-- Property: the morphisms over `x` are the 2-simplices with last vertex `x`. -/
theorem exists_morphism_iff (x : C _⦋0⦌) (t : C _⦋2⦌) :
    (∃ σ : (simplicesOver x) _⦋1⦌, σ.1 = t) ↔ C.δ 0 (C.δ 0 t) = x := by
  have h : inr' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _ rfl
  have h' : C.map (inr' ⦋1⦌ ⦋0⦌).op t = C.δ 0 (C.δ 0 t) := by
    rw [h, op_comp]
    exact Functor.map_comp_apply C _ _ _
  constructor
  · rintro ⟨σ, rfl⟩
    exact h'.symm.trans σ.2
  · exact fun he => ⟨⟨t, h'.trans he⟩, rfl⟩

/-- Property: the source of a morphism over `x` is the edge `0 → 2` of the 2-simplex. -/
theorem source_eq (σ : (simplicesOver x) _⦋1⦌) :
    ((simplicesOver x).δ 1 σ).1 = C.δ 1 (show C _⦋2⦌ from σ.1) := by
  have h : tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) = SimplexCategory.δ (1 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun g => C.map (Quiver.Hom.op g) σ.1) h

/-- Property: the target of a morphism over `x` is the edge `1 → 2` of the 2-simplex. -/
theorem target_eq (σ : (simplicesOver x) _⦋1⦌) :
    ((simplicesOver x).δ 0 σ).1 = C.δ 0 (show C _⦋2⦌ from σ.1) := by
  have h : tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun g => C.map (Quiver.Hom.op g) σ.1) h

/-- Example: over the first vertex of the interval there is only one object. -/
theorem subsingleton_first : Subsingleton
    ((simplicesOver (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) _⦋0⦌) := by
  have h : ∀ σ : (simplicesOver (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) _⦋0⦌,
      ∀ i : Fin 2, (show (Δ[1] : SSet.{0}) _⦋1⦌ from σ.1) i = 0 := fun σ i => by
    have h1 : (show (Δ[1] : SSet.{0}) _⦋1⦌ from σ.1) 1 = 0 :=
      congrArg (fun τ : (Δ[1] : SSet.{0}) _⦋0⦌ => τ 0) ((exists_object_iff _ _).1 ⟨σ, rfl⟩)
    exact le_antisymm ((SSet.stdSimplex.monotone_apply _ (Fin.le_last i)).trans h1.le)
      (Fin.zero_le _)
  refine ⟨fun σ τ => Subtype.ext ?_⟩
  exact SSet.stdSimplex.ext (n := 1) (show (Δ[1] : SSet.{0}) _⦋1⦌ from σ.1) τ.1
    fun i => (h σ i).trans (h τ i).symm

/-- Example: over the second vertex there are two objects. -/
theorem nontrivial_second : Nontrivial
    ((simplicesOver (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) _⦋0⦌) := by
  have h : ∀ θ : ⦋1⦌ ⟶ ⦋1⦌, θ.toOrderHom 1 = 1 → ∃ σ : (simplicesOver
      (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) _⦋0⦌,
        σ.1 = SSet.stdSimplex.objEquiv.symm θ := fun θ hθ =>
    (exists_object_iff _ _).2 (by
      ext i
      fin_cases i
      exact congrArg Fin.val hθ)
  obtain ⟨σ, hσ⟩ := h (𝟙 _) rfl
  obtain ⟨τ, hτ⟩ := h (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) rfl
  refine ⟨σ, τ, fun h => ?_⟩
  have h1 := hσ.symm.trans ((congrArg Subtype.val h).trans hτ)
  exact absurd (congrArg (fun ρ : (Δ[1] : SSet.{0}) _⦋1⦌ => ρ 0) h1) (by decide)

end Published3.SimplicesOverSanity
