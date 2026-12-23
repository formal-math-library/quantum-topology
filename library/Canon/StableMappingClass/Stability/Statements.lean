/-
Homological stability of mapping class groups of surfaces: statement.
-/
import Canon.StableMappingClass.Stability
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Homological stability of mapping class groups: statement

Harer's theorem: gluing on a torus with two boundary circles and gluing on a disc induce
isomorphisms on integral homology in a range of degrees that grows with the genus.
-/

open scoped Manifold ContDiff
open CategoryTheory

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S₁ : Type} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁]
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀]
  (o : Manifold.Orientation (𝓡∂ 2) S) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
  (o₀ : Manifold.Orientation (𝓡 2) S₀) {g : ℕ}

/-- **Homological stability of mapping class groups (Harer).**  Let `S`, `S₁` be oriented
surfaces of type `(g, 1)`, `(g + 1, 1)` and `S₀` a closed one of genus `g`.  One gets `S₁` from
`S` by gluing on a torus with two boundary circles and `S₀` by gluing on a disc; each such
gluing induces one homomorphism of mapping class groups, and this is an isomorphism on `H_i`
with integer coefficients whenever `3 i ≤ g - 3`.

Convention: surfaces are types of the lowest universe, as integral group homology asks; the inequality `3 i ≤ g - 3` of integers is written `3 * i + 3 ≤ g`.
Catalogue: qt-thm-w-step-harer-stability -/
theorem homologicalStability (hS : Surface.IsOfType S g 1 0)
    (hS₁ : Surface.IsOfType S₁ (g + 1) 1 0) (hS₀ : Surface.IsOfType S₀ g 0 0) :
    ((∃ e : S → S₁, IsGluingOn o o₁ e 1 2) ∧
      ∀ e : S → S₁, IsGluingOn o o₁ e 1 2 →
        (∃! φ, IsExtensionHom o o₁ e φ) ∧
        ∀ φ, IsExtensionHom o o₁ e φ → ∀ i : ℕ, 3 * i + 3 ≤ g →
          IsIso (groupHomology.map (A := Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ)
            (B := Rep.trivial ℤ (Surface.Mod o₁ (∅ : Set S₁)) ℤ) φ (𝟙 _) i)) ∧
    ((∃ e : S → S₀, IsGluingOn o o₀ e 0 1) ∧
      ∀ e : S → S₀, IsGluingOn o o₀ e 0 1 →
        (∃! φ, IsExtensionHom o o₀ e φ) ∧
        ∀ φ, IsExtensionHom o o₀ e φ → ∀ i : ℕ, 3 * i + 3 ≤ g →
          IsIso (groupHomology.map (A := Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ)
            (B := Rep.trivial ℤ (Surface.Mod o₀ (∅ : Set S₀)) ℤ) φ (𝟙 _) i)) := sorry

end StableMappingClass
