/-
The double of the first handlebody of a Heegaard splitting of the 3-sphere.
-/
import Canon.Manifold.Double
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# The double of a handlebody of a Heegaard splitting

Let the 3-sphere be the union of two handlebodies `H` and `H'` with the common boundary `Σ`.  Two
copies of `H`, the second with the opposite orientation, glued along `Σ` form a closed oriented
3-manifold, the double `H ∪_Σ -H`.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble s N i₁ i₂`: the closed oriented 3-manifold `N`
  is the double of the first handlebody of the splitting `s`, and `i₁`, `i₂` are the inclusions of
  the two copies.
-/

open scoped Manifold ContDiff
open BordismB Metric WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The closed oriented 3-manifold `N` is the **double** `H ∪_Σ -H` of the closed first handlebody
`H` of the Heegaard splitting `s`: the union of two copies of `H`, the second one with the opposite
orientation, glued along the Heegaard surface `Σ`, the boundary of `H`.  The maps `i₁` and `i₂` on
the 3-sphere are, on its part `H`, the smooth embeddings of the two copies.

Here the closed handlebody is a compact manifold `H` with boundary a surface `S`, which the map `j`
embeds in the 3-sphere (`FurtherNotions.IsFirstHandlebody`).

See more: detcherry-kalfagianni-yang-tv-volume p.11
See more: gmw-integral-bases-tqft p.10
Convention: a predicate on the inclusions of the two copies; their values off `H` are arbitrary. -/
def IsHandlebodyDouble (s : HeegaardSplitting oF g) (N : ClosedOrientedManifold 3)
    (i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier) : Prop :=
  ∃ (S : ClosedOrientedManifold 2) (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier)
    (H : BordismB (ClosedOrientedManifold.empty 2) S)
    (j : H.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    FurtherNotions.IsFirstHandlebody s e H j ∧
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₁ ∘ j) ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (i₂ ∘ j) ∧
      Manifold.IsDouble H.orientation N.orientation (i₁ ∘ j) (i₂ ∘ j)

end ComparisonTheorems.SkeinHermitianForm
