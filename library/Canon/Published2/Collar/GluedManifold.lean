/-
The closed oriented manifold glued from two compact oriented manifolds along their boundaries.
-/
import Canon.Lemmas.Links2.Collar.ClosedGluing

/-!
# Gluing two compact manifolds along their boundaries

Two compact oriented manifolds whose boundaries are identified by an orientation-reversing
diffeomorphism are glued along it to a closed oriented manifold, for example two handlebodies to a
closed oriented 3-manifold.

## Main definition

* `Published2.Collar.gluedManifold ha hb φ hφ`: the closed oriented manifold `A ∪_φ B`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Collar

variable {E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J₂ ∞ G]
  {oF : Manifold.Orientation J₁ F} {oG : Manifold.Orientation J₂ G} {n : ℕ}
  {A : Type} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] {oA : Manifold.Orientation (𝓡 n) A}
  {B : Type} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] {oB : Manifold.Orientation (𝓡 n) B}

/-- The closed oriented manifold `A ∪_φ B` **glued from two compact oriented manifolds** along their
boundaries `F` and `G` by an orientation-reversing diffeomorphism `φ : F → G`.  The two manifolds
are given by their interiors `A` and `B` and collars `a` and `b` of their boundaries, and the glued
manifold is one that is glued from them in the sense of `Published2.Collar.IsOrientedGluing`.  There
is one, and any two are diffeomorphic by an orientation-preserving diffeomorphism that respects `A`
and `B`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.2, oriented version;
Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Corollary 6.1.2
See more: standard textbooks
Convention: the boundaries are oriented as the outer ends of their collars, and `φ` reverses these orientations. -/
def gluedManifold {a : F × ℝ → A} {b : G × ℝ → B} (ha : IsBoundaryCollar oF oA a)
    (hb : IsBoundaryCollar oG oB b) (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G) (hφ : oF.Reverses oG φ) :
    BordismB.ClosedOrientedManifold n :=
  (exists_isOrientedGluing ha hb hφ).choose

end Published2.Collar
