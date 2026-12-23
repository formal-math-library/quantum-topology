import Canon.Knot.Basic
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation
import Canon.Topology.BranchedCover.BranchingIndex
import Canon.Topology.BranchedCover.Simple
import Canon.Topology.Covering.Deck

/-!
# Closed 3-manifolds as branched covers of the 3-sphere

The theorems of Alexander and of Hilden and Montesinos on the representation of closed orientable
3-manifolds as branched coverings of the 3-sphere.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HildenMontesinos

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every closed connected orientable smooth 3-manifold is a three-sheeted branched covering of
the 3-sphere over a smooth knot: off the knot it is a covering with three sheets, near each point
over the knot it has smooth coordinates in which it is `(z, t) ↦ (z ^ k, t)`, and it is the
canonical compactification of that connected covering of the complement.

Catalogue: qt-thm-w-hildenmontesinos-theorem-three-sheeted-branched
First proved or stated (we believe): Hilden (1974), Every closed orientable 3-manifold is a 3-fold branched covering space of S³ [announcement, full proof 1976]; Montesinos (1974), A representation of closed orientable 3-manifolds as 3-fold branched coverings of S³ [independently, full account 1976]; Hirsch (1974), Über offene Abbildungen auf die 3-Sphäre [independently]. -/
theorem exists_threeSheeted_branchedCover (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      (∀ x, p x ∈ K.carrier → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p K.carrier x k) ∧
      IsBranchedCoveringOverLink K.carrier p ∧ IsConnected (p ⁻¹' K.carrierᶜ) := sorry

/-- Every closed connected orientable 3-manifold is the branched covering of the 3-sphere, over a
smooth knot, of a connected three-sheeted covering `q` of the knot complement that is simple
(meridians act as transpositions) and irregular: the monodromy is all permutations of the three
sheets, the stabiliser of a sheet is not normal, `q` is not regular, and its only deck
transformation is the identity.  The points added over the knot form finitely many circles.

The manifold is given with its smooth structure, which by Moise exists and is unique.

Catalogue: qt-thm-w-hildenmontesinos-theorem-simple-irregular-3-fold
First proved or stated (we believe): Hilden (1974), Every closed orientable 3-manifold is a 3-fold branched covering space of S³ [announcement, full proof 1976]; Montesinos (1974), A representation of closed orientable 3-manifolds as 3-fold branched coverings of S³ [independently, full account 1976]; Hirsch (1974), Über offene Abbildungen auf die 3-Sphäre [independently]. -/
theorem exists_simple_irregular_threeSheeted (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSimpleBranchedCovering K p),
      IsConnected (p ⁻¹' K.carrierᶜ) ∧
      (∃ n : ℕ, Nonempty (Fin n × Circle ≃ₜ p ⁻¹' K.carrier)) ∧
      (∀ b : ↥K.carrierᶜ, Nat.card (K.carrierᶜ.restrictPreimage p ⁻¹' {b}) = 3 ∧
        Function.Surjective (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) ∧
        ∀ e : K.carrierᶜ.restrictPreimage p ⁻¹' {b},
          ¬ ((MulAction.stabilizer (Equiv.Perm (K.carrierᶜ.restrictPreimage p ⁻¹' {b})) e).comap
              (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b)).Normal) ∧
      ¬ IsNormalCovering (K.carrierᶜ.restrictPreimage p) ∧
      deckTransformations (K.carrierᶜ.restrictPreimage p) = ⊥ := sorry

/-- Every closed connected orientable smooth 3-manifold is a branched covering of the 3-sphere
over a knot with three sheets in which each point of the knot has exactly two preimages, one of
branching index 2 and one of branching index 1; the branching index at a point is determined by
the covering.

Catalogue: qt-thm-w-hildenmontesinos-covers-have-local-branching-ind
First proved or stated (we believe): Hilden (1974), Every closed orientable 3-manifold is a 3-fold branched covering space of S³ [announcement, full proof 1976]; Montesinos (1974), A representation of closed orientable 3-manifolds as 3-fold branched coverings of S³ [independently, full account 1976]; Hirsch (1974), Über offene Abbildungen auf die 3-Sphäre [independently]. -/
theorem exists_branchingIndex_two_one (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      IsBranchedCoveringOverLink K.carrier p ∧
      (∀ y ∈ K.carrier, ∃ x₁ x₂ : M, x₁ ≠ x₂ ∧ p ⁻¹' {y} = {x₁, x₂} ∧
        HasBranchingIndex ℝ p K.carrier x₁ 2 ∧ HasBranchingIndex ℝ p K.carrier x₂ 1) ∧
      ∀ x m m', HasBranchingIndex ℝ p K.carrier x m →
        HasBranchingIndex ℝ p K.carrier x m' → m = m' := sorry

/-- Alexander's theorem: every closed connected orientable 3-manifold is a finite branched
covering of the 3-sphere over a link, with a link as the preimage of the branch link and with
`(z, t) ↦ (z ^ k, t)` as the local model there.

Catalogue: qt-thm-w-alexander-s-theorem-on-branched-covers-of-the-3
First proved or stated (we believe): Alexander (1920), Note on Riemann spaces [statement of link form]; Montesinos (1972), Una nota a un teorema de Alexander [proof, as cited by Hilden 1974]. -/
theorem exists_branchedCover_over_link (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      (∃ (m : ℕ) (L' : Knot.Link (𝓡 3) M m), L'.carrier = p ⁻¹' L.carrier) ∧
      IsCoveringMapOn p L.carrierᶜ ∧ (∀ y ∉ L.carrier, Finite (p ⁻¹' {y})) ∧
      ∀ x, p x ∈ L.carrier → ∃ k, HasBranchingIndex ℝ p L.carrier x k := sorry

end HildenMontesinos
