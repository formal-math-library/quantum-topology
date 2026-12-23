/-
The Heegaard surface and the markings of a Heegaard splitting.
-/
import Canon.Manifold3.Heegaard
import Canon.Manifold3.HeegaardMarking
import Canon.TopManifold.Closed
import Canon.Surface.Basic

/-!
# Heegaard surfaces and markings

For a Heegaard splitting of an oriented three-manifold the common boundary of the two pieces is a
closed surface, and the splitting has an orientation-compatible identification with the standard
model of its genus.
-/

open scoped Manifold ContDiff
open Set

namespace Port

/-- The Heegaard surface `U ∩ V` of a splitting of a smooth oriented three-manifold is a closed
topological surface.

Catalogue: qt-thm-w-alias-isclosedtopologicalmanifold-inter -/
theorem isClosedManifold_inter {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {U V : Set M}
    (h : Manifold3.IsHeegaardSplitting g U V) :
    TopManifold.IsClosedManifold 2 ↥(U ∩ V) :=
  sorry

/-- A Heegaard splitting `(U, V)` of genus `g` of an oriented three-manifold has a marking with
respect to the orientation, and the boundary surface of the standard handlebody, with which a
marking identifies `U ∩ V`, is the standard closed orientable surface of genus `g`.

Catalogue: qt-thm-w-alias-nonempty-heegaardmarking -/
theorem exists_heegaardMarking {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {U V : Set M}
    (h : Manifold3.IsHeegaardSplitting g U V) :
    Nonempty (frontier (Manifold3.handlebody g) ≃ₜ Surface.standard g) ∧
      Nonempty (Manifold3.HeegaardMarking o g U V) :=
  sorry

end Port
