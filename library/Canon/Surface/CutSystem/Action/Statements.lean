/-
The mapping class group of a closed surface from the stabiliser of a cut system: statements.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.CutSystem.Action
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Finite presentability through cut systems

* `Surface.HomeoMod.isPretransitive_and_exists_coprod_lift`: mapping classes act transitively on
  cut systems, and the group is a finite extension, by generators and relators, of the
  stabiliser of any one of them.
* `Surface.HomeoMod.isFinitelyPresented`: the mapping class group is finitely presented.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- **Hatcher and Thurston.** The mapping class group of a closed oriented surface of genus
`g ≥ 1` acts transitively on cut systems.  For each cut system it is obtained from the
stabiliser by adjoining finitely many generators and finitely many relations.

Catalogue: qt-thm-w-mod-s-g-is-a-finite-extension-of-a-cut-system-st
First proved or stated (we believe): Hatcher–Thurston (1980), A presentation for the mapping class group of a closed orientable surface. -/
theorem HomeoMod.isPretransitive_and_exists_coprod_lift [CompactSpace S]
    (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    MulAction.IsPretransitive (HomeoMod Sg.orientation (∅ : Set S)) (CutSystem S g) ∧
      ∀ v : CutSystem S g, ∃ (k : ℕ) (h : Fin k → HomeoMod Sg.orientation (∅ : Set S)),
        Function.Surjective (Monoid.Coprod.lift
            (MulAction.stabilizer (HomeoMod Sg.orientation (∅ : Set S)) v).subtype
            (FreeGroup.lift h)) ∧
          (Monoid.Coprod.lift
            (MulAction.stabilizer (HomeoMod Sg.orientation (∅ : Set S)) v).subtype
            (FreeGroup.lift h)).ker.IsFinitelyNormallyGenerated := sorry

/-- The mapping class group of a closed oriented surface of genus `g ≥ 1`, by
orientation-preserving homeomorphisms up to isotopy, is finitely presented.

Catalogue: qt-thm-w-mapping-class-groups-of-closed-orientable-surfac
First proved or stated (we believe): McCool (1975), Some finitely presented subgroups of the automorphism group of a free group. -/
theorem HomeoMod.isFinitelyPresented (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    Group.IsFinitelyPresented (HomeoMod Sg.orientation (∅ : Set S)) := sorry

end Surface
