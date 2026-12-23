/-
Statement of finite presentability of the mapping class group in genus two.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.MappingClassGroup
import Mathlib.GroupTheory.PresentedGroup

/-!
# The mapping class group of genus two: statement
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The mapping class group of a closed oriented surface of genus two, of orientation-preserving
diffeomorphisms up to isotopy, is finitely presented.

Catalogue: qt-thm-w-finite-presentability-of-the-genus-two-mapping-c
First proved or stated (we believe): Birman, Hilden (1971), On the mapping class groups of closed surfaces as covering spaces (completion of the proof); Bergau, Mennicke (1960), Über topologische Abbildungen der Brezelfläche vom Geschlecht 2 (start of the programme). -/
theorem isFinitelyPresented_mod_genus_two (Sg : ClosedOriented S 2) :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))),
      Nonempty (Mod Sg.orientation (∅ : Set S) ≃* PresentedGroup (R : Set (FreeGroup (Fin n)))) :=
  sorry

end Surface
