/-
Finite presentability of the mapping class group of a closed surface.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.ClassStabilizerMap
import Canon.Lemmas.GroupTheory.FreeGroup.McCool
import Canon.Surface.CutSystem.Action.Statements

/-!
# The mapping class group is finitely presented

## Main results

* `Surface.HomeoMod.isFinitelyPresented_proved`
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The mapping class group of a closed oriented surface of genus `g ≥ 1` is finitely presented.

Route: McCool's, a departure from the proof of Gervais, which compares his presentation with that of
Wajnryb for one boundary circle and reaches the closed surface by the exact sequence of Birman. No
explicit presentation is used: the group is a quotient of a class stabiliser in the automorphisms of
a free group by a finitely generated kernel (`Surface.exists_classStabilizer_hom`, where dragging a
point round loops takes the place of Birman's sequence), and the stabiliser is finitely presented by
McCool's theorem (`FreeGroup.isFinitelyPresented_classStabilizer`). -/
theorem HomeoMod.isFinitelyPresented_proved (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    Group.IsFinitelyPresented (HomeoMod Sg.orientation (∅ : Set S)) := by
  obtain ⟨n, R, Ψ, hΨ, hker⟩ := exists_classStabilizer_hom Sg hg
  have := FreeGroup.isFinitelyPresented_classStabilizer fun _ : Unit => R
  have : Group.FG Ψ.ker := (Group.fg_iff_subgroup_fg _).2 hker
  exact Group.IsFinitelyPresented.of_surjective Ψ hΨ (.of_FG Ψ.ker)

end Surface
