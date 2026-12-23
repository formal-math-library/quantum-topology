/-
The quotient of hyperbolic 3-space by the group that one parabolic translation generates.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# The quotient of hyperbolic 3-space by a translation

The parabolic isometry `z ↦ z + 1` generates an infinite cyclic group of isometries of hyperbolic
3-space. Its orbit space is a complete hyperbolic 3-manifold, the simplest one with a cusp of rank
one.

## Main definitions

* `Published3.TranslationQuotient`: the orbit space.
* `Published3.TranslationQuotient.hyperbolicStructure`: its complete hyperbolic structure.
-/

open Hyperbolic Matrix

noncomputable section

namespace Published3

/-- The hyperbolic 3-manifold `H³/⟨z ↦ z + 1⟩`: the orbit space of hyperbolic 3-space, the upper
half-space `{(z, t) : z ∈ ℂ, t > 0}`, by the infinite cyclic group of isometries that the parabolic
transformation `z ↦ z + 1` generates. In it the points `(z, t)` and `(z + k, t)` are one point for
every integer `k`. Its complete hyperbolic structure is `TranslationQuotient.hyperbolicStructure`.

See more: purcell-hyperbolic-knot-theory p.101 ; purcell-hyperbolic-knot-theory p.99
Convention: the source's quotient `H³/G`, for the group `G` that the single parabolic transformation `z ↦ z + 1` generates; a horoball about its fixed point becomes a rank-1 cusp. -/
def TranslationQuotient : Type :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers (moebius ⟨!![1, 1; 0, 1], by simp⟩)) UpperHalfSpace

namespace TranslationQuotient

/-- The orbit space has the quotient topology. -/
instance : TopologicalSpace TranslationQuotient :=
  instTopologicalSpaceQuotient

/-- The complete hyperbolic structure of the orbit space `H³/⟨z ↦ z + 1⟩`: its group of isometries
is the infinite cyclic group that the parabolic transformation `z ↦ z + 1` generates, which acts
freely and properly discontinuously on hyperbolic 3-space.

See more: purcell-hyperbolic-knot-theory p.101 ; purcell-hyperbolic-knot-theory p.99
Convention: the source's complete hyperbolic structure of `H³/G`, for the group `G` that `z ↦ z + 1` generates. -/
def hyperbolicStructure : CompleteStructure TranslationQuotient where
  Γ := Subgroup.zpowers (moebius ⟨!![1, 1; 0, 1], by simp⟩)
  free := by
    rw [moebius_translation]
    exact eq_one_of_mem_zpowers_translation_of_fixed (by simp)
  properlyDiscontinuous := by
    rw [moebius_translation]
    exact finite_zpowers_translation_closedBall_inter (by simp)
  homeomorph := Homeomorph.refl _

end TranslationQuotient

end Published3
