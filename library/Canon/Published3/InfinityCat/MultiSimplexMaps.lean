/-
Inert, active and cellular maps of multi-simplices.
-/
import Canon.InfinityCat.DeltaMonoidal
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Inert, active and cellular maps of multi-simplices

A multi-simplex is an object `I = ([i₁], …, [iₙ])` of the `n`-fold product `Δⁿ` of the simplex
category.  Three classes of maps between multi-simplices are used for algebras with `n`
compatible multiplications and their iterated bimodules: the inert maps, which pick out a part
of a multi-simplex, the active maps, which multiply, and the cellular maps, over which a
composite algebra is determined.

## Main definitions

* `Published3.MultiSimplex.inert n`: the inert maps.
* `Published3.MultiSimplex.active n`: the active maps.
* `Published3.MultiSimplex.cellular n`: the cellular maps.
-/

open CategoryTheory

namespace Published3.MultiSimplex

/-- The class of *inert* maps of multi-simplices: a map is inert if each of its `n` components
is the inclusion of an interval of consecutive vertices, `i ↦ f 0 + i`.  A map in the opposite
of `Δⁿ` is inert if its opposite is, that is if it lies in `(inert n).op`.

Convention: the source has `n = 1`; for every `n` the condition is asked of each component.

See more: gepner-haugseng-enriched p.19 -/
def inert (n : ℕ) : MorphismProperty (Fin n → SimplexCategory) :=
  fun _ _ f => ∀ k, InfinityCat.IsInertMap (f k)

/-- The class of *active* maps of multi-simplices: a map is active if each of its `n`
components sends the first vertex to the first vertex and the last vertex to the last vertex.

Convention: the source has `n = 1`; for every `n` the condition is asked of each component.

See more: gepner-haugseng-enriched p.19 -/
def active (n : ℕ) : MorphismProperty (Fin n → SimplexCategory) :=
  fun _ _ f => ∀ k, InfinityCat.IsActiveMap (f k)

/-- The class of *cellular* maps of multi-simplices: a map is cellular if each of its `n`
components sends consecutive vertices to equal or consecutive vertices, so that it leaves out
no vertex between two of its values.

See more: standard textbooks -/
def cellular (n : ℕ) : MorphismProperty (Fin n → SimplexCategory) :=
  fun _ _ f => ∀ k, InfinityCat.IsCellularMap (f k)

end Published3.MultiSimplex
