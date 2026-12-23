/-
Small isotopic translates of the circles of a Heegaard diagram.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# Small isotopic translates

Heegaard diagrams with several families of circles often have to use a circle twice.  The second
copy is then moved by a small isotopy away from the basepoints, so that it becomes transverse to the
first one and meets it in two points, which cancel.

## Main definitions

* `Published2.IsSmallTranslate avoid c c'`: the circle `c'` is a small isotopic translate of the
  circle `c` off the set `avoid`.
* `Published2.AreSmallTranslates avoid γ γ'`: every circle `γ' i` is a small isotopic translate of
  the circle `γ i` off `avoid` and the other circles.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}

/-- The circle `c'` on the surface `S` is a *small isotopic translate* of the circle `c`, off the
set `avoid`, for instance the set of the basepoints: both are smoothly embedded circles, `c` can be
moved to `c'` by an isotopy that never meets `avoid`, and the two circles meet in a pair of
cancelling transverse points.  This means that they have exactly two points in common, and cross
there with opposite signs.

See more: ozsvath-szabo-holomorphic-disks p.79 ; ozsvath-szabo-holomorphic-disks-three p.50
Convention: an isotopy counts as small when it avoids `avoid`; it is not asked that it be Hamiltonian for some area form, so the two bigons between `c` and `c'` may have different areas. -/
structure IsSmallTranslate (avoid : Set S) (c c' : Circle → S) : Prop where
  /-- Both circles are smoothly embedded. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c'
  /-- An isotopy off `avoid` moves the first circle to the second. -/
  isotopic : IsSmoothCircleIsotopy avoid (fun _ : Fin 1 => c) fun _ : Fin 1 => c'
  /-- The circles cross exactly twice, with opposite signs. -/
  crossings : ∃ p q : Circle × Circle, {r : Circle × Circle | c r.1 = c' r.2} = {p, q} ∧
    crossingSign c c' p.1 p.2 = 1 ∧ crossingSign c c' q.1 q.2 = -1

/-- The circles `γ' i` on the surface `S` are *small isotopic translates* of the circles `γ i`, off
the set `avoid`: for every `i` the circle `γ' i` is a small isotopic translate of `γ i` off `avoid`
and off all other circles of the two families.

See more: ozsvath-szabo-holomorphic-disks p.79 ; ozsvath-szabo-holomorphic-disks-three p.50
Convention: the isotopies are small in the sense that each of them avoids the other circles. -/
def AreSmallTranslates (avoid : Set S) (γ γ' : Fin n → Circle → S) : Prop :=
  ∀ i, IsSmallTranslate (avoid ∪ ⋃ j ≠ i, (range (γ j) ∪ range (γ' j))) (γ i) (γ' i)

end Published2
