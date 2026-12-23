/-
Homotopies of vector fields on a manifold, without zeros on a given subset.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Homotopies of vector fields

Let `M` be a `C¹` manifold modelled on `I : ModelWithCorners ℝ E H`.  A vector field on `M` is a
function `u : (x : M) → TangentSpace I x`.  Vector fields without zeros are often compared only away
from a part of the manifold, such as a ball.  There are two ways to do so: one restricts the fields
to the rest of the manifold, or one allows zeros in the part that is left out.

## Main definitions

* `Published2.VectorField.HomotopicOn I A u v`: the restrictions of `u` and `v` to the subset `A`
  are homotopic through vector fields on `A` without zeros.
* `Published2.VectorField.HomotopicOutside I Z u v`: the vector fields `u` and `v` on `M` are
  homotopic through vector fields on `M` whose zeros lie in the subset `Z`.

## Implementation notes

A homotopy is a family `F t` of vector fields indexed by a real parameter; only its values for
`t ∈ [0, 1]` and on the subset matter.
-/

open scoped Manifold
open Set

namespace Published2.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two vector fields `u` and `v` on a manifold `M` are **homotopic on a subset** `A` of `M`,
through vector fields without zeros: there is a continuous family `F t`, `0 ≤ t ≤ 1`, of vector
fields on `A` that vanish at no point of `A`, with `F 0 = u` and `F 1 = v` on `A`.

See more: ozsvath-szabo-holomorphic-disks p.15
Convention: the source takes unit vector fields on a closed 3-manifold and the complement of a ball; here `M` is any manifold, `A` any subset, and the fields need not have length one. -/
def HomotopicOn (A : Set M) (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ F : ℝ → ∀ x : M, TangentSpace I x,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ A) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ 0) ∧ ∀ x ∈ A, F 0 x = u x ∧ F 1 x = v x

/-- Two vector fields `u` and `v` on a manifold `M` are **homotopic through vector fields without
zeros outside** a subset `Z` of `M`: there is a continuous family `F t`, `0 ≤ t ≤ 1`, of vector
fields on `M` whose zeros lie in `Z`, with `F 0 = u` and `F 1 = v`.

See more: standard textbooks -/
def HomotopicOutside (Z : Set M) (u v : ∀ x : M, TangentSpace I x) : Prop :=
  ∃ F : ℝ → ∀ x : M, TangentSpace I x,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x = 0 → x ∈ Z) ∧ F 0 = u ∧ F 1 = v

end Published2.VectorField
