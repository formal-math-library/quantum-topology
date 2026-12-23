/-
The free loop space of a topological space, with the rotation action of the circle group.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

/-!
# The free loop space

The free loop space `LX` of a topological space `X` is the space of continuous maps from the
circle group `T` (the complex numbers of absolute value one) to `X`, with the compact-open
topology; the group `T` acts on it by rotating the parameter of a loop.

## Main definitions

* `TopCat.freeLoopSpace X`: the free loop space of `X` as a space with an action of `T`, an
  object of Mathlib's category `Action TopCat Circle`.
-/

universe u

open CategoryTheory

namespace TopCat

/-- The free loop space `LX = Map(T, X)` of a topological space `X`, as a space with an action of
the circle group `T`.  The underlying space consists of the continuous maps from `T` to `X` and
carries the compact-open topology (Mathlib's topology on `C(Circle, X)`).  An element `t` of `T`
acts on a loop `γ` by precomposition with the multiplication by `t`: the loop `t · γ` is
`s ↦ γ (s * t)`; each `t` acts by a continuous map.

See more: hesselholt-nikolaus-tc p.34
See more: lurie-ec3 p.69; hesselholt-nikolaus-tc p.34 -/
noncomputable def freeLoopSpace (X : TopCat.{u}) : Action TopCat.{u} Circle where
  V := TopCat.of C(Circle, X)
  ρ :=
    { toFun t := TopCat.ofHom
        ⟨fun γ => γ.comp ⟨fun s => s * t, continuous_mul_const t⟩,
          ContinuousMap.continuous_precomp _⟩
      map_one' := TopCat.hom_ext (ContinuousMap.ext fun γ =>
        ContinuousMap.ext fun s => congrArg γ (mul_one s))
      map_mul' t₁ t₂ := TopCat.hom_ext (ContinuousMap.ext fun γ =>
        ContinuousMap.ext fun s => congrArg γ (mul_assoc s t₁ t₂).symm) }

end TopCat
