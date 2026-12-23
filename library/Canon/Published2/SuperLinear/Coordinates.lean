/-
The coordinate super vector space with given degrees of the basis vectors.
-/
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Coordinate super vector spaces

Let `ε : ι → ZMod 2` give a degree to each element of an index set `ι`.  The functions `ι → R` then
form a super vector space in which the basis vector at `a` has degree `ε a`.  With `m` indices of
degree `0` and `n` indices of degree `1` this is `R^(m|n)`.

## Main definitions

* `Published2.SuperLinear.coordinatePart R ε i`: the homogeneous part of degree `i`.
* `Published2.SuperLinear.coordinateSpace K ε`: the super vector space, over a field.
-/

namespace Published2.SuperLinear

variable {ι : Type*}

/-- The homogeneous part of degree `i` of the coordinate super vector space `R^ι` whose basis
vector at `a` has degree `ε a`: the vectors whose coordinates vanish at all indices of the other
degree.

See more: cdm-vassiliev-book p.470
Convention: over any commutative ring `R` and for any index set, the vectors being all functions `ι → R`; for a finite `ι` the part of degree `i` is spanned by the basis vectors of degree `i`. -/
def coordinatePart (R : Type*) [CommRing R] (ε : ι → ZMod 2) (i : ZMod 2) :
    Submodule R (ι → R) where
  carrier := {v | ∀ a, ε a ≠ i → v a = 0}
  add_mem' := fun {v w} hv hw a ha => by rw [Pi.add_apply, hv a ha, hw a ha, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv a ha => by rw [Pi.smul_apply, hv a ha, smul_zero]

private lemma isCompl_coordinatePart (R : Type*) [CommRing R] (ε : ι → ZMod 2) :
    IsCompl (coordinatePart R ε 0) (coordinatePart R ε 1) := by
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => funext fun a => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun v =>
      ⟨fun a => if ε a = 0 then v a else 0, fun a => if ε a = 0 then 0 else v a,
        fun a ha => if_neg ha, fun a ha => if_pos ((two (ε a)).resolve_right ha),
        funext fun a => ?_⟩⟩
  · rcases two (ε a) with h | h
    · exact h1 a (by rw [h]; decide)
    · exact h0 a (by rw [h]; decide)
  · by_cases h : ε a = 0 <;> simp [h]

/-- The **coordinate super vector space** `K^ι` over a field `K`, for degrees `ε a` of the basis
vectors: a vector is even when its coordinates at the indices of degree `1` vanish, and odd when
those at the indices of degree `0` vanish.

See more: cdm-vassiliev-book p.470 -/
def coordinateSpace (K : Type*) [Field K] (ε : ι → ZMod 2) : SuperVectorSpace K (ι → K) where
  part := coordinatePart K ε
  isCompl := isCompl_coordinatePart K ε

end Published2.SuperLinear
