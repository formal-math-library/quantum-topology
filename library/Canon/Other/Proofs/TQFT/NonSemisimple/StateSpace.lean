import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory
import Canon.Other.Proofs.TQFT.UniversalConstruction

/-!
# The state spaces of the non-semisimple topological field theory

The states of a decorated surface are the cobordisms to it from the empty surface, the tests
those from it to the empty surface, paired by the invariant of the closed composite. The state
space is the universal construction of this pairing. The degree cylinders act on it and give it a
multidegree, one integer for each component.

## Main definitions

* `Canon.IsStatePairing P`: `P` pairs tests and states by the invariant of their composites.
* `Canon.decoratedStateSpace P S`: the space `V(S)`.
* `Canon.IsStateSpaceMap P M f`: `f` is the map `V(M)`.
* `Canon.multidegreePart P S k`: the part `V_k(S)`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- A candidate pairing on every decorated surface: a number for each cobordism from it to the
empty surface and each cobordism to it from the empty surface. That it is `Z(N ∘ M)` is
`IsStatePairing`. -/
abbrev StatePairing : Type 1 :=
  ∀ S : DecoratedSurface r,
    DecoratedCobordism S (DecoratedSurface.empty r) →
      DecoratedCobordism (DecoratedSurface.empty r) S → ℂ

/-- `P` is the pairing `⟨N, M⟩ = Z(N ∘ M)`: a test and a state have a composite, and on every
composite the invariant takes their value.

-/
def IsStatePairing (P : StatePairing r) : Prop :=
  ∀ S N M, (∃ C, DecoratedCobordism.IsComposite M N C) ∧
    ∀ C, DecoratedCobordism.IsComposite M N C → C.IsZValue (P S N M)

variable (P : StatePairing r)

/-- The space `V(S)` of a pairing `P`, the source's when `P` is `Z(N ∘ M)`: formal combinations of
cobordisms from the empty surface to `S`, modulo those that pair to zero with every cobordism from
`S` to the empty surface.

-/
abbrev decoratedStateSpace (S : DecoratedSurface r) : Type 1 := universalSpace (P S)

/-- `f` is the map `V(M)`: it takes the class of a state to the class of its composite with `M`.
-/
def IsStateSpaceMap {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (f : decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P T) : Prop :=
  ∀ W : DecoratedCobordism (DecoratedSurface.empty r) S,
    (∃ U, DecoratedCobordism.IsComposite W M U) ∧ ∀ U, DecoratedCobordism.IsComposite W M U →
      f (universalSpace.vector (P S) W) = universalSpace.vector (P T) U

variable (r) in
/-- The factor `q ^ (-2 r' ϕ(k))` of a function `ϕ` on the components and a multidegree `k`, with
`ϕ(k) = ∑ kᵢ ϕᵢ` and `r' = r` for odd and `r / 2` for even `r`. -/
def degreeFactor {n : ℕ} (k : Fin n → ℤ) (ϕ : Fin n → ℂ) : ℂ :=
  qPow r (-2 * (halfOrder r : ℂ) * ∑ i, (k i : ℂ) * ϕ i)

/-- The part `V_k(S)` of multidegree `k`: the vectors on which, for every function `ϕ` on the
components, the degree cylinder `Id^ϕ` acts by `q ^ (-2 r' ϕ(k))`, with `ϕ(k) = ∑ kᵢ ϕᵢ` and
`r' = r` for odd and `r / 2` for even `r`.

-/
def multidegreePart (S : DecoratedSurface r) (k : Fin S.numComponents → ℤ) :
    Submodule ℂ (decoratedStateSpace P S) where
  carrier := {x | ∀ (ϕ : Fin S.numComponents → ℂ) (M : DecoratedCobordism S S) f,
    M.IsDegreeCylinder (fun i ↦ QuotientAddGroup.mk (ϕ i)) →
      IsStateSpaceMap P M f →
        f x = degreeFactor r k ϕ • x}
  zero_mem' ϕ M f _ _ := by simp
  add_mem' hx hy ϕ M f hM hf := by rw [map_add, hx ϕ M f hM hf, hy ϕ M f hM hf, smul_add]
  smul_mem' c x hx ϕ M f hM hf := by rw [map_smul, hx ϕ M f hM hf, smul_comm]

end Canon

end
