/-
The cup and the cap of the natural module of quantum `sl₂` with divided powers.
-/
import Canon.Published3.RestrictedSl2.NaturalModule

/-!
# The cup and the cap of the natural module of quantum `sl₂`

In the theory of the Jones polynomial the strands of a tangle are coloured by the natural module `V`
of quantum `sl₂`.  A minimum of a strand is coloured by a homomorphism from the trivial module to
`V ⊗ V` and a maximum by a homomorphism from `V ⊗ V` to the trivial module.

## Main definitions

* `Published3.RestrictedSl2.cup ζ`: the homomorphism from the trivial module to `V ⊗ V`.
* `Published3.RestrictedSl2.cap ζ`: the homomorphism from `V ⊗ V` to the trivial module.
-/

noncomputable section

namespace Published3.RestrictedSl2

open QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- The **cup** of the natural module `V` of quantum `sl₂`: the homomorphism from the trivial module
to `V ⊗ V` that sends `1` to the invariant vector `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`.

See more: cautis-kamnitzer-knot-homology-derived p.35 -/
def cup (ζ : kˣ) :
    𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) ⟶
      naturalModule ζ ⊗ naturalModule ζ :=
  ⟨LinearMap.toSpanSingleton k _ (cupVector k ζ), isRepHom_cupVector ζ⟩

/-- The **cap** of the natural module `V` of quantum `sl₂`: the homomorphism from `V ⊗ V` to the
trivial module that sends `v₀ ⊗ v₁` to `ζ`, `v₁ ⊗ v₀` to `-1`, and `v₀ ⊗ v₀` and `v₁ ⊗ v₁` to `0`.

See more: cautis-kamnitzer-knot-homology-derived p.35 -/
def cap (ζ : kˣ) : naturalModule ζ ⊗ naturalModule ζ ⟶
    𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) :=
  ⟨capForm k ζ, isRepHom_capForm ζ⟩

end Published3.RestrictedSl2
