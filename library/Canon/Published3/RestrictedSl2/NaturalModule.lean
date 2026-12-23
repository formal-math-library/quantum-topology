/-
The natural module of quantum `sl₂` with divided powers.
-/
import Canon.Lemmas.Links3.RestrictedSl2.NaturalTilting

/-!
# The natural module of quantum `sl₂` with divided powers

Let `ζ` be a unit of a field `k`.  Lusztig's form of the quantum group of `sl₂`, with the divided
powers `E^(r)`, `F^(r)` and with the parameter `q = ζ`, acts on the column vectors of length two.
This is the module that colours a strand of a tangle in the theory of the Jones polynomial.

## Main definitions

* `Published3.RestrictedSl2.naturalModule ζ`: the natural module `V`.
* `Published3.RestrictedSl2.naturalTilting ζ`: the natural module in the category of tilting
  modules.
-/

noncomputable section

namespace Published3.RestrictedSl2

open QuantumGroup

universe u

variable {k : Type u} [Field k]

/-- The natural module `V` of quantum `sl₂` at the parameter `ζ`: the two-dimensional module with a
basis `v₀`, `v₁` on which the quantum group acts by `E v₀ = 0`, `E v₁ = v₀`, `F v₀ = v₁`,
`F v₁ = 0`, `K v₀ = ζ v₀` and `K v₁ = ζ⁻¹ v₁`.  The divided powers `E^(r)` and `F^(r)` with `r ≥ 2`
act by `0`.

See more: khovanov-functor-valued-tangles p.2
See more: gjs-finiteness-skein-modules p.17
See more: cautis-kamnitzer-knot-homology-derived p.35
Convention: the quantum group is Lusztig's form with divided powers at any unit `ζ` of a field, which for `ζ` not a root of unity is the algebra of the sources; `V` is the space of column vectors; the second source prints `F v₁ = v₀` where our formalisation has `F v₁ = 0`. -/
def naturalModule (ζ : kˣ) :
    Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) where
  V := Fin 2 → k
  ρ := naturalAction k ζ

variable [Algebra ℚ k]

/-- The natural module of quantum `sl₂` as an object of the category of tilting modules.

See more: standard notion (Andersen, Tensor products of quantized tilting modules) -/
def naturalTilting (ζ : kˣ) : (Tilting.isTilting (CartanDatum.typeA 1) ζ).FullSubcategory :=
  ⟨naturalModule ζ, isTilting_naturalAction ζ⟩

end Published3.RestrictedSl2
