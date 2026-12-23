import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Quantum dimension of a representation of a Hopf algebra

Let `U` be a Hopf algebra over a commutative ring `K` and `g` a pivotal element of `U`: a
group-like element such that the square of the antipode is conjugation by `g`. The quantum
dimension of a representation of `U` on a `K`-module that is free of finite rank is the trace of
the action of `g`.

## Main definition

* `HopfAlgebra.quantumDim g hg hS ρ`: the quantum dimension `Tr(ρ(g))` of the representation `ρ`.
-/

namespace HopfAlgebra

variable {K U V : Type*} [CommRing K] [Ring U] [HopfAlgebra K U] [AddCommGroup V] [Module K V]

/-- The quantum dimension `dim_q a = tr_q(id_a) = Tr(ρ_a(g))` of a representation
`ρ : U → End_K V` of a Hopf algebra `U` over a commutative ring `K` on a module `V` that is free of
finite rank over `K`, for a pivotal element `g` of `U`: a group-like element such that the square
of the antipode is conjugation by `g`, that is `S² x = g x S(g)`, where `S(g)` is the inverse of
`g`. In a ribbon Hopf algebra with Drinfel'd element `u` and ribbon element `v` the sources take
`g = u v⁻¹`.

See more: alekseev-grosse-schomerus-i p.33
See more: sawin-roots-of-unity p.9 -/
noncomputable def quantumDim (g : U) (_hg : IsGroupLikeElem K g)
    (_hS : ∀ x : U, antipode K (antipode K x) = g * x * antipode K g) [Module.Free K V]
    [Module.Finite K V] (ρ : U →ₐ[K] Module.End K V) : K :=
  LinearMap.trace K V (ρ g)

end HopfAlgebra
