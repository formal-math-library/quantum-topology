import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.CoordinateRing

/-!
# Generic values of `h¹ - h⁰` on sets of representations in `SU(2)`

Let `Γ` be a group, in the applications the fundamental group of a closed 3-manifold `M`, so that
the representations `ρ : Γ → SU(2)` are the holonomies of the flat `SU(2)` connections on `M`.
On a set `S` of representations the number `h¹(ρ) - h⁰(ρ)` has generic values: the values that it
takes on a whole non-empty relatively Zariski-open subset of an irreducible component of `S`.
Values taken only at special points do not count.

Half of the largest generic value on `S` is `SU2Rep.halfGenericMax S`. For the set `S` of the
flat connections with a given value of the Chern–Simons functional, this is the number that the
semiclassical approximation proposes for the exponent of `r` in the contribution of `S` to the
quantum invariant `Z_r(M)`. For the set of all representations it is half of the largest generic
value of `h¹ - h⁰` on the irreducible components of the real algebraic set `Hom(Γ, SU(2))`.
-/

namespace SU2Rep

open Matrix

open scoped Topology

noncomputable section

variable {Γ : Type*} [Group Γ]

/-- The generic values of `h¹ - h⁰` on a set `S` of representations of `Γ` in `SU(2)`: the
integers `c` for which some irreducible component `C` of `S`, a maximal irreducible subset of `S`
for the Zariski topology of the real algebraic set `Hom(Γ, SU(2))`, has a non-empty relatively
Zariski-open subset `U ∩ C` on which `h¹(ρ) - h⁰(ρ) = c`. -/
def genericValues (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : Set ℤ :=
  {c | ∃ C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
    Maximal (fun D => D ⊆ S ∧
      @IsIrreducible _ (AlgebraicSet.zariskiTopology (coordinateRing Γ)) D) C ∧
    ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
      IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U ∧
        (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c}

/-- Half of the generic maximum of `h¹ - h⁰` on a set `S` of representations of `Γ` in `SU(2)`:
half of the largest value that `h¹(ρ) - h⁰(ρ)` takes on a non-empty relatively Zariski-open
subset of an irreducible component of `S`. It is defined as the supremum of the halves of the
generic values on `S`, which is their maximum when `Γ` is finitely generated and `S` is not
empty.

See more: ohtsuki-problems-invariants p.106
Convention: a flat connection stands for its holonomy ρ : Γ → SU(2), and M_j for a set S of these; a value assumed on a Zariski open subset is one taken on all of a non-empty open subset of an irreducible component of S; max is sSup: 0 if no such value or no bound (not so if Γ is finitely generated, S ≠ ∅).
-/
def halfGenericMax (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : ℝ :=
  sSup ((fun c : ℤ => (c : ℝ) / 2) '' genericValues S)

end

end SU2Rep
