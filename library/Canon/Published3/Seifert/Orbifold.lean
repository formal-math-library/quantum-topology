/-
The orbifold fundamental groups of closed two-dimensional orbifolds with cone points.
-/
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.PresentedGroup

/-!
# The group of a closed orbifold with cone points

The standard presentation of the orbifold fundamental group of a closed surface with cone points,
the base orbifold of a closed Seifert fibre space, and its orientation character.  The underlying
surface is recorded by its orientability, a Boolean, and its genus, which is the number of crosscaps
if it is not orientable.

## Main definitions

* `Published3.Seifert.Generator`, `Published3.Seifert.Generator.sign`: the generators and their
  signs.
* `Published3.Seifert.orbifoldWord`, `Published3.Seifert.orbifoldRelators`: the relators.
* `Published3.Seifert.OrbifoldGroup`: the orbifold fundamental group.
* `Published3.Seifert.orientationCharacter`: the homomorphism to `{1, -1}` with the kernel of the
  classes that preserve the orientation.
-/

namespace Published3.Seifert

open FreeGroup (of)

/-- The generators of the orbifold fundamental group of a closed surface of genus `g` with `r` cone
points: `a_i` for every cone point and, for an orientable surface, `u_j` and `v_j` for every
handle, for a surface that is not orientable, `v_j` for every crosscap.

See more: wilkes-profinite-rigidity-seifert p.24 -/
inductive Generator (g r : ℕ) : Bool → Type
  /-- The loop `a_i` round a cone point. -/
  | a {orientable : Bool} (i : Fin r) : Generator g r orientable
  /-- The first loop `u_j` of a handle. -/
  | u (j : Fin g) : Generator g r true
  /-- The second loop `v_j` of a handle, or the core `v_j` of a crosscap. -/
  | v {orientable : Bool} (j : Fin g) : Generator g r orientable

/-- The sign of a generator `x`, for which the class `h` of a regular fibre satisfies
`x⁻¹ h x = h ^ sign x`: it is `-1` for the cores `v_j` of the crosscaps, along which the orientation
of the surface changes, and `1` for all other generators.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def Generator.sign {g r : ℕ} : {orientable : Bool} → Generator g r orientable → ℤˣ
  | _, .a _ => 1
  | _, .u _ => 1
  | true, .v _ => 1
  | false, .v _ => -1

/-- The long relator of the orbifold fundamental group: `a₁ ⋯ a_r [u₁, v₁] ⋯ [u_g, v_g]` for an
orientable surface and `a₁ ⋯ a_r v₁² ⋯ v_g²` for one that is not.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the commutator `[u, v]` is `u v u⁻¹ v⁻¹`. -/
def orbifoldWord (g r : ℕ) : (orientable : Bool) → FreeGroup (Generator g r orientable)
  | true => (List.ofFn fun i : Fin r => of (.a i)).prod *
      (List.ofFn fun j : Fin g => of (.u j) * of (.v j) * (of (.u j))⁻¹ * (of (.v j))⁻¹).prod
  | false => (List.ofFn fun i : Fin r => of (.a i)).prod *
      (List.ofFn fun j : Fin g => of (.v j) ^ 2).prod

/-- The relators of the orbifold fundamental group of a closed surface with cone points of the
orders `α₁, …, α_r`: the powers `a_i ^ α_i` and the long relator.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the surface is given by its orientability and its genus; wider: the orders may be any natural numbers. -/
def orbifoldRelators (orientable : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) :
    Set (FreeGroup (Generator g r orientable)) :=
  insert (orbifoldWord g r orientable) (Set.range fun i => of (.a i) ^ α i)

/-- The orbifold fundamental group of the closed orbifold whose underlying surface has the given
orientability and the genus `g`, with cone points of the orders `α₁, …, α_r`.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the surface is given by its orientability and its genus; wider: the orders may be any natural numbers. -/
abbrev OrbifoldGroup (orientable : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : Type :=
  PresentedGroup (orbifoldRelators orientable g α)

variable {orientable : Bool} {g r : ℕ}

/-- The signs multiply to `1` along the long relator. -/
theorem lift_sign_orbifoldWord :
    FreeGroup.lift Generator.sign (orbifoldWord g r orientable) = 1 := by
  cases orientable <;>
    simp [orbifoldWord, map_list_prod, List.map_ofFn, Function.comp_def, Generator.sign]

/-- The orientation character of the orbifold fundamental group: the homomorphism to `{1, -1}` whose
value on a generator is its sign.  An element has the value `1` if it preserves the orientation.

See more: wilkes-profinite-rigidity-seifert p.24
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 17.5
Convention: it is given by its values on the standard generators; the loops round cone points preserve the orientation. -/
def orientationCharacter (α : Fin r → ℕ) : OrbifoldGroup orientable g α →* ℤˣ :=
  PresentedGroup.toGroup (f := Generator.sign) <| by
    rintro w (rfl | ⟨i, rfl⟩)
    · exact lift_sign_orbifoldWord
    · cases orientable <;> simp [Generator.sign]

end Published3.Seifert
