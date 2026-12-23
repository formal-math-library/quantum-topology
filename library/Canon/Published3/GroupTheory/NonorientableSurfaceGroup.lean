import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# Fundamental groups of closed non-orientable surfaces

The Klein bottle is a square with opposite sides identified, one pair with a reflection, so that its
group has two generators and one relator. The connected sum of `m` tori and a projective plane,
which is the closed non-orientable surface with `2 m + 1` crosscaps, has a group with `2 m + 1`
generators and one relator, the product of `m` commutators and a square.

## Main definitions

* `Published3.KleinBottleGroup`: the fundamental group of the Klein bottle.
* `Published3.KleinBottleGroup.generator`: its two standard generators.
* `Published3.oddCrosscapRelator m`: the relator of the closed non-orientable surface with `2 m + 1`
  crosscaps.
-/

namespace Published3

/-- The relator `y x y x⁻¹` of the fundamental group of the Klein bottle, where `x` is the generator
`0` and `y` the generator `1`. -/
def kleinBottleRelator : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹

/-- The **fundamental group of the Klein bottle**, in its presentation with two generators `x` and
`y` and the one relation `y x y x⁻¹ = 1`, that is, `x y x⁻¹ = y⁻¹`.

See more: clay-rolfsen-ordered-groups p.10 -/
abbrev KleinBottleGroup : Type := PresentedGroup {kleinBottleRelator}

/-- The two standard generators of the fundamental group of the Klein bottle: `x` for the index `0`
and `y` for the index `1`. The first runs along the two sides of the square that are identified by a
translation, the second along the two that are identified with a reflection, and `x` reverses `y`.

See more: clay-rolfsen-ordered-groups p.10 -/
def KleinBottleGroup.generator (i : Fin 2) : KleinBottleGroup := PresentedGroup.of i

/-- The relator `[a₁, b₁] ⋯ [a_m, b_m] c²` of the fundamental group of the **closed non-orientable
surface with `2 m + 1` crosscaps**, the connected sum of `m` tori and a projective plane. The
generators `aᵢ` and `bᵢ` are those of the closed orientable surface of genus `m`, and `c` is the
generator `none`.

Original citation: Massey, Algebraic Topology.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650
Convention: the commutator is `[a, b] = a b a⁻¹ b⁻¹`; for `m = 0` the surface is the projective plane. -/
def oddCrosscapRelator (m : ℕ) : FreeGroup (Option (Fin m ⊕ Fin m)) :=
  FreeGroup.map some (SurfaceGroup.relator m) * FreeGroup.of none ^ 2

end Published3
