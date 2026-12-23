/-
The fundamental groups of Seifert fibre spaces with boundary.
-/
import Canon.Published3.Seifert.Group
import Mathlib.Algebra.Group.Commute.Basic

/-!
# The group of a Seifert fibre space with boundary

The base of a Seifert fibre space with `n` boundary tori is a surface with `n` holes and with cone
points.  Its group has the presentation of the closed case, in which the loops `x₁, …, x_n` round
the holes take the place of `n` further cone points without a relation of their own.

## Main definitions

* `Published3.Seifert.borderedRelators`, `Published3.Seifert.BorderedGroup`: the presentation.
* `Published3.Seifert.BorderedGroup.fibre`, `Published3.Seifert.BorderedGroup.boundaryLoop`: the
  classes of a regular fibre and of the boundary circles of the base.
* `Published3.Seifert.BorderedGroup.orientationCharacter`: the orientation character of the base.
* `Published3.Seifert.BorderedGroup.boundaryHom`: the homomorphism from the group of a boundary
  torus.
* `Published3.Seifert.BorderedGroup.boundarySubgroup`: the subgroup of a boundary torus.
-/

namespace Published3.Seifert

open FreeGroup (of)

/-- The relators of the fundamental group of the Seifert fibre space with `n` boundary tori whose
base is a surface of genus `g` with `n` holes, and whose exceptional fibres have the invariants
`(α₁, β₁), …, (α_r, β_r)`.  The generators are the class `h` of a regular fibre, which is `none`,
and the generators of a closed surface with `r + n` cone points, the last `n` of which,
`x₁, …, x_n`, are now the loops round the holes.  The relations are `x⁻¹ h x = h ^ sign x` for all
generators `x`, `a_i ^ α_i h ^ β_i = 1` for the `r` cone points, and that the long relator
`a₁ ⋯ a_r x₁ ⋯ x_n [u₁, v₁] ⋯ [u_g, v_g]`, or `a₁ ⋯ a_r x₁ ⋯ x_n v₁² ⋯ v_g²`, is trivial.

See more: boyer-clay-foliations-orders-representations p.8
See more: wilkes-profinite-rigidity-seifert p.24
Convention: the relation of an exceptional fibre is `a_i ^ α_i = h ^ (-β_i)`, as for closed spaces; wider: any genus, any pairs `(α_i, β_i)`, and `n = 0` is allowed. -/
def borderedRelators (orientable : Bool) (g n : ℕ) {r : ℕ} (p : Fin r → ℕ × ℤ) :
    Set (FreeGroup (Option (Generator g (r + n) orientable))) :=
  insert (FreeGroup.map some (orbifoldWord g (r + n) orientable))
    ((Set.range fun x => (of (some x))⁻¹ * of none * of (some x) * of none ^ (-(x.sign : ℤ))) ∪
      Set.range fun i => of (some (.a (Fin.castAdd n i))) ^ (p i).1 * of none ^ (p i).2)

/-- The fundamental group of the Seifert fibre space with `n` boundary tori whose base is a surface
of genus `g` with `n` holes, and whose exceptional fibres have the invariants
`(α₁, β₁), …, (α_r, β_r)`, by its standard presentation.

See more: boyer-clay-foliations-orders-representations p.8
See more: wilkes-profinite-rigidity-seifert p.24
Convention: the relation of an exceptional fibre is `a_i ^ α_i = h ^ (-β_i)`, as for closed spaces; wider: any genus, any pairs `(α_i, β_i)`, and `n = 0` is allowed. -/
abbrev BorderedGroup (orientable : Bool) (g n : ℕ) {r : ℕ} (p : Fin r → ℕ × ℤ) : Type :=
  PresentedGroup (borderedRelators orientable g n p)

namespace BorderedGroup

variable {orientable : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ}

/-- The class `h` of a regular fibre.

See more: boyer-clay-foliations-orders-representations p.8 -/
def fibre : BorderedGroup orientable g n p := PresentedGroup.of none

/-- The class `x_j` of the `j`-th boundary circle of the base.

See more: boyer-clay-foliations-orders-representations p.8 -/
def boundaryLoop (j : Fin n) : BorderedGroup orientable g n p :=
  PresentedGroup.of (some (.a (Fin.natAdd r j)))

variable (p) in
/-- The orientation character of the base, as a homomorphism from the fundamental group of the
Seifert fibre space to `{1, -1}`: it is `-1` at the cores of the crosscaps and `1` at the other
generators, so `x⁻¹ h x = h ^ (character of x)` for every element `x` of the group.  Its kernel is
the canonical subgroup, which belongs to the orientation cover of the base.

See more: afw-3-manifold-groups p.27
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Friedl, Algebraic Topology I–VI, Lemma 17.5
See more: wilkes-profinite-rigidity-seifert p.24
Convention: the manifold whose orientation is followed is the base orbifold, and the character is composed with the projection of the groups; the Seifert fibre space itself is orientable. -/
def orientationCharacter : BorderedGroup orientable g n p →* ℤˣ :=
  PresentedGroup.toGroup (f := fun x => x.elim 1 Generator.sign) <| by
    have hf : (FreeGroup.lift fun x : Option (Generator g (r + n) orientable) =>
        x.elim 1 Generator.sign).comp (FreeGroup.map some) = FreeGroup.lift Generator.sign :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [← MonoidHom.comp_apply, hf, lift_sign_orbifoldWord]
    · simp
    · cases orientable <;> simp [Generator.sign]

/-- The class of a boundary circle of the base commutes with the class of a regular fibre. -/
theorem commute_boundaryLoop_fibre (j : Fin n) :
    Commute (boundaryLoop j : BorderedGroup orientable g n p) fibre := by
  have h := PresentedGroup.one_of_mem (rels := borderedRelators orientable g n p)
    (Set.mem_insert_of_mem _ (Or.inl ⟨.a (Fin.natAdd r j), rfl⟩))
  have hs : (Generator.a (Fin.natAdd r j) : Generator g (r + n) orientable).sign = 1 := by
    cases orientable <;> rfl
  beta_reduce at h
  rw [hs, Units.val_one, zpow_neg_one, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv,
    mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

/-- The homomorphism from the fundamental group `ℤ²` of the `j`-th boundary torus to that of the
Seifert fibre space.  The first basis vector goes to the boundary circle `x_j` of the base, the
second to the regular fibre `h`.

See more: boyer-clay-foliations-orders-representations p.8 -/
def boundaryHom (j : Fin n) : Multiplicative (Fin 2 → ℤ) →* BorderedGroup orientable g n p where
  toFun v := boundaryLoop j ^ v.toAdd 0 * fibre ^ v.toAdd 1
  map_one' := by simp
  map_mul' v w := by
    rw [toAdd_mul, Pi.add_apply, Pi.add_apply, zpow_add, zpow_add,
      ((commute_boundaryLoop_fibre j).zpow_zpow _ _).symm.mul_mul_mul_comm]

/-- The subgroup of the `j`-th boundary torus: it is generated by the boundary circle `x_j` of the
base and the regular fibre `h`.

See more: boyer-clay-foliations-orders-representations p.8 -/
def boundarySubgroup (j : Fin n) : Subgroup (BorderedGroup orientable g n p) :=
  Subgroup.closure {boundaryLoop j, fibre}

end BorderedGroup

end Published3.Seifert
