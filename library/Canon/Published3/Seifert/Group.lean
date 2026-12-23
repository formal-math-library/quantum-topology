/-
The fundamental groups of closed Seifert fibre spaces.
-/
import Canon.Published3.Seifert.Orbifold

/-!
# The group of a closed Seifert fibre space

The standard presentation of the fundamental group of the closed Seifert fibre space that is given
by an integer `b`, the surface under its base orbifold and the Seifert invariants
`(α₁, β₁), …, (α_r, β_r)` of the exceptional fibres, and its projection onto the group of the base.

## Main definitions

* `Published3.Seifert.seifertRelators`, `Published3.Seifert.SeifertGroup`: the presentation.
* `Published3.Seifert.toOrbifold`: the projection onto the orbifold fundamental group of the base.
-/

namespace Published3.Seifert

open FreeGroup (of)

/-- The relators of the fundamental group of the Seifert fibre space with the invariants
`(b, Σ; (α₁, β₁), …, (α_r, β_r))`, in the generators `x` of the orbifold fundamental group of the
base and the generator `h` of a regular fibre, which is `none`: the relations are
`x⁻¹ h x = h ^ sign x`, `a_i ^ α_i h ^ β_i = 1` and that the long relator of the orbifold
fundamental group is `h ^ b`.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the surface Σ is given by its orientability and its genus; wider: the source's 0 < β_i < α_i, coprime, is dropped. -/
def seifertRelators (orientable : Bool) (g : ℕ) (b : ℤ) {r : ℕ} (p : Fin r → ℕ × ℤ) :
    Set (FreeGroup (Option (Generator g r orientable))) :=
  insert (FreeGroup.map some (orbifoldWord g r orientable) * of none ^ (-b))
    ((Set.range fun x => (of (some x))⁻¹ * of none * of (some x) * of none ^ (-(x.sign : ℤ))) ∪
      Set.range fun i => of (some (.a i)) ^ (p i).1 * of none ^ (p i).2)

/-- The fundamental group of the closed Seifert fibre space with the invariants
`(b, Σ; (α₁, β₁), …, (α_r, β_r))`, by its standard presentation.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the surface Σ is given by its orientability and its genus; wider: the source's 0 < β_i < α_i, coprime, is dropped. -/
abbrev SeifertGroup (orientable : Bool) (g : ℕ) (b : ℤ) {r : ℕ} (p : Fin r → ℕ × ℤ) : Type :=
  PresentedGroup (seifertRelators orientable g b p)

variable {orientable : Bool} {g r : ℕ}

/-- The quotient map from the fundamental group of a Seifert fibre space onto the orbifold
fundamental group of its base, which kills the regular fibre.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def toOrbifold (b : ℤ) (p : Fin r → ℕ × ℤ) :
    SeifertGroup orientable g b p →* OrbifoldGroup orientable g fun i => (p i).1 :=
  PresentedGroup.toGroup (f := fun x => x.elim 1 PresentedGroup.of) <| by
    have hf : (FreeGroup.lift fun x : Option (Generator g r orientable) =>
        x.elim 1 PresentedGroup.of).comp (FreeGroup.map some) =
          PresentedGroup.mk (orbifoldRelators orientable g fun i => (p i).1) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · have h := PresentedGroup.one_of_mem (rels := orbifoldRelators orientable g fun i => (p i).1)
        (Set.mem_insert _ _)
      rw [map_mul, ← MonoidHom.comp_apply, hf, h]
      simp
    · simp
    · have h := PresentedGroup.one_of_mem (rels := orbifoldRelators orientable g fun i => (p i).1)
        (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      simpa [PresentedGroup.of] using h

end Published3.Seifert
