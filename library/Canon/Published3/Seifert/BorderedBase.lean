import Canon.Published3.Seifert.BorderedGroup
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The base of a Seifert fibre space with boundary

* `Published3.Seifert.BorderedGroup.toOrbifold`: the projection of the fundamental group of a
  Seifert fibre space with boundary onto the orbifold fundamental group of its base.
-/

namespace Published3.Seifert.BorderedGroup

variable {orientable : Bool} {g n r : ℕ}

/-- The orders of the loops round the cone points and the `n` holes of the base: the order `α_i` of
a cone point, and `0` for a hole, as the loop round a hole satisfies no relation of its own. -/
def baseOrders (p : Fin r → ℕ × ℤ) (n : ℕ) : Fin (r + n) → ℕ :=
  Fin.append (fun i => (p i).1) fun _ => 0

/-- The projection of the fundamental group of the Seifert fibre space with `n` boundary tori onto
the **orbifold fundamental group of its base**, which kills the class `h` of a regular fibre.

The base is a surface with `n` holes and with a cone point of order `α_i` for every exceptional
fibre. Its group is presented like that of a closed surface with `r + n` cone points, but without a
relation for the loops round the holes.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def toOrbifold (p : Fin r → ℕ × ℤ) :
    BorderedGroup orientable g n p →* OrbifoldGroup orientable g (baseOrders p n) :=
  PresentedGroup.toGroup (f := fun x => x.elim 1 PresentedGroup.of) <| by
    have hf : (FreeGroup.lift fun x : Option (Generator g (r + n) orientable) =>
        x.elim 1 PresentedGroup.of).comp (FreeGroup.map some) =
          PresentedGroup.mk (orbifoldRelators orientable g (baseOrders p n)) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [← MonoidHom.comp_apply, hf]
      exact PresentedGroup.one_of_mem (Set.mem_insert _ _)
    · simp
    · have h := PresentedGroup.one_of_mem (rels := orbifoldRelators orientable g (baseOrders p n))
        (Set.mem_insert_of_mem _ ⟨Fin.castAdd n i, rfl⟩)
      have hi : baseOrders p n (Fin.castAdd n i) = (p i).1 := Fin.append_left _ _ _
      simpa [PresentedGroup.of, hi] using h

end Published3.Seifert.BorderedGroup
