/-
The homomorphism from the group of a Seifert fibre space with boundary to that of a Dehn filling.
-/
import Canon.Published3.Seifert.BorderedGroup
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Dehn fillings of Seifert fibre spaces

A solid torus glued to every boundary torus of a Seifert fibre space gives a closed manifold.  If no
fibre bounds a meridian disc, the fibration extends, and the cores of the solid tori are fibres with
Seifert invariants of their own.

## Main definition

* `Published3.Seifert.BorderedGroup.toFilling`: the homomorphism of the fundamental groups.
-/

namespace Published3.Seifert.BorderedGroup

variable {orientable : Bool} {g n r : ℕ}

/-- The homomorphism from the group of a Seifert fibre space with boundary to the group of the
closed Seifert fibre space that arises when a solid torus is glued to every boundary torus, so that
`x_j ^ α'_j h ^ β'_j` bounds a disc: its core becomes a fibre with the invariants `(α'_j, β'_j)`.
The generators keep their names.

See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, 10.3.1; Canary,
McCullough, Homotopy Equivalences of 3-Manifolds and Deformation Theory of Kleinian Groups (after
Jankins, Neumann, 1983))
Convention: the closed space has `b = 0`; wider: any pairs `(α'_j, β'_j)`. -/
def toFilling (p : Fin r → ℕ × ℤ) (q : Fin n → ℕ × ℤ) :
    BorderedGroup orientable g n p →* SeifertGroup orientable g 0 (Fin.append p q) :=
  PresentedGroup.toGroup (f := PresentedGroup.of) <| by
    have hf : FreeGroup.lift PresentedGroup.of =
        PresentedGroup.mk (seifertRelators orientable g 0 (Fin.append p q)) :=
      FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
    rintro w hw
    rw [hf]
    refine PresentedGroup.one_of_mem ?_
    rcases hw with rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl ⟨x, rfl⟩)
    · exact Or.inr (Or.inr ⟨Fin.castAdd n i, by simp⟩)

end Published3.Seifert.BorderedGroup
