import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The map from a surface group to the free group of a handlebody

The closed orientable surface of genus `g` is the boundary of a handlebody, whose fundamental group
is free of rank `g`. The standard generators `a₁, b₁, …, a_g, b_g` of the surface group can be
chosen so that every `bᵢ` bounds a disc in the handlebody and the `aᵢ` become a basis there.

## Main definition

* `Published3.surfaceToHandlebody g`: the homomorphism induced by the inclusion.
-/

open commutatorElement

namespace Published3

/-- The homomorphism from the group `⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩` of the closed
orientable surface of genus `g` to the free group on `x₁, …, x_g` which sends `aᵢ` to `xᵢ` and `bᵢ`
to `1`. It is induced on fundamental groups by the inclusion of the surface as the boundary of a
handlebody in which the curves `bᵢ` bound discs.

See more: standard notion (the inclusion of a surface as the boundary of a handlebody: W. Jaco, Heegaard splittings and splitting homomorphisms, Trans. Amer. Math. Soc. 144 (1969)) -/
def surfaceToHandlebody (g : ℕ) : SurfaceGroup g →* FreeGroup (Fin g) :=
  PresentedGroup.toGroup (f := Sum.elim FreeGroup.of fun _ => 1) <| by
    simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement]

end Published3
