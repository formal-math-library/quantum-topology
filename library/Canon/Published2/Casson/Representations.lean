/-
The irreducible `SU(2)`-representations of a surface group and of a handlebody that it bounds, as
families of matrices.
-/
import Canon.SU2Rep.SymplecticVolume

/-!
# The representation spaces of a Heegaard splitting, before conjugation

The fundamental group of a closed oriented surface of genus `g` is presented by `2 g` standard
generators and one relation.  A representation of it in `SU(2)` is therefore the same as a family
of `2 g` matrices that satisfy the relation.  Casson's invariant compares, inside the space of the
irreducible ones, the representations that come from the two handlebodies of a Heegaard splitting.

## Main definitions

* `Published2.Casson.surfaceRepresentations g`: the irreducible representations of the surface.
* `Published2.Casson.handlebodyImage α β`: those that are restrictions from a handlebody.
-/

open Matrix

namespace Published2.Casson

/-- The space of irreducible representations in `SU(2)` of the fundamental group of a closed
oriented surface of genus `g`, before the quotient by conjugation.  A representation is recorded
by its values on standard generators.  So the points are the pairs `(A, B)` of families of `g`
matrices of `SU(2)` with `⁅A 0, B 0⁆ ⋯ ⁅A (g - 1), B (g - 1)⁆ = 1` that have no common invariant
line in `ℂ²`.

See more: goldman-symplectic-nature p.4
See more: goldman-symplectic-nature p.5
Original citation: Akbulut, McCarthy, Casson's invariant for oriented homology 3-spheres.
See more: standard notion (Nosaka, An SL_2(R)-Casson invariant and Reidemeister torsions, arXiv:2005.06132,
Appendix B)
Convention: the group `G` of the source is `SU(2)`, where its simple points are the irreducible representations; `⁅A, B⁆ = A B A⁻¹ B⁻¹`; the topology is that of a subset of the product of `2 g` copies of `SU(2)`. -/
def surfaceRepresentations (g : ℕ) :
    Set ((Fin g → specialUnitaryGroup (Fin 2) ℂ) × (Fin g → specialUnitaryGroup (Fin 2) ℂ)) :=
  {u | SU2Rep.commutatorProd u.1 u.2 g = 1 ∧
    SU2Rep.IsIrreducible (FreeGroup.lift (Sum.elim u.1 u.2))}

/-- The image of the irreducible `SU(2)`-representations of a handlebody among the
representations of its boundary surface.  The handlebody enters through its fundamental group `F`
and the elements `α i`, `β i` of `F` that are the images of the standard generators of the
surface.  A representation `ρ` of `F` restricts to the surface, and the restriction has the values
`ρ (α i)` and `ρ (β i)` on the standard generators.

See more: abouzaid-manolescu-sheaf-theoretic-model p.15
See more: standard textbooks
Original citation: Akbulut, McCarthy, Casson's invariant for oriented homology 3-spheres.
See more: standard notion (Nosaka, An SL_2(R)-Casson invariant and Reidemeister torsions, arXiv:2005.06132,
Appendix B)
Convention: the group is `SU(2)`; representations are not taken up to conjugation, so this is the set of all representations in the classes of the source; the definition is kept for every group `F` and all families `α`, `β`. -/
def handlebodyImage {g : ℕ} {F : Type*} [Group F] (α β : Fin g → F) :
    Set ((Fin g → specialUnitaryGroup (Fin 2) ℂ) × (Fin g → specialUnitaryGroup (Fin 2) ℂ)) :=
  (fun ρ : F →* specialUnitaryGroup (Fin 2) ℂ => (fun i => ρ (α i), fun i => ρ (β i))) ''
    {ρ | SU2Rep.IsIrreducible ρ}

end Published2.Casson
