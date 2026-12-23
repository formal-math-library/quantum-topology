/-
Isomorphisms of the groups of Seifert fibre spaces with boundary that respect fibres and boundary.
-/
import Canon.Published3.Seifert.BorderedGroup

/-!
# Fibre-preserving isomorphisms

A homeomorphism of Seifert fibre spaces with boundary that takes fibres to fibres induces an
isomorphism of the fundamental groups which sends the class of a regular fibre to itself or to its
inverse, and the subgroups of the boundary tori to conjugates of such subgroups.

## Main definition

* `Published3.Seifert.IsFibredIsomorphism`: these properties of an isomorphism.
-/

namespace Published3.Seifert

open BorderedGroup

variable {o o' : Bool} {g g' n n' r r' : ℕ} {p : Fin r → ℕ × ℤ} {p' : Fin r' → ℕ × ℤ}

/-- The isomorphism `φ` of the fundamental groups of two Seifert fibre spaces with boundary is
**fibre-preserving** and matches the boundary tori by `σ`: it sends the class `h` of a regular fibre
to `h'` or to its inverse, and the boundary circle `x_j` of the base to a conjugate of
`x'_{σ j} ^ (±1) h' ^ k`, for some number `k`.

See more: standard notion (F. Waldhausen, Eine Klasse von 3-dimensionalen Mannigfaltigkeiten II) -/
structure IsFibredIsomorphism (φ : BorderedGroup o g n p ≃* BorderedGroup o' g' n' p')
    (σ : Fin n ≃ Fin n') : Prop where
  /-- Fibres go to fibres. -/
  map_fibre : φ fibre = fibre ∨ φ fibre = fibre⁻¹
  /-- Boundary circles go to boundary circles, up to multiples of the fibre. -/
  map_boundaryLoop : ∀ j, ∃ (ε : ℤˣ) (k : ℤ),
    IsConj (boundaryLoop (σ j) ^ (ε : ℤ) * fibre ^ k) (φ (boundaryLoop j))

end Published3.Seifert
