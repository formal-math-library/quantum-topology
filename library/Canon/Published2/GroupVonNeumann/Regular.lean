/-
The regular representations of a group on its square-summable functions.
-/
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The regular representations of a group

A group `G`, taken with the discrete topology, acts on the Hilbert space `ℓ²(G)` by left and by
right translations.

## Main definitions

* `Published2.GroupVonNeumann.leftRegular G`: the left regular representation.
* `Published2.GroupVonNeumann.rightRegular G`: the right regular representation.
-/

noncomputable section

namespace Published2.GroupVonNeumann

open _root_.GroupVonNeumann (GroupL2 lpReindex)

universe u

variable (G : Type u) [Group G]

/-- The left regular representation `λ` of a group `G` by unitary operators on the Hilbert space
`ℓ²(G)`: the operator `λ g` takes the basis vector of `h` to the basis vector of `g * h`.

See more: banica-principles-operator-algebras p.236; banica-principles-operator-algebras p.163 -/
def leftRegular : G →* unitary (GroupL2 G →L[ℂ] GroupL2 G) :=
  .mk' (fun g => Unitary.linearIsometryEquiv.symm (lpReindex (Equiv.mulLeft g))) fun g h => by
    ext f k
    simp [lpReindex, mul_assoc]

/-- The right regular representation `ρ` of a group `G` by unitary operators on the Hilbert space
`ℓ²(G)`: the operator `ρ g` takes the basis vector of `h` to the basis vector of `h * g⁻¹`.

See more: banica-principles-operator-algebras p.236 -/
def rightRegular : G →* unitary (GroupL2 G →L[ℂ] GroupL2 G) :=
  .mk' (fun g => Unitary.linearIsometryEquiv.symm (lpReindex (Equiv.mulRight g⁻¹))) fun g h => by
    ext f k
    simp [lpReindex, mul_assoc]

end Published2.GroupVonNeumann
