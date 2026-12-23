/-
The diagonal representation of the group of a link in SL₂(ℂ) with given eigenvalues of the
meridians, and its character.
-/
import Canon.CharacterVariety.Character
import Canon.Lemmas.Knot.ComponentLinking

/-!
# Abelian characters of the group of a link

The first homology of the complement of a link `L` in Euclidean 3-space is free on the meridians of
the components, and a loop is sent there to its linking numbers with the components.  So for each
choice `t` of one nonzero complex number for each component there is one representation of the group
of `L` by diagonal matrices of determinant `1` that sends every meridian of the `i`-th component to
the matrix with the entries `t i` and `(t i)⁻¹`.

## Main definitions

* `Published2.LinkCharacter.abelianRepresentation`: this representation.
* `Published2.LinkCharacter.abelianCharacter`: its character.
-/

open scoped Manifold
open Matrix.SpecialLinearGroup

noncomputable section

namespace Published2.LinkCharacter

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The **abelian representation of the group of a link** `L` in Euclidean 3-space **with the
eigenvalues** `t`: the homomorphism to `SL₂(ℂ)` that sends the class `g` of a loop to the diagonal
matrix with the entries `s` and `s⁻¹`, where `s` is the product of the powers `t i ^ aᵢ` and `aᵢ` is
the linking number of the loop with the `i`-th component.

See more: standard textbooks
Convention: a meridian that turns around the `i`-th component by the right-hand rule has the upper left entry `t i`. -/
def abelianRepresentation (t : Fin n → ℂˣ) (x : L.complement) :
    FundamentalGroup L.complement x →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  MonoidHom.mk'
    (fun g => diag2 _ (∏ i, t i ^ (L.componentLinkingHom i x g).toAdd : ℂˣ).ne_zero)
    fun g h => by
      simp only [map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib]
      refine Subtype.ext ?_
      rw [coe_mul, diag2_coe', diag2_coe', diag2_coe', Units.val_mul, mul_inv, Matrix.mul_fin_two]
      simp only [mul_zero, zero_mul, add_zero, zero_add]

/-- The **abelian character of a link** `L` in Euclidean 3-space **with the eigenvalues** `t`: the
character of the abelian representation of the group of `L` that sends every meridian of the `i`-th
component to a diagonal matrix with the eigenvalues `t i` and `(t i)⁻¹`.  On a loop whose linking
numbers with the components are `aᵢ` its value is `s + s⁻¹`, where `s` is the product of the powers
`t i ^ aᵢ`.

See more: standard textbooks -/
def abelianCharacter (t : Fin n → ℂˣ) (x : L.complement) :
    CharacterVariety.characterSet (FundamentalGroup L.complement x) :=
  CharacterVariety.characterMapB (abelianRepresentation L t x)

end Published2.LinkCharacter
