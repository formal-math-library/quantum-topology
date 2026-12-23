/-
The homomorphism from the group of a link to `ℤⁿ` given by linking numbers.
-/
import Canon.Knot.Complement
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Links3.Knot.LinkingVector

/-!
# The linking homomorphism of a link

Let `L` be an oriented link with `n` numbered components in `ℝ³`.  The linking numbers of a loop in
the complement of `L` with the components of `L` depend only on the class of the loop in the group
of the link, and they define a homomorphism from this group to `ℤⁿ`.

The linking number `Knot.lk` is one of smooth closed curves.  Every element of the group of the
link is the class of a loop traced by such a curve, so that the values on these loops determine the
homomorphism.

## Main definitions

* `Published3.IsLinkingHom φ`: the homomorphism `φ` sends smooth loops to their linking numbers.
* `Published3.linkingHom L x`: the homomorphism at the base point `x`.
* `Published3.componentLinkingHom L i x`: its coordinate for the component `i`.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published3

variable {n : ℕ}

/-- The homomorphism `φ` from the group of the link `L` at the base point `x` to `ℤⁿ` is the
**linking homomorphism**: for every smooth closed curve `γ` of period `2π` that traces a loop `ℓ` at
`x` in the complement of the link, it sends the class of `ℓ` to the vector of the linking numbers of
`γ` with the components of `L`.

See more: standard textbooks
Convention: the group `ℤⁿ` is written multiplicatively, as `Multiplicative (Fin n → ℤ)`; the link lies in `ℝ³`. -/
def IsLinkingHom {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x : L.complement}
    (φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)) : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
    Function.Periodic γ (2 * Real.pi) →
    (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        Multiplicative.ofAdd fun i => Knot.lk (L i) γ

variable (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- There is exactly one linking homomorphism at each base point. -/
theorem existsUnique_isLinkingHom (x : L.complement) :
    ∃! φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ), IsLinkingHom φ := by
  obtain ⟨φ, hφ⟩ := LinkingVector.exists_hom L x
  exact ⟨φ, hφ, fun ψ hψ => LinkingVector.hom_unique L x hψ hφ⟩

/-- The **linking homomorphism** of the link `L` in `ℝ³`: the homomorphism from the group of the
link, at the base point `x`, to `ℤⁿ` that sends the class of a loop to the vector of its linking
numbers with the components of `L`.

See more: standard textbooks
Convention: the group `ℤⁿ` is written multiplicatively, as `Multiplicative (Fin n → ℤ)`. -/
def linkingHom (x : L.complement) :
    FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ) :=
  (existsUnique_isLinkingHom L x).choose

/-- The homomorphism from the group of the link `L` in `ℝ³`, at the base point `x`, to the integers
that sends the class of a loop to its linking number with the component `i` of `L`.

See more: standard textbooks
Convention: the group of integers is written multiplicatively, as `Multiplicative ℤ`. -/
def componentLinkingHom (i : Fin n) (x : L.complement) :
    FundamentalGroup L.complement x →* Multiplicative ℤ :=
  (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i).toMultiplicative.comp (linkingHom L x)

end Published3
