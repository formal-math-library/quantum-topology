import Canon.Garside.Basic
import Mathlib.Computability.Language

/-!
# The language of `Δ`-normal forms

In a group with a Garside structure every element is `Δ ^ u * A₁ * ⋯ * Aₖ` for exactly one integer
`u` and one list of simple elements `A₁, …, Aₖ` as in `Garside.IsLeftCanonicalForm`. Spelled out
letter by letter, this expression is a word in the simple elements and their inverses. The words
that arise in this way form a language, the one with which Thurston and Charney showed that the
braid groups and the Artin groups of spherical type are biautomatic.

## Main definitions

* `Published.Garside.letters S Δ`: the simple elements and their inverses.
* `Published.Garside.normalWord Δ u l`: the word that spells `Δ ^ u` followed by the letters `l`.
* `Published.Garside.normalLanguage S Δ`: the language of `Δ`-normal forms.
-/

namespace Published.Garside

open _root_.Garside (simples IsLeftCanonicalForm)

variable {G : Type*} [Group G]

/-- The letters of the words that represent the elements of `G`: the simple elements and their
inverses.

See more: paris-braid-groups-artin p.26
Convention: letters are elements of the group, not symbols for them, so that `1` and `1⁻¹` are one letter. -/
def letters (S : Set G) (Δ : G) : Set G :=
  {a : G | a ∈ simples S Δ ∨ a⁻¹ ∈ simples S Δ}

/-- The word that spells the expression `Δ ^ u * A₁ * ⋯ * Aₖ` for an integer `u` and a list
`A₁, …, Aₖ` of elements: `|u|` letters `Δ` if `u ≥ 0`, or `|u|` letters `Δ⁻¹` if `u < 0`, followed
by the letters `A₁, …, Aₖ`.

See more: paris-braid-groups-artin p.25 -/
def normalWord (Δ : G) : ℤ → List G → List G
  | .ofNat n, l => List.replicate n Δ ++ l
  | .negSucc n, l => List.replicate (n + 1) Δ⁻¹ ++ l

/-- The language of `Δ`-normal forms: the words that spell the expression
`Δ ^ u * A₁ * ⋯ * Aₖ` of some element of `G`, where `A₁, …, Aₖ` are simple elements other than `1`
and `Δ` and each `Aᵢ` is the greatest simple left divisor of `Aᵢ * Aᵢ₊₁`.

See more: paris-braid-groups-artin p.25
See more: paris-braid-groups-artin p.26
Convention: the normal form is taken with the condition on neighbouring factors, which in a Garside group says that each factor is the greatest simple left divisor of the product from it onwards and that `u` is greatest. -/
def normalLanguage (S : Set G) (Δ : G) : Language G :=
  {w | ∃ (u : ℤ) (l : List G), IsLeftCanonicalForm S Δ w.prod u l ∧ w = normalWord Δ u l}

end Published.Garside
