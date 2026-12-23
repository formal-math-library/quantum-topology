import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Order.Lattice

/-!
# Garside monoids and Garside groups

A Garside monoid is a finitely generated cancellative atomic monoid that is a lattice under left
and under right divisibility and has a Garside element: an element whose left divisors are its
right divisors and generate the monoid. A Garside group is the group of fractions of a Garside
monoid. The motivating examples are the monoid of positive braids with the half twist, and the
braid group.

## Main definitions

* `Published3.IsAtomicMonoid M`: the monoid `M` has a norm.
* `Published3.IsGarsideElement Δ`: the element `Δ` is a Garside element of its monoid.
* `Published3.IsGarsideMonoid M`: the monoid `M` is a Garside monoid.
* `Published3.GroupOfFractions M`: the group of fractions of the monoid `M`.
* `Published3.IsGarsideGroup P Δ`: the group is the group of fractions of its submonoid `P`,
  which is a Garside monoid with the Garside element `Δ`.
-/

namespace Published3

/-- The monoid `M` is **atomic**: it has a norm, a function `ν` to the natural numbers that
vanishes at `1` and nowhere else and satisfies `ν a + ν b ≤ ν (a * b)`.

See more: paris-braid-groups-artin p.21 -/
def IsAtomicMonoid (M : Type*) [Monoid M] : Prop :=
  ∃ ν : M → ℕ, (∀ a, ν a = 0 ↔ a = 1) ∧ ∀ a b, ν a + ν b ≤ ν (a * b)

/-- The element `Δ` of a monoid is a **Garside element**: its left divisors are the same as its
right divisors, and they generate the monoid.

See more: paris-braid-groups-artin p.21
See more: birman-brendle-braids-survey p.68 -/
structure IsGarsideElement {M : Type*} [Monoid M] (Δ : M) : Prop where
  /-- The left divisors of `Δ` are its right divisors. -/
  dvd_iff (a : M) : a ∣ Δ ↔ ∃ b, Δ = b * a
  /-- The divisors of `Δ` generate the monoid. -/
  closure_divisors : Submonoid.closure {a : M | a ∣ Δ} = ⊤

/-- The monoid `M` is a **Garside monoid**: it is atomic, finitely generated and cancellative, it
is a lattice for left divisibility (`a ∣ b` when `b = a * c` for some `c`) and for right
divisibility (`b = c * a` for some `c`), and it has a Garside element.

See more: paris-braid-groups-artin p.21
See more: birman-brendle-braids-survey p.67 -/
structure IsGarsideMonoid (M : Type*) [Monoid M] : Prop where
  /-- The monoid has a norm. -/
  atomic : IsAtomicMonoid M
  /-- The monoid is finitely generated. -/
  fg : Monoid.FG M
  /-- Common factors on the left and on the right can be cancelled. -/
  cancel (a b b' c : M) : a * b * c = a * b' * c → b = b'
  /-- Left divisibility is the order of a lattice. -/
  left_lattice : ∃ _ : Lattice M, ∀ a b : M, a ≤ b ↔ a ∣ b
  /-- Right divisibility is the order of a lattice. -/
  right_lattice : ∃ _ : Lattice M, ∀ a b : M, a ≤ b ↔ ∃ c, b = c * a
  /-- There is a Garside element. -/
  exists_isGarsideElement : ∃ Δ : M, IsGarsideElement Δ

/-- The **group of fractions** of the monoid `M`: the group with one generator for each element
of `M` and the relations `a · b = c` for all `a`, `b`, `c` with `a * b = c` in `M`.

See more: paris-braid-groups-artin p.21 -/
def GroupOfFractions (M : Type*) [Monoid M] : Type _ :=
  PresentedGroup {r : FreeGroup M | ∃ a b : M,
    r = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of (a * b))⁻¹}
deriving Group

/-- The **natural homomorphism** from the monoid `M` to its group of fractions, which sends an
element to its generator.

See more: paris-braid-groups-artin p.21 -/
def GroupOfFractions.of (M : Type*) [Monoid M] : M →* GroupOfFractions M :=
  MonoidHom.mk' PresentedGroup.of fun a b =>
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (by exact ⟨a, b, by simp⟩)).symm

/-- The group `G` is a **Garside group** with the positive monoid `P` and the Garside element
`Δ`: the submonoid `P` of `G` is a Garside monoid, `Δ` is a Garside element of `P`, and `G` is the
group of fractions of `P`, by an isomorphism that restricts to the identity of `P`.

See more: paris-braid-groups-artin p.21
See more: birman-brendle-braids-survey p.68 -/
structure IsGarsideGroup {G : Type*} [Group G] (P : Submonoid G) (Δ : G) : Prop where
  /-- The positive monoid is a Garside monoid. -/
  isGarsideMonoid : IsGarsideMonoid P
  /-- The element `Δ` is a Garside element of the positive monoid. -/
  isGarsideElement : ∃ h : Δ ∈ P, IsGarsideElement (⟨Δ, h⟩ : P)
  /-- The group is the group of fractions of the positive monoid. -/
  exists_mulEquiv : ∃ e : GroupOfFractions P ≃* G, ∀ a : P, e (GroupOfFractions.of P a) = a

end Published3
