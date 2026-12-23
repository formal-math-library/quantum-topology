/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.HopfAlgebra.DerivedSubgroup

/-!
# The centre of an affine group scheme and of its derived subgroup

Let `G = Spec A` be an affine group scheme over a field `k`, with `A` a commutative Hopf
algebra.  A point of `G` in a commutative `k`-algebra `R` is a `k`-algebra map `A → R`, points
in `R` are multiplied by convolution, and a `k`-algebra map `R → S` carries points in `R` to
points in `S` by composition.  The closed subgroup scheme cut out by a Hopf ideal `I` has the
points that vanish on `I`.

The centre of `G`, as a group scheme, has for its points in `R` the points of `G` in `R` whose
image in `G(S)` is central for every `k`-algebra map `R → S`.  The centre of the derived
subgroup of `G` is taken in the same way inside the derived subgroup.

## Main definitions

* `HopfAlgebra.IsCenterPair k I J`: over a field `k` of characteristic zero, the Hopf ideals `I`
  and `J` cut out the centre of `G` and the centre of the derived subgroup of `G`.  Its two
  halves are `HopfAlgebra.IsCenterPair.center k I` and `HopfAlgebra.IsCenterPair.derivedCenter k J`.
-/

open WithConv

universe u

namespace HopfAlgebra

variable (k : Type*) [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The ideal `I` of the coordinate ring `A` of the affine group scheme `G = Spec A` over the
field `k` cuts out the centre of `G`, taken as a group scheme over `k`.  This means that `I` is
a Hopf ideal, so that `Spec (A ⧸ I)` is a closed subgroup scheme of `G`, and that for every
commutative `k`-algebra `R` a point `g` of `G` in `R` lies on this subgroup, that is, vanishes
on `I`, exactly if it is central after every change of the algebra: for every `k`-algebra map
`φ : R → S` the image `φ ∘ g` of `g` commutes, for the convolution product, with every point of
`G` in `S`. -/
def IsCenterPair.center (I : Ideal A) : Prop :=
  I.IsHopfIdeal k ∧ ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    (∀ a ∈ I, g a = 0) ↔
      ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (h : WithConv (A →ₐ[k] S)),
        toConv (φ.comp g) * h = h * toConv (φ.comp g)

/-- The ideal `J` of the coordinate ring `A` of the affine group scheme `G = Spec A` over the
field `k` cuts out the centre of the derived subgroup of `G`, taken as a group scheme over `k`.
This means that `J` is a Hopf ideal and that, for the ideal `D` of the derived subgroup of `G`,
a point `g` of `G` in a commutative `k`-algebra `R` vanishes on `J` exactly if it is a point of
the derived subgroup, that is, vanishes on `D`, and is central in the derived subgroup after
every change of the algebra: for every `k`-algebra map `φ : R → S` the image `φ ∘ g` commutes,
for the convolution product, with every point of the derived subgroup in `S`. -/
def IsCenterPair.derivedCenter (J : Ideal A) : Prop :=
  J.IsHopfIdeal k ∧ ∃ D : Ideal A, IsDerivedSubgroup k D ∧
    ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
      (∀ a ∈ J, g a = 0) ↔ (∀ a ∈ D, g a = 0) ∧
        ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (h : WithConv (A →ₐ[k] S)),
          (∀ a ∈ D, h.ofConv a = 0) → toConv (φ.comp g) * h = h * toConv (φ.comp g)

/-- The ideals `I` and `J` of the coordinate ring `A` of the affine group scheme `G = Spec A`
over the field `k` of characteristic zero cut out the centre `Z` of `G` and the centre `Z₀` of
the derived subgroup of `G`, both taken as group schemes over `k`: `I` is the ideal of the
closed subgroup scheme `Z` of `G` (`HopfAlgebra.IsCenterPair.center`) and `J` is the ideal of
the closed subgroup scheme `Z₀` of `G` (`HopfAlgebra.IsCenterPair.derivedCenter`).

See more: kottwitz-1992-jams p.22
Convention: `G` is any affine group scheme over a field of characteristic zero with an algebraic derived subgroup (`HopfAlgebra.IsDerivedSubgroup`: there `G` is reduced and it is the derived group); the source has a connected reductive group over `ℚ`. Both centres are scheme-theoretic (points in all algebras). -/
def IsCenterPair [CharZero k] (I J : Ideal A) : Prop :=
  IsCenterPair.center k I ∧ IsCenterPair.derivedCenter k J

end HopfAlgebra
