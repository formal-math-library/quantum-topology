/-
Izumi's endomorphism of the Cuntz algebra on the generators.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Izumi's formulas

Let `G` be a finite abelian group of odd order. Izumi looks for an endomorphism `ρ` with
`ρ ρ = 1 ⊕ ⨁ g, α g ρ` and `α g ρ = ρ α (-g)`, where `α` is an action of `G`. In the Cuntz algebra
with the generators `s` and `t g`, for `g` in `G`, both are given by formulas for the images of the
generators. For the group of order three this gives the Haagerup subfactor.

A family of elements `s` and `t g` is a function `v` on `Option G`: the element `s` is `v none`, and
`t g` is `v (some g)`.

## Main definitions

* `Published2.Izumi.dim G`: the dimension of `ρ`.
* `Published2.Izumi.alphaFamily`: the images of the generators under `α g`.
* `Published2.Izumi.rhoFamily`: the images of the generators under `ρ`.
-/

noncomputable section

namespace Published2.Izumi

/-- The statistical dimension `d` of Izumi's endomorphism `ρ` for the finite group `G` with `n`
elements, which is `(n + √(n² + 4)) / 2`. The product `ρ ρ` is the sum of the identity and of `n`
endomorphisms of the dimension `d`, so `d` is the positive number with `d² = n d + 1`.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Izumi, The classification of 3^n subfactors and related fusion categories, arXiv:1609.07604,
Section 4 (before Theorem 4.1) (after Izumi, 2001) -/
def dim (G : Type*) [Fintype G] : ℝ :=
  (Fintype.card G + √(Fintype.card G ^ 2 + 4)) / 2

variable {G : Type*} [AddCommGroup G] {𝔄 : Type*}

/-- The images of the members `s` and `t h` of a family under Izumi's automorphism `α g`: it fixes
`s` and sends `t h` to `t (h + 2 g)`. For the group of order three `h + 2 g` is `h - g`.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Izumi, The classification of 3^n subfactors and related fusion categories, arXiv:1609.07604,
Section 4 (before Theorem 4.1) (after Izumi, 2001) -/
def alphaFamily (g : G) (v : Option G → 𝔄) (i : Option G) : 𝔄 :=
  v (i.map (· + (g + g)))

/-- The images of the members `s` and `t g` of a family under Izumi's endomorphism `ρ` with the
structure constants `A h k` and the dimension `d = dim G`. The image of `s` is
`d⁻¹ s + d ^ (-1/2) ∑ g, t g t g`, and the image of `t g` is `d ^ (-1/2) s t (-g)* + t (-g) s s* + ∑
h k, A (h + g) (k + g) t h t (g + h + k) t k*`.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Izumi, The classification of 3^n subfactors and related fusion categories, arXiv:1609.07604,
Section 4 (before Theorem 4.1) (after Izumi, 2001)
Convention: for arbitrary numbers `A h k`; the images form a Cuntz family when the numbers solve Izumi's equations. -/
def rhoFamily [Fintype G] [Ring 𝔄] [StarRing 𝔄] [Module ℂ 𝔄] (A : G → G → ℂ) (v : Option G → 𝔄) :
    Option G → 𝔄
  | none => (dim G : ℂ)⁻¹ • v none + (√(dim G) : ℂ)⁻¹ • ∑ g, v (some g) * v (some g)
  | some g => (√(dim G) : ℂ)⁻¹ • (v none * star (v (some (-g)))) +
      v (some (-g)) * v none * star (v none) +
      ∑ h, ∑ k, A (h + g) (k + g) • (v (some h) * v (some (g + h + k)) * star (v (some k)))

end Published2.Izumi
