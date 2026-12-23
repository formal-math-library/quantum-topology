import Canon.Other.Proofs.Manifold.Hyperbolic.Basic
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Truncations of cusped hyperbolic manifolds

A cusped hyperbolic manifold, orientable or not, has as compact core what is left when open
horoball neighbourhoods of its cusps are removed. The bounding horospherical tori are parametrised
linearly by bases of their lattices of translations, which is how Dehn filling coefficients are
read on them.
-/

noncomputable section

namespace Canon

open Topology UpperHalfSpace3
open scoped MatrixGroups

variable {ι M : Type*} [TopologicalSpace M]

/-- The map `j` exhibits `M` as the compact core of the complete hyperbolic manifold `H³/Γ`,
orientable or not, whose cusps are tori indexed by `ι`: that quotient with the images of the
pairwise disjoint horoballs `g i • {height > h i}` removed, the torus `e i` going to the
horosphere `g i • {height = h i}` with longitude along `a i` and meridian along `b i`.


-/
structure IsHoroballTruncationBy (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (g : ι → SL(2, ℂ)) (h : ι → ℝ) (a b : ι → ℂ)
    (j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (e : ι → Torus → M) : Prop where
  isUniformizingGroup : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
  compactSpace : CompactSpace M
  isEmbedding : IsEmbedding j
  height_pos : ∀ i, 0 < h i
  linearIndependent : ∀ i, LinearIndependent ℝ ![a i, b i]
  eq_of_inter_nonempty : ∀ i k (γ : Γ), ((fun p => γ • p) '' ((fun p => g i • p) ''
      {p : UpperHalfSpace3 | h i < p.height}) ∩
      ((fun p => g k • p) '' {p : UpperHalfSpace3 | h k < p.height})).Nonempty →
    i = k ∧ (fun p => γ • p) '' ((fun p => g i • p) '' {p : UpperHalfSpace3 | h i < p.height}) =
      (fun p => g k • p) '' {p : UpperHalfSpace3 | h k < p.height}
  range_eq : Set.range j = (⋃ i, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ''
    ((fun p => g i • p) '' {p : UpperHalfSpace3 | h i < p.height}))ᶜ
  isEmbedding_torus : IsEmbedding fun x : (_ : ι) × Torus => e x.1 x.2
  apply_torus : ∀ i (s t : ℝ) (p : UpperHalfSpace3), p.base = s * a i + t * b i →
    p.height = h i →
    j (e i (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t))) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • p)

/-- `M` is the compact core of an orientable complete hyperbolic 3-manifold with torus cusps
indexed by `ι`: that manifold with disjoint open horoball neighbourhoods of all of its cusps
deleted. The maps `e i` parametrise the bounding tori, which are disjoint, linearly in bases of
their lattices of translations.


-/
def IsCuspTruncation [Finite ι] (e : ι → Torus → M) : Prop :=
  ∃ (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (g : ι → SL(2, ℂ)) (h : ι → ℝ)
    (a b : ι → ℂ) (j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3),
    IsHoroballTruncationBy Γ g h a b j e ∧
      ∀ γ : Γ, ∃ A : SL(2, ℂ), ∀ p : UpperHalfSpace3, γ • p = A • p

end Canon

end
