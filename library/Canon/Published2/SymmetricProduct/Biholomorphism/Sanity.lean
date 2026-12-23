/-
Tests for the biholomorphism of symmetric products induced by a biholomorphism.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Published2.SymmetricProduct.Biholomorphism

/-!
# Tests for `Published2.SymmetricProduct.biholomorphism`

Example.  The central symmetry `z ↦ -z` of the plane acts on the unordered pairs `{x, y}`, whose
coordinates are `xy` and `-(x + y)`, by changing the sign of the second coordinate.

Properties.  The induced map sends the class of an ordered tuple to the class of the tuple of the
images, so it lifts to the product map.  It is the only map carrying tuples to their images, in the
sense of `FloerAnalysis.Carries`.  It is functorial.
-/

namespace Published2.SymmetricProduct

namespace BiholomorphismSanity

open scoped Manifold ContDiff

section Properties

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S''] [Nonempty S'']
  (f : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') {d : ℕ}

/-- The class of the ordered tuple `(x_1, …, x_d)` goes to the class of `(f(x_1), …, f(x_d))`. -/
theorem biholomorphism_mk (p : Fin d → S) :
    biholomorphism f d (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk (f ∘ p) :=
  SymmetricProductSpace.map_mk f p

/-- The points of the image of an unordered tuple are the images of its points, with the same
multiplicities. -/
theorem points_biholomorphism (s : SymmetricProductSpace S d) :
    SymmetricProductSpace.points (biholomorphism f d s) = (SymmetricProductSpace.points s).map f :=
  SymmetricProductSpace.points_map f s

/-- The induced map carries every unordered tuple to its image, and it is the only map that does. -/
theorem carries_iff (s : SymmetricProductSpace S d) (s' : SymmetricProductSpace S' d) :
    FloerAnalysis.Carries f s s' ↔ s' = biholomorphism f d s := by
  constructor
  · rintro ⟨p, σ, rfl, rfl⟩
    rw [biholomorphism_mk, SymmetricProductSpace.mk_eq_mk_iff]
    exact ⟨σ.symm, funext fun k => congrArg (f ∘ p) (σ.apply_symm_apply k).symm⟩
  · rintro rfl
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
    exact ⟨p, Equiv.refl _, rfl, (biholomorphism_mk f p).symm⟩

/-- The identity induces the identity. -/
theorem biholomorphism_refl : biholomorphism (Diffeomorph.refl 𝓘(ℂ) S ω) d =
    Diffeomorph.refl 𝓘(ℂ, Fin d → ℂ) (SymmetricProductSpace S d) ω :=
  Diffeomorph.ext fun s => SymmetricProductSpace.map_id' s

/-- A composite induces the composite. -/
theorem biholomorphism_trans (g : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'') :
    biholomorphism (f.trans g) d = (biholomorphism f d).trans (biholomorphism g d) :=
  Diffeomorph.ext fun s => (SymmetricProductSpace.map_map g f s).symm

end Properties

section Example

/-- The central symmetry of the plane. -/
noncomputable def negation : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toEquiv := Equiv.neg ℂ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

open Polynomial in
/-- The coordinates of an unordered pair of complex numbers are the product of the two numbers and
the negative of their sum. -/
theorem coefficients_mk_two (p : Fin 2 → ℂ) :
    SymmetricProductSpace.coefficients id (SymmetricProductSpace.mk p) =
      ![p 0 * p 1, -(p 0 + p 1)] := by
  have h : ∏ k, (X - C (id (p k))) = X ^ 2 - C (p 0 + p 1) * X + C (p 0 * p 1) := by
    rw [Fin.prod_univ_two]
    simp only [id, C_add, C_mul]
    ring
  funext i
  rw [SymmetricProductSpace.coefficients_mk, h]
  fin_cases i <;> simp [coeff_X, coeff_C]

/-- Example: the unordered pairs `{x, y}` of complex numbers have the coordinates `xy` and
`-(x + y)`, the coefficients of the polynomial with the roots `x` and `y`.  The central symmetry of
the plane keeps the first one and changes the sign of the second one. -/
theorem coefficients_biholomorphism_negation (s : SymmetricProductSpace ℂ 2) :
    SymmetricProductSpace.coefficients id (biholomorphism negation 2 s) =
      ![SymmetricProductSpace.coefficients id s 0, -SymmetricProductSpace.coefficients id s 1] := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
  rw [biholomorphism_mk, coefficients_mk_two, coefficients_mk_two]
  funext i
  fin_cases i
  · exact neg_mul_neg (p 0) (p 1)
  · exact congrArg Neg.neg (neg_add (p 0) (p 1)).symm

end Example

end BiholomorphismSanity

end Published2.SymmetricProduct
