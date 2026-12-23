/-
Change of coefficients of Kauffman bracket skein modules and of skein algebras of surfaces.
-/
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Lemmas.Skein.ModuleBaseChange

/-!
# Change of coefficients of skein modules

Let `R → R'` be a homomorphism of commutative rings that sends the unit `A` to the unit `A'`.  A
skein relation over `R` at `A` becomes a skein relation over `R'` at `A'` when the homomorphism is
applied to the coefficients, so the identity on framed links induces an isomorphism from the tensor
product of `R'` with the Kauffman bracket skein module over `R` at `A` to the one over `R'` at `A'`.
For the thickening of a surface this is an isomorphism of algebras, because framed links are stacked
in the same way over both rings.

## Main definitions

* `Published2.SkeinCoefficients.moduleEquiv o hA`: the isomorphism of skein modules.
* `Published2.SkeinCoefficients.algEquiv o hA`: the isomorphism of skein algebras of a surface.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Published2.SkeinCoefficients

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [Algebra R R']
  {A : Rˣ} {A' : R'ˣ}

/-- The **change of coefficients** of the Kauffman bracket skein module of the oriented manifold
`M` along a homomorphism `R → R'` of commutative rings that sends `A` to `A'`, its universal
coefficient property: the isomorphism of `R'`-modules `R' ⊗ S(M; R, A) ≃ S(M; R', A')` induced by
the identity on framed links.

See more: przytycki-fundamentals-kbsm p.6
See more: bullock-przytycki-multiplicative p.1
Convention: `R'` is the first factor of the tensor product; the image `A'` of `A` is a unit given with the equation. -/
def moduleEquiv {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hA : algebraMap R R' (A : R) = (A' : R')) :
    R' ⊗[R] SkeinModule o R A ≃ₗ[R'] SkeinModule o R' A' :=
  BaseChange.equiv (by
    rw [SkeinModule.coeffMap_image_skeinRelators,
      show Units.map (algebraMap R R' : R →* R') A = A' from Units.ext hA])

/-- In terms of the semilinear change of coefficients. -/
theorem moduleEquiv_tmul {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hA : algebraMap R R' (A : R) = (A' : R')) (r : R')
    (x : SkeinModule o R A) :
    moduleEquiv o hA (r ⊗ₜ x) = r • SkeinModule.coeffChange o (algebraMap R R') hA x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The change of coefficients of the skein algebra of the oriented surface `F` along a homomorphism
`R → R'` of commutative rings that sends `A` to `A'`: the isomorphism of `R'`-algebras from the
tensor product of `R'` with the skein algebra over `R` at `A` to the skein algebra over `R'` at
`A'`, which is the change of coefficients of the skein module of the thickened surface.

See more: przytycki-fundamentals-kbsm p.6
Convention: the sources state the change of coefficients for the modules; on the thickening of a surface it respects the stacking product and the empty link. -/
def algEquiv [FiniteDimensional ℝ E] {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
    (hA : algebraMap R R' (A : R) = (A' : R')) :
    R' ⊗[R] SkeinAlgebra o R A ≃ₐ[R'] SkeinAlgebra o R' A' :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (moduleEquiv (thickenedOrientation o) hA)
    (fun r r' x x' => by
      rw [moduleEquiv_tmul, moduleEquiv_tmul, moduleEquiv_tmul, SkeinAlgebra.coeffChange_mul]
      exact (smul_mul_smul_comm r _ r' _).symm)
    (by rw [moduleEquiv_tmul, one_smul, SkeinAlgebra.coeffChange_one])

end Published2.SkeinCoefficients
