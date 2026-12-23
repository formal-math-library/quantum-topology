/-
The Seifert matrix presentation of the Blanchfield pairing of a knot: statement.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.LinearAlgebra.Matrix.SeifertForm
import Canon.StandardForms.Blanchfield.SeifertMatrix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Seifert matrix presentation of the Blanchfield pairing

For an oriented knot in the 3-sphere, a Seifert surface and a basis of its first homology, the
lifts to one sheet of the classes dual to the basis for the linking number generate the Alexander
module, with the relations and the Blanchfield values read off the Seifert matrix.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology LaurentPolynomial Metric

namespace StandardForms.Blanchfield

/-- **Seifert matrix presentation of the Blanchfield pairing.**  Let `K` be an oriented knot in
the 3-sphere.  Its complement has an infinite cyclic covering `p : E → S³ ∖ K` by the linking
number with the covering transformation `t` of a positive meridian, and every Seifert surface of
`K` has a positive push-off.  Let `p`, `t` be such a covering; then the Blanchfield values make up
a pairing `Bl` on `H = H₁(E; ℤ)`, linear in the first and conjugate linear in the second
variable.  Let `F` be a Seifert surface of genus `g` with positive push-off `f` and `d` a basis of
`H₁(F; ℤ)`.  There is exactly one Seifert matrix `A` of `F` in the basis `d`; `A - T Aᵀ` is
invertible over `ℚ(T)`; there is exactly one basis `e` of `H₁(S³ ∖ F; ℤ)` with
`lk (dᵢ, eⱼ) = δᵢⱼ`; every component of the preimage of `S³ ∖ F` is the image of a section `s`;
and for every section the linear map `Λ²ᵍ → H` that takes the `i`-th unit vector to `s eᵢ` is
onto, has kernel `(T A - Aᵀ) Λ²ᵍ`, and carries `(T - 1) vᵀ (A - T Aᵀ)⁻¹ w̄` to `Bl`.

Catalogue: qt-thm-w-std-seifert-matrix-presentation-of-the-blanchfield-p
Convention: the open complement stands for the exterior and `S³ ∖ F` for it less an open collar of `F`, each a deformation retract of the other; `Bl` is the graph of `Knot.IsBlanchfieldValue`, with the source's formula, intersection numbers read through the covering map, which lifts the orientation. -/
theorem seifertMatrix_presents_blanchfieldPairing
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      Knot.IsLinkingNumberCovering K p t) ∧
    (∀ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsSeifertSurface K F →
      ∃ f : C(F, ↥Fᶜ), IsPositivePushOff K F f) ∧
    ∀ {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E)
      (h : Knot.IsLinkingNumberCovering K p t),
    ∃ Bl : t.DeckHomology h.1 →ₗ[ℤ[T;T⁻¹]] t.DeckHomology h.1
        →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom] FractionRing ℤ[T;T⁻¹] ⧸
          LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      (∀ a b q, Knot.IsBlanchfieldValue h a b q ↔ Bl a b = q) ∧
      ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ)) (g : ℕ),
        IsPositivePushOff K F f → Surface.IsOfType F g 1 0 →
      ∀ d : Module.Basis (Fin (2 * g)) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of F)),
      (∃! A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsSeifertMatrixInBasis K F f d A) ∧
      (∃! e : Module.Basis (Fin (2 * g)) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥Fᶜ)),
        ∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) ∧
      (∀ x : E, (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ →
        ∃ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
          Set.range s = connectedComponentIn
            {z | (p z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Fᶜ} x) ∧
      ∀ A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsSeifertMatrixInBasis K F f d A →
      IsUnit ((A.map C - (T 1 : ℤ[T;T⁻¹]) • A.transpose.map C).map
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) ∧
      ∀ e : Module.Basis (Fin (2 * g)) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥Fᶜ)),
        (∀ i j, IsLinkingNumber (d i) (e j) (if i = j then 1 else 0)) →
      ∀ s : C(↥Fᶜ, E), (∀ y, (p (s y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) →
      ∀ u : Fin (2 * g) → t.DeckHomology h.1,
        (∀ i, u i = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s)).hom (e i)) →
        Function.Surjective (Fintype.linearCombination ℤ[T;T⁻¹] u) ∧
          LinearMap.ker (Fintype.linearCombination ℤ[T;T⁻¹] u) = LinearMap.range
            (Matrix.mulVecLin ((T 1 : ℤ[T;T⁻¹]) • A.map C - A.transpose.map C)) ∧
          ∀ v w, Bl (Fintype.linearCombination ℤ[T;T⁻¹] u v)
            (Fintype.linearCombination ℤ[T;T⁻¹] u w) = A.blanchfieldValue v w :=
  sorry

end StandardForms.Blanchfield
