import Canon.LinearAlgebra.MeyerSignature
import Canon.Surface.SymplecticBasis

/-!
# Meyer's signature of two mapping classes

Through the action on homology in a basis, Meyer's signature of matrices becomes an
integer-valued function of two mapping classes.

## Main declarations

* `Surface.HomeoMod.homologySignature o b`: the function `(φ, ψ) ↦ τ(ρ φ, ρ ψ)`.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) {g : ℕ}
  (b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of S)))

/-- The integral matrix of the action of a mapping class in the basis `b`, read over `ℝ`. -/
def realHomologyMatrix : HomeoMod o (∅ : Set S) →* GL (Fin g ⊕ Fin g) ℝ :=
  MonoidHom.toHomUnits
    { toFun := fun φ => (LinearMap.toMatrix b b (HomeoMod.homologyAction o φ)).map (Int.cast)
      map_one' := by rw [map_one, LinearMap.toMatrix_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
      map_mul' := fun φ ψ => by
        rw [map_mul, LinearMap.toMatrix_mul]
        exact (Int.castRingHom ℝ).mapMatrix.map_mul _ _ }

open scoped Classical in
/-- Meyer's matrix signature `τ(ρ φ, ρ ψ)` of two mapping classes `φ`, `ψ`: here `ρ φ` is the
matrix of the action of `φ` on `H₁(S; ℤ)` in the basis `b`, read as a real symplectic matrix, and
`τ(A, B)` is the signature of Meyer's form on the pairs `(x, y)` with
`(A⁻¹ - 1) x + (B - 1) y = 0`.

It is `0` unless both matrices are symplectic, as they are in a symplectic basis of a closed surface. -/
def HomeoMod.homologySignature (p : HomeoMod o (∅ : Set S) × HomeoMod o (∅ : Set S)) : ℤ :=
  if h : (realHomologyMatrix o b p.1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
        Matrix.symplecticGroup (Fin g) ℝ ∧
      (realHomologyMatrix o b p.2 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) ∈
        Matrix.symplecticGroup (Fin g) ℝ
  then Matrix.meyerSignature ⟨_, h.1⟩ ⟨_, h.2⟩
  else 0

end Surface
