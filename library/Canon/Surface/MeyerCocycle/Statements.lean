import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Canon.Surface.ClosedOriented
import Canon.LinearAlgebra.MeyerSignature
import Canon.Surface.SymplecticBasis

/-!
# The class of Meyer's signature cocycle

In genus at least three the second cohomology of the mapping class group of a closed surface is
infinite cyclic, and the class of the signature cocycle is four times a generator, up to sign.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology
open scoped Matrix

namespace Surface

/-- **Meyer's signature class.** Let `S` be a closed oriented surface of genus `g ≥ 3` and `G`
its mapping class group by homeomorphisms.  Then `H²(G; ℤ)` is infinite cyclic, `H₁(S; ℤ)` has a
symplectic basis, the form `J(x₁ + y₁, (1 - B) y₂)` on `V_{A,B}` is symmetric for real symplectic
`A`, `B`, and for every symplectic basis the matrices `ρ φ` of `G` are symplectic, the
function `(φ, ψ) ↦ τ(ρ φ, ρ ψ)` of Meyer's `τ` is an inhomogeneous two-cocycle, and its class is
`4 u` or `-4 u` for a generator `u` of `H²(G; ℤ)`.

Convention: the surface is a type of the lowest universe, as integral group cohomology asks; a closed surface carries its smooth structure, as `Surface.ClosedOriented` does.
Catalogue: qt-thm-w-meyer-s-signature-class-is-four-times-a-generato
First proved or stated (we believe): Meyer (1973), Die Signatur von Flächenbündeln; Harer (1983), The second homology group of the mapping class group of an orientable surface [g ≥ 5]; Korkmaz, Stipsicz (2003), The second homology groups of mapping class groups of oriented surfaces [g = 3, 4]. -/
theorem meyerCocycle_class {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    Nonempty (groupCohomology.H2
        (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ) ≃+ ℤ) ∧
    (∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S)), IsSymplecticBasis Sg.orientation b) ∧
    (∀ A B : Matrix.symplecticGroup (Fin g) ℝ, ∀ x₁ y₁ x₂ y₂ : Fin g ⊕ Fin g → ℝ,
      ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₁ + (B.1 - 1) *ᵥ y₁ = 0 →
      ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₂ + (B.1 - 1) *ᵥ y₂ = 0 →
        (x₁ + y₁) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₂) =
          (x₂ + y₂) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₁)) ∧
    ∀ b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S)), IsSymplecticBasis Sg.orientation b →
      (∀ φ : HomeoMod Sg.orientation (∅ : Set S),
        LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation φ) ∈
          Matrix.symplecticGroup (Fin g) ℤ) ∧
      ∃ hρ : ∀ φ : HomeoMod Sg.orientation (∅ : Set S),
          (LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation φ)).map
              (Int.cast : ℤ → ℝ) ∈ Matrix.symplecticGroup (Fin g) ℝ,
      ∃ h : (fun p => Matrix.meyerSignature ⟨_, hρ p.1⟩ ⟨_, hρ p.2⟩) ∈
          groupCohomology.cocycles₂ (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
        ∃ u : groupCohomology.H2 (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
          Submodule.span ℤ {u} = ⊤ ∧
            (groupCohomology.H2π _ ⟨_, h⟩ = (4 : ℤ) • u ∨
              groupCohomology.H2π _ ⟨_, h⟩ = -((4 : ℤ) • u)) :=
  sorry

end Surface
