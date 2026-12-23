/-
The Chern–Simons statement from a theory with the closed values.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Level
import Canon.Verlinde.ChernSimons.Proofs.CircleReduction

/-!
# The Chern–Simons theory from a theory with the Reshetikhin–Turaev values

All clauses of the statement on the theory follow as soon as a theory has the invariants as its
numbers of closed bordisms of weight zero and numbers of the same absolute values for all
weights, since the invariant of a product of a surface and the circle is the Verlinde number.

## Main results

* `Verlinde.exists_chernSimons_tqft_of_closedValues`
-/

open QuantumGroup CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff TensorProduct

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ} {s : ℂˣ}
  [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index))]
  [Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))} {w : ℝ}

/-- A theory with the Reshetikhin–Turaev values on closed bordisms is the Chern–Simons theory. -/
theorem exists_chernSimons_tqft_of_closedValues (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ)
    {V : ExtendedSurface → ModuleCat.{0} ℂ} (Z : ExtendedTQFTB fun S => V S)
    (hinv : ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
      ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier
        X.toBordismB.orientation (Z.unit (Z.map X (Z.unit.symm 1))))
    (hweight : ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      ‖Z.unit (Z.map X (Z.unit.symm 1))‖ =
        ‖Z.unit (Z.map (⟨X.toBordismB, 0⟩ : ExtendedBordismB ExtendedSurface.empty
          ExtendedSurface.empty) (Z.unit.symm 1))‖) :
    (∀ S : ExtendedSurface, Module.Finite ℂ (V S)) ∧
      (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
        Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ
          (Tilting.quantumGroupCategory C (s ^ C.index)) g)) ∧
      (∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
        ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier
          X.toBordismB.orientation (Z.unit (Z.map X (Z.unit.symm 1)))) ∧
      (∀ (S S' : ExtendedSurface) (Y : ExtendedBordismB ExtendedSurface.empty S)
          (X : ExtendedBordismB S S') (Y' : ExtendedBordismB S' ExtendedSurface.empty)
          (W₁ : ExtendedBordismB ExtendedSurface.empty S')
          (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
          (j₁ : Y.toBordismB.carrier → W₁.toBordismB.carrier)
          (j₂ : X.toBordismB.carrier → W₁.toBordismB.carrier)
          (j₃ : W₁.toBordismB.carrier → W.toBordismB.carrier)
          (j₄ : Y'.toBordismB.carrier → W.toBordismB.carrier),
        Y.IsGluing X W₁ j₁ j₂ → W₁.IsGluing Y' W j₃ j₄ → W.weight = 0 →
        ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) W.toBordismB.carrier
          W.toBordismB.orientation
          (Z.unit (Z.map Y' (Z.map X (Z.map Y (Z.unit.symm 1)))))) ∧
      (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
        (Module.finrank ℂ (V S) : ℂ) = number C k g ∧
        ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
          Nonempty (X.toBordismB.carrier ≃ₜ S.surface.carrier × Circle) →
          Z.unit (Z.map X (Z.unit.symm 1)) = number C k g) ∧
      ∃ R : TQFT 1 (ModuleCat.{0} ℂ), Z.IsCircleReduction R ∧ IsVerlindeTheory C k R ∧
        ∃ γ : ℂ ⊗[ℤ] TensorCat.GrothendieckRing
            (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ₗ[ℂ] R.obj circle,
          γ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
          (∀ a b : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)),
            γ (1 ⊗ₜ (a * b)) = R.circleMul (γ (1 ⊗ₜ a) ⊗ₜ γ (1 ⊗ₜ b))) ∧
          ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
            R.circleCounit (γ (1 ⊗ₜ TensorCat.GrothendieckRing.mk X)) =
              (Module.finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) := by
  have hfin : ∀ S : ExtendedSurface, Module.Finite ℂ (V S) := fun S =>
    (Z.finiteDimensional_and_bijective_pairing S).1
  have hnum : ∀ (g : ℕ) (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (T : Type) [TopologicalSpace T], X.weight = 0 → Surface.IsOfType T g 0 0 →
      Nonempty (X.toBordismB.carrier ≃ₜ T × Circle) →
      Z.unit (Z.map X (Z.unit.symm 1)) = number C k g :=
    fun g X T _ h₀ hT hX => eq_number_of_isInvariant_closedBordism hC hs hθ hw (hinv X h₀) hT hX
  have hdim : ∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
      (Module.finrank ℂ (V S) : ℂ) = number C k g := fun g S hS =>
    finrank_eq_number C k Z (fun g X T _ hT hX => (hweight X).trans
      (congrArg (‖·‖) (hnum g ⟨X.toBordismB, 0⟩ T rfl hT hX))) hS
  exact ⟨hfin,
    fun g S hS => nonempty_linearEquiv_stateSpace_of_number hC hs hθ hmod hw g (hdim g S hS),
    hinv,
    fun S S' Y X Y' W₁ W j₁ j₂ j₃ j₄ h₁ h₂ h₀ => isInvariant_matrixCoefficient hinv h₁ h₂ h₀,
    fun g S hS => ⟨hdim g S hS, fun X h₀ hX => hnum g X _ h₀ hS hX⟩,
    exists_circleReduction C k Z hC hs hθ hmod hnum⟩

end Verlinde
