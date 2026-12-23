/-
The Chern–Simons theory of Reshetikhin and Turaev: proof.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.ConnectedPositivity
import Canon.Bridge.Proofs.ReshetikhinTuraev.JoinValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.PositivityDescent
import Canon.Verlinde.ChernSimons.Proofs.Category
import Canon.Verlinde.ChernSimons.Proofs.OfTheory
import Canon.Verlinde.ChernSimons.Proofs.TheoryExistence
import Canon.Verlinde.ChernSimons.Statements

/-!
# The Chern–Simons theory of Reshetikhin and Turaev exists

The category of a level is modular.  The phased invariants of closed classes of a unitary model
of it are reflection positive: connected fillings of connected surfaces have doubles presented by
doubled links, whose colouring sums are positive, and joins of surfaces multiply the pairings by
a positive number.  So they are the numbers of a theory on extended surfaces, and the dimensions
and the reduction along the circle of such a theory are given by the values on products with the
circle, the Verlinde numbers.

## Main results

* `Verlinde.exists_chernSimons_tqft_proved`
-/

open QuantumGroup CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff TensorProduct

namespace Verlinde

/-- The Chern–Simons theory of Reshetikhin and Turaev of a simple Lie algebra at a level.

Route: the quotient of the tilting modules is modular with Weyl's sine quotients as dimensions
(`exists_levelCategory`, from
`Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular`).  The surgery formula is an
invariant of closed 3-manifolds (`ReshetikhinTuraev.exists_closedInvariant`): each is a surgery on
the sphere by the theorem of Lickorish and Wallace
(`Canon.exists_isSurgeryEquivalent_orientedSphereThree`), and the choice of the link does not matter
by Kirby's theorem
(`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`).
Its weights cancel the framing anomaly
(`Canon.WeightedBordism.weight_comp_reverse_eq_signature`).  Departure: the theory is not
Turaev's, built from ribbon graphs in handlebodies; it is reconstructed from the closed invariant
of a unitary model of the category (`Verlinde.exists_extendedTQFT_of_positive`), which is reflection
positive (`Canon.ExtendedSurface.isPositive_of_connectedSpace`, and `Canon.BoundaryJoin.exists_join`
with `Canon.ExtendedSurface.isPositive_of_join` for several components).  So its spaces are
identified with the state spaces by dimension alone: a product with the circle has the Verlinde
number (`eq_number_of_isInvariant_closedBordism`), which is a trace
(`BordismB.ExtendedTQFTB.exists_closed_prod_circle_eq_finrank`) and, by Verlinde's formula, the
dimension of the state space (`TensorCat.IsModular.natCast_finrank_unit_hom_tensorPow`).  The
reduction along the circle is known from these numbers by the structure of semisimple Frobenius
algebras (`FrobeniusAlgebra.exists_algEquiv_pi_of_counit_pow`). -/
theorem exists_chernSimons_tqft_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index))) :
    ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      TensorCat.IsModular ℂ θ ∧
      ∃ (_ : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))))
        (w : ℝ), 0 < w ∧
        (w : ℂ) = TensorCat.premodularDim ℂ θ ∧
        ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
          (∀ S : ExtendedSurface, Module.Finite ℂ (V S)) ∧
          (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
            Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ
              (Tilting.quantumGroupCategory C (s ^ C.index)) g)) ∧
          (∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
            ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier
              X.toBordismB.orientation
              (Z.unit (Z.map X (Z.unit.symm 1)))) ∧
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
                  (Module.finrank ℂ
                    (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) := by
  obtain ⟨b, r, B, θ, hθ, hmod, hfin, -, -, w, hw0, -, hw⟩ := exists_levelCategory C hC k s hs
  obtain ⟨V, Z, hinv, hweight⟩ := exists_extendedTQFT_of_positive hC hs hθ hmod hw0 hw
    fun U _ _ _ _ _ _ _ _ _ _ _ hU hpU D c τ hD0 hD hc hcc hτ _ hcomp hdag =>
      Canon.ExtendedSurface.isPositive_of_join hcomp hdag
        (fun F _ => Canon.ExtendedSurface.isPositive_of_connectedSpace hU hpU hD0 hD hc hcc hτ
          hcomp hdag F)
        fun S S' _ _ => by
          obtain ⟨F, J, -, hcard, hJ⟩ := Canon.BoundaryJoin.exists_join hD hτ S S'
          exact ⟨F, J, hcard, D, hD0, hJ⟩
  exact ⟨b, r, B, θ, hθ, hmod, hfin, w, hw0, hw, V, Z,
    exists_chernSimons_tqft_of_closedValues hC hs hθ hmod hw Z hinv hweight⟩

end Verlinde
