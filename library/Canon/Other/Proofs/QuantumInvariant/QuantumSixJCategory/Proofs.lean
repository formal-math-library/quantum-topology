import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.LevelPair
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelInvariant
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Manifold.Triangulation.Oriented
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Canon.Other.Proofs.QuantumInvariant.RTInvariant.DisjointUnion
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The modular category of quantum 6j-symbols and its two invariants: proof
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

open LusztigSpecialisation

/-- The category of a quantum group at a level is unitary and modular, and its state sum is the
squared absolute value of its surgery invariant.

Route: the category is the quotient of tilting modules at the level by negligible morphisms, with
the alcove as its simple classes and positive dimensions
(`hasPositiveDimensions_of_isLevelCategory`). Unitarity follows Wenzl: invariant forms on Weyl
modules, multiplied through the R-matrix, are positive on the singular vectors in the alcove of
products with the minuscule weights and the highest short root, by a path from `q = 1` on which
they stay nondegenerate (`exists_levelCategory_isUnitary`); the argument is uniform in the type and
uses no square root of the monodromy. For a connected manifold the value exists by
Lickorish–Wallace and is single-valued by Kirby's theorem; the state sum is the product of the
values at the two orientations by Roberts' chain mail
(`stateSum_eq_mul_of_isOrientedTriangulation`),
which in a unitary category are conjugate. Disconnected manifolds follow by splitting
triangulations along components
(`IsMultiplicativeReshetikhinTuraevValue.exists_norm_sq_eq_stateSum`). -/
theorem exists_levelCategory_isModular_norm_sq_eq_stateSum_proved {I : Type} [Fintype I]
    (D : CartanDatum I) (hD : D.IsNormalisedSimple) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : RigidCategory C) (_ : BraidedCategory C) (_ : RibbonCategory C)
      (_ : IsModularCategory ℂ C) (_ : Finite (SimpleClass C)),
      haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
      IsLevelCategory D (D.lacingNumber * (k + D.dualCoxeterNumber)) Set.univ C ∧
      IsUnitary C ∧
      Nonempty (SimpleClass C ≃
        ↥(D.fundamentalAlcove (D.lacingNumber * (k + D.dualCoxeterNumber)))) ∧
      (∀ i : SimpleClass C, (qdim ℂ i.rep).im = 0) ∧
      ∃ w : ℝ, 0 < w ∧ sphericalDim ℂ C = (w : ℂ) ∧
        IsReshetikhinTuraevValue ℂ C (Real.sqrt w : ℂ) (ManifoldOrientation.sphere 3)
          ((Real.sqrt w : ℂ))⁻¹ ∧
        ∀ M : ClosedOrientedManifold 3,
          ∃ x, IsMultiplicativeReshetikhinTuraevValue ℂ C (Real.sqrt w : ℂ) M x ∧
            (∀ N : ClosedOrientedManifold 3,
              AreOrientedHomeomorphic M.orientation N.orientation →
                ∀ y, IsMultiplicativeReshetikhinTuraevValue ℂ C (Real.sqrt w : ℂ) N y ↔ y = x) ∧
            ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
              (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier),
              T.IsOrientedTriangulation h M.orientation →
                ∃ hJ : IsCompleteSimpleFamily ℂ (fun s : SimpleClass C => s.rep),
                  StateSum.stateSum ℂ T (fun s : SimpleClass C => s.rep) hJ =
                    ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hκ : D.dualCoxeterNumber ≤ k + D.dualCoxeterNumber :=
    Nat.le_add_left _ _
  have hdvd : D.lacingNumber ∣ D.lacingNumber * (k + D.dualCoxeterNumber) := dvd_mul_right _ _
  have hle := Nat.mul_le_mul_left D.lacingNumber hκ
  obtain ⟨C, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, hC, hU⟩ :=
    exists_levelCategory_isUnitary hD hκ rfl
  obtain ⟨him, w, hw, hdim, hsph⟩ :=
    exists_sphericalDim_sphereValue_of_isLevelCategory hD hdvd hle hC
  refine ⟨C, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, hC, hU,
    nonempty_simpleClass_equiv_of_isLevelCategory hD hdvd hle hC, him,
    w, hw, hdim, hsph, fun M => ?_⟩
  haveI := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  have hroot : (Real.sqrt w : ℂ) ^ 2 = sphericalDim ℂ C := by
    rw [hdim, ← Complex.ofReal_pow, Real.sq_sqrt hw.le]
  refine IsMultiplicativeReshetikhinTuraevValue.exists_norm_sq_eq_stateSum
    (isCompleteSimpleFamily_rep ℂ) hroot (fun Y _ => ?_) M
  exact Modular.exists_levelValue (hasPositiveDimensions_of_isLevelCategory hD hdvd hle hC) hU
    hroot

end Canon
