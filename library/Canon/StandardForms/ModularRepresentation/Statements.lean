import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Modular
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The modular representation: unitarity and complex conjugate

For a modular category over the complex numbers every element of `SL(2, ℤ)` acts in the
modular representation by the class of a unitary matrix, and the representation is the
entrywise complex conjugate of the one made with the S-matrix `(s_{a, b})` and the inverse
twists.
-/

universe v u

namespace StandardForms.ModularRepresentation

open CategoryTheory MonoidalCategory Matrix MatrixGroups TensorCat

/-- Let `C` be a modular category over `ℂ` with twist `θ`, and let `D` be a complex number whose
square is the global dimension `dim C`.

* `dim C` is a positive real number, and it equals `|D|²`.
* The modular representation `TensorCat.modularRep` sends `S = !![0, -1; 1, 0]` to the class of
  the matrix `(s_{a^*, b})` and `T = !![1, 1; 0, 1]` to the class of `diag (θ_a)`.
* The matrices `D⁻¹ (s_{a^*, b})` and `diag (θ_a)` are unitary, and every element of `SL(2, ℤ)`
  acts by the class of a unitary matrix.
* There is exactly one projective representation that sends `S` to the class of `(s_{a, b})`
  and `T` to the class of `diag (θ_a⁻¹)`, and the modular representation is its entrywise
  complex conjugate: whenever a matrix `M` represents the image of `g` in the former, the
  matrix of the conjugate entries represents its image in the latter.

Catalogue: qt-thm-w-std-one-named-modular-representation

Convention: the basis of `ℂ^I` is indexed by `TensorCat.SimpleClass C`, entries are read on chosen representatives, and the generators and conventions are those of `TensorCat.modularRep`. -/
theorem modularRep_unitary_and_eq_conj {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) (D : ℂ) (hD : D ^ 2 = globalDim ℂ C) :
    (∃ d : ℝ, 0 < d ∧ globalDim ℂ C = d ∧ ‖D‖ ^ 2 = d) ∧
    (∃ A B : GL (SimpleClass C) ℂ,
      (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = dualSMatrix ℂ θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = twistMatrix ℂ θ ∧
      modularRep ℂ θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep ℂ θ ModularGroup.T = ProjGenLinGroup.mk B) ∧
    D⁻¹ • dualSMatrix ℂ θ ∈ unitaryGroup (SimpleClass C) ℂ ∧
    twistMatrix ℂ θ ∈ unitaryGroup (SimpleClass C) ℂ ∧
    (∀ g : SL(2, ℤ), ∃ M : GL (SimpleClass C) ℂ,
      (M : Matrix (SimpleClass C) (SimpleClass C) ℂ) ∈ unitaryGroup (SimpleClass C) ℂ ∧
      modularRep ℂ θ g = ProjGenLinGroup.mk M) ∧
    ∃ A B : GL (SimpleClass C) ℂ,
      (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = sMatrix ℂ θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = tMatrix ℂ θ ∧
      ∃ ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ,
        (∀ ρ' : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ,
          ρ' ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ' ModularGroup.T = ProjGenLinGroup.mk B ↔
            ρ' = ρ) ∧
        ∀ (g : SL(2, ℤ)) (M : GL (SimpleClass C) ℂ), ρ g = ProjGenLinGroup.mk M →
          modularRep ℂ θ g =
            ProjGenLinGroup.mk (GeneralLinearGroup.map (starRingEnd ℂ) M) :=
  sorry

end StandardForms.ModularRepresentation
