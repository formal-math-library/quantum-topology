/-
A pre-modular category is modular exactly when its Müger centre is trivial.
-/
import Canon.FurtherTheorems.LocalModules.Proofs.SquareCriterion

/-!
# Modular tensor categories and the Müger centre

Over an algebraically closed field of characteristic zero the S-matrix of a pre-modular category is
invertible exactly when the braiding is as far from symmetric as possible: only the sums of copies
of the unit object braid trivially with everything.

## Main results

* `TensorCat.isModularTensorCategory_iff_hasTrivialMugerCenter`
-/

universe w v u

open CategoryTheory

namespace TensorCat

/-- **A pre-modular category is modular exactly when its Müger centre is trivial**, over an
algebraically closed field of characteristic zero. -/
theorem isModularTensorCategory_iff_hasTrivialMugerCenter (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} :
    IsModularTensorCategory k θ ↔ IsPremodular k θ ∧ HasTrivialMugerCenter C :=
  ⟨fun h => ⟨h.1, h.hasTrivialMugerCenter k⟩, fun h =>
    FurtherTheorems.LocalModules.isModularTensorCategory_of_hasTrivialMugerCenter k h.1 h.2⟩

end TensorCat
