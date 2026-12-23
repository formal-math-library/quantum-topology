/-
Tests for the right action of a braided tensor category on a centered bimodule category.
-/
import Canon.PrTensor.RegularAlgebra
import Canon.Published3.PrTensor.CenteredAction

namespace Published3.CenteredActionSanity

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] centeredRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The centered structure identifies the action of `b` with its action from the left through the
source `C`. -/
theorem nonempty_iso_left (M : CenteredBimod C D) (m : M.carrier) (b : B.carrier) :
    Nonempty ((C.right.obj b).1 ⊙ₗ m ≅ (m ⊙ᵣ b : M.carrier)) :=
  ⟨M.centering (𝟙_ A.carrier, b) m⟩

/-- The object `m ⊙ᵣ b` of a braided tensor category `A`, for its action on the identity bimodule
category of its regular algebra. -/
noncomputable abbrev regularAction (A : BrTensCat k) (m b : A.carrier) : A.carrier :=
  (m ⊙ᵣ b : (CenteredBimod.regular (CentralAlg.regular A)).carrier)

/-- On the identity bimodule category of its regular algebra, a braided tensor category acts by its
tensor product. -/
theorem nonempty_iso_tensor (A : BrTensCat k) (m b : A.carrier) :
    Nonempty (regularAction A m b ≅ m ⊗ b) :=
  ⟨whiskerLeftIso m (λ_ b)⟩

/-- The vector space `m ⊙ᵣ b`, for the action of vector spaces on vector spaces. -/
noncomputable def vectAction (m b : ModuleCat.{u} k) : ModuleCat.{u} k :=
  regularAction (BrTensCat.vect k) m b

/-- Vector spaces act on vector spaces by the tensor product, so dimensions multiply. -/
theorem finrank_vectAction (m b : ModuleCat.{u} k) :
    Module.finrank k (vectAction m b) = Module.finrank k m * Module.finrank k b := by
  obtain ⟨e⟩ := nonempty_iso_tensor (BrTensCat.vect k) m b
  have e' : vectAction m b ≅ (m ⊗ b : ModuleCat.{u} k) := e
  exact e'.toLinearEquiv.finrank_eq.trans (Module.finrank_tensorProduct (R := k))

end Published3.CenteredActionSanity
