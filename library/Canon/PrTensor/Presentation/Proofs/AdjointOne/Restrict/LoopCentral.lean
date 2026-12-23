/-
The two central functors of a central algebra of the vector spaces over themselves agree.
-/
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Lemmas.BraidedDualizability.VectCenterUnique

/-!
# Central algebras of the vector spaces over themselves

The vector spaces are symmetric, and a central algebra of the vector spaces over themselves has
monoidally isomorphic central functors, since there is only one cocontinuous monoidal functor from
the vector spaces to a centre. Both facts are what restrictions of modules over loops need.

* `BraidedDualizability.AdjointOne.vect_symmetry`: the double braiding is trivial.
* `BraidedDualizability.AdjointOne.exists_loopCentralIso`: the two central functors agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.AdjointOne

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

variable {k : Type u} [Field k]

/-- The braiding of the vector spaces, as a braided category of the other part of the library, is
symmetric. -/
theorem vect_symmetry (x y : (br (BrTensCat.vect k)).carrier) :
    (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _ :=
  SymmetricCategory.symmetry (C := ModuleCat.{u} k) x y

/-- The tensor product of a translated tensor category is additive. -/
local instance {A B : BrTensCat k} (C : CentralAlg A B) : MonoidalPreadditive (alg C).carrier :=
  (alg C).monoidalPreadditive

/-- The tensor product of a translated tensor category is linear. -/
local instance {A B : BrTensCat k} (C : CentralAlg A B) : MonoidalLinear k (alg C).carrier :=
  (alg C).monoidalLinear

/-- The first central functor is monoidal. -/
local instance {A B : BrTensCat k} (C : CentralAlg A B) : (alg C).central.left.Monoidal :=
  (leftBraided C).toMonoidal

/-- The second central functor is monoidal. -/
local instance {A B : BrTensCat k} (C : CentralAlg A B) : (alg C).central.right.Monoidal :=
  inferInstanceAs C.right.Monoidal

/-- A central algebra of the vector spaces over themselves has monoidally isomorphic central
functors. -/
theorem exists_loopCentralIso (K : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)) :
    ∃ e : (alg K).central.left ≅ (alg K).central.right, NatTrans.IsMonoidal e.hom :=
  @exists_monoidal_natIso_center k _ K.toTensCat K.left K.right (leftBraided K).toMonoidal
    (alg K).central.rightMonoidal (left_cocontinuous K) (right_cocontinuous K)

end BraidedDualizability.AdjointOne

end
