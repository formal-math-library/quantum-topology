import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Basic
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Twist

/-!
# Test functors out of the square-zero extension of vector spaces

An object `s` of a braided tensor category `X` gives a braided cocontinuous linear functor from
the square-zero extension of vector spaces to that of `X`, sending the unit in degree one to `s`
in degree one.

## Main definitions

* `BraidedDualizability.BrTensModel.Duals.sqzTest`: the functor.
* `BraidedDualizability.BrTensModel.Duals.sqzTestOneIso`: its value at the unit in degree one.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory PrTensor

namespace BraidedDualizability.BrTensModel.Duals

universe u

variable {k : Type u} [Field k] (X : BrTensCat k) (s : X.carrier)

attribute [local instance] hasBinaryBiproducts hasZeroObject Objects.monoidalPreadditive
  Objects.monoidalLinear Objects.hasCoproducts Objects.preservesColimits_tensorRight

/-- The functor `V ↦ V ⊗ 𝟙` between the carriers. -/
abbrev sqzScalars : (BrTensCat.vect k).carrier ⥤ X.carrier := Objects.scalars X

/-- The scalars are braided. -/
instance sqzScalarsBraided : (sqzScalars X).Braided := Objects.scalarsBraided X

/-- The scalars are additive. -/
instance sqzScalarsAdditive : (sqzScalars X).Additive :=
  (Objects.isCocontinuousLinear_scalars X).additive

/-- The test functor `(V, W) ↦ (V ⊗ 𝟙, (W ⊗ 𝟙) ⊗ s)`. -/
abbrev sqzTest : (sqz (BrTensCat.vect k)).carrier ⥤ (sqz X).carrier :=
  SquareZero.twist (sqzScalars X) s

/-- The test functor is braided. -/
instance sqzTestBraided : (sqzTest X s).Braided :=
  SquareZero.twistBraided (sqzScalars X) s fun V ↦
    PrTensorLemmas.braiding_comp_braiding_of_monoidal (PrTensorLemmas.unitFunctor k X.carrier) V s

/-- The test functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_sqzTest : Canon.IsCocontinuousLinear k (sqzTest X s) := by
  have : (sqzScalars X).Linear k := (Objects.isCocontinuousLinear_scalars X).linear
  have : PreservesColimitsOfSize.{u, u} (sqzScalars X) :=
    (Objects.isCocontinuousLinear_scalars X).preservesColimits
  exact ⟨inferInstanceAs (SquareZero.twist (sqzScalars X) s).Additive,
    inferInstanceAs ((SquareZero.twist (sqzScalars X) s).Linear k),
    SquareZero.preservesColimits_twist (sqzScalars X) s⟩

/-- The test functor sends the unit in degree one to `s` in degree one. -/
def sqzTestOneIso :
    (sqzTest X s).obj ((sqzOne (BrTensCat.vect k)).obj (𝟙_ (BrTensCat.vect k).carrier)) ≅
      (sqzOne X).obj s :=
  SquareZero.isoInOne ((sqzScalars X).map_isZero (isZero_zero _)) ≪≫
    (sqzOne X).mapIso
      (whiskerRightIso (Functor.Monoidal.εIso (sqzScalars X)).symm s ≪≫ λ_ s)

open Canon.Bridge.PrTensorCells in
attribute [local instance] brBraided in
/-- Every object is the image of the unit in degree one under a test functor. -/
theorem exists_sqzTest :
    ∃ (G : (br (sqz (BrTensCat.vect k))).carrier ⥤ (br (sqz X)).carrier) (_ : G.Braided),
      Canon.IsCocontinuousLinear k G ∧
        Nonempty (G.obj ((sqzOne (BrTensCat.vect k)).obj (𝟙_ (BrTensCat.vect k).carrier)) ≅
          (sqzOne X).obj s) :=
  ⟨sqzTest X s, sqzTestBraided X s, isCocontinuousLinear_sqzTest X s, ⟨sqzTestOneIso X s⟩⟩

end BraidedDualizability.BrTensModel.Duals

end
