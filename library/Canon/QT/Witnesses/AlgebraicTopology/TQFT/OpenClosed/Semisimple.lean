import Canon.AlgebraicTopology.TQFT.OpenClosed.Semisimple
import Canon.AlgebraicTopology.TQFT.OpenClosed.Semisimple.Sanity


open CategoryTheory SpaceTime

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Semisimple

def bF2 : BField.{0, 0} (SpaceTime (ℂ × ℂ)) where
  fibre _ := FGModuleCat.{0} ℂ
  locallyTrivial _ := ⟨CategoryTheory.Equivalence.refl, ⟨fun _ _ => rfl⟩⟩

theorem bF2_fibre (x : SpaceTime (ℂ × ℂ)) :
    bF2.fibre x = FGModuleCat.{0} ℂ := rfl

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Semisimple


end
