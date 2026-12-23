import Canon.AlgebraicTopology.TQFT.LandauGinzburg
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

namespace IsLocalRing

variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

def socle : Submodule R M :=
  Submodule.torsionBySet R M (maximalIdeal R)

instance instModuleResidueFieldSocle : Module (ResidueField R) (socle R M) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) (Submodule.torsionBySet R M (maximalIdeal R)))

instance instIsScalarTowerResidueFieldSocle : IsScalarTower R (ResidueField R) (socle R M) :=
  inferInstanceAs (IsScalarTower R (R ⧸ maximalIdeal R)
    (Submodule.torsionBySet R M (maximalIdeal R)))

structure IsArtinianGorenstein : Prop where
  isArtinianRing : IsArtinianRing R
  isSimpleModule_socle : IsSimpleModule R (socle R R)

end IsLocalRing

namespace MvPolynomial

variable {σ K : Type*} [Field K]

abbrev MilnorAlgebra (f : MvPolynomial σ K) : Type _ :=
  Localization ((IsUnit.submonoid K).comap (constantCoeff : MvPolynomial σ K →+* K)) ⧸
    (jacobianIdeal f).map (algebraMap (MvPolynomial σ K)
      (Localization ((IsUnit.submonoid K).comap (constantCoeff : MvPolynomial σ K →+* K))))

end MvPolynomial

end
