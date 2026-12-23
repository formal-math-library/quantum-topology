import Canon.Lemmas.Frobenius.CentralTensor
import Canon.Published3.Frobenius.Comul

/-!
# The coalgebra of a Frobenius algebra

* `Published3.Frobenius.coalgebra F`: an algebra with a Frobenius structure `F` as a coalgebra.
-/

namespace Published3.Frobenius

open _root_.Frobenius.CentralTensor

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : Algebra.FrobeniusStructure k A)

/-- The comultiplication is also the map `a ↦ e (1 ⊗ a)`, because the Frobenius element `e` is
central. -/
theorem comul_eq_comulOf : comul F = comulOf F.copairing :=
  LinearMap.ext F.isBimoduleCentral

/-- The **coalgebra of a Frobenius algebra**: the comultiplication is that of the Frobenius algebra,
and the counit is the Frobenius form.

See more: carqueville-runkel-introductory-lectures-tqft p.30
See more: kock-frobenius-algebras-2d-tqft-notes p.26 -/
@[instance_reducible]
def coalgebra : Coalgebra k A where
  comul := comul F
  counit := F.counit
  coassoc := by
    rw [comul_eq_comulOf]
    exact (coalgebraOf _ _ F.isBimoduleCentral F.lid_rTensor_copairing
      F.rid_lTensor_copairing).coassoc
  rTensor_counit_comp_comul := by
    rw [comul_eq_comulOf]
    exact (coalgebraOf _ _ F.isBimoduleCentral F.lid_rTensor_copairing
      F.rid_lTensor_copairing).rTensor_counit_comp_comul
  lTensor_counit_comp_comul := by
    rw [comul_eq_comulOf]
    exact (coalgebraOf _ _ F.isBimoduleCentral F.lid_rTensor_copairing
      F.rid_lTensor_copairing).lTensor_counit_comp_comul

end Published3.Frobenius
