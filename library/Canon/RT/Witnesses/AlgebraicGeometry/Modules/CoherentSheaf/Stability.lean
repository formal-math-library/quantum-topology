import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Higgs
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Sanity

universe u

open CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.Modules.CoherentSheaf.Stability

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- The trivial Higgs line bundle `(𝒪, 0)` on `ℙ⁰_ℚ = Spec ℚ` (Simpson: a Higgs bundle with
`θ = 0` is a vector bundle), with the polarisation data `hilbertDataSpecRat`. -/
noncomputable def trivialHiggsLineBundle :
    (Spec (.of ℚ)).HiggsSheaf hilbertDataSpecRat where
  sheaf := (SheafOfModules.unit _ : (Spec (.of ℚ)).Modules)
  field := (0 : ((SheafOfModules.unit _ : (Spec (.of ℚ)).Modules) ⟶ _))

/-- The underlying sheaf of `trivialHiggsLineBundle` has Hilbert polynomial `1`. -/
theorem hilbertPoly_trivialHiggsLineBundle :
    hilbertDataSpecRat.hilbertPoly trivialHiggsLineBundle.sheaf = 1 :=
  SpecField.hilbertPoly_unit_specField

/-- The underlying sheaf of `trivialHiggsLineBundle` has rank one (it is a line bundle). -/
theorem genericRank_trivialHiggsLineBundle :
    hilbertDataSpecRat.genericRank trivialHiggsLineBundle.sheaf = 1 := by
  have hr : hilbertDataSpecRat.ambientDegree = 1 := SpecField.rank_unit_specField
  have h : hilbertDataSpecRat.hilbertPoly (SheafOfModules.unit _) = 1 :=
    SpecField.hilbertPoly_unit_specField
  simp only [HilbertPolynomialData.genericRank, hr, trivialHiggsLineBundle, h]
  simp

/-- The Higgs field of `trivialHiggsLineBundle` is zero. -/
theorem field_trivialHiggsLineBundle : trivialHiggsLineBundle.field = 0 := rfl

end RT.Witnesses.AlgebraicGeometry.Modules.CoherentSheaf.Stability

