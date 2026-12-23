import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Canon.AlgebraicGeometry.Variety.TangentSheaf
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic

open AlgebraicGeometry CategoryTheory Opposite

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti

/-- `T*(Spec A)`, the cotangent bundle of an affine scheme over `ℤ`.  The functions on it
that are linear on the fibres are the vector fields. -/
noncomputable abbrev cotangentAffine (A : CommRingCat.{0}) : Scheme.{0} :=
  cotangentBundle ℤ A

/-- The structure map `ℤ ⟶ 𝒪_X` of presheaves of rings on `X`. -/
noncomputable def intToStructure (X : Scheme.{0}) :
    (Functor.const (X.Opens)ᵒᵖ).obj (CommRingCat.of ℤ) ⟶ X.presheaf where
  app _ := CommRingCat.ofHom (Int.castRingHom _)
  naturality _ _ _ := by ext; simp

/-- The presheaf of differentials `Ω_X = Ω_{X/ℤ}` on a scheme, a presheaf of
`𝒪_X`-modules. -/
noncomputable def cotangentSheaf (X : Scheme.{0}) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' (intToStructure X)

attribute [local instance] HasDerivedCategory.standard in
/-- `Shv^all(T) = D(Sh(T, ℚ))` for a topological space `T`, the source's category of all
Betti sheaves once `T = X(ℂ)` is available. -/
def shvTop (T : TopCat.{0}) : Type 1 :=
  DerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℚ) T)

end RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti
