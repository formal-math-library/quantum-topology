import Canon.AlgebraicGeometry.DModule.DeRhamStack

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.DModule.DeRhamStack

/-- `S ↦ D_S-mod` with `!`-pullback `Algebra.inverseImage`, as a prefunctor only (no
composition law). -/
def dmodPrefunctor : AffineScheme.{0}ᵒᵖ ⥤q Cat.{0, 1} where
  obj S := Cat.of (ModuleCat.{0} (Algebra.diffOp ℤ (AffineScheme.Γ.obj S)))
  map f := (Algebra.inverseImage ((AffineScheme.Γ.map f).hom.toIntAlgHom)).toCatHom

end RT.Witnesses.AlgebraicGeometry.DModule.DeRhamStack
