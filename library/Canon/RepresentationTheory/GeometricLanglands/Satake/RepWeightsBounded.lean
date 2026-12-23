import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.LinearAlgebra.RootSystem.Chamber
import Canon.AlgebraicGeometry.FlagVariety.LineBundle


universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) {V : Type u} [AddCommGroup V]
  [Module k V]

def WeightsBoundedBy (b : G.rootDatum.Base) (l : X)
    (ρ : Representation (convPointsFunctor k H) V) : Prop :=
  ∀ μ, G.weightSpace ρ μ ≠ ⊥ → b.flip.DominanceLE μ l

end HopfAlgebra.SplitReductiveGroup
