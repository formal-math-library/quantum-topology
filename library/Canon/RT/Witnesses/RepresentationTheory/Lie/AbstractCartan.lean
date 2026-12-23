import Canon.RepresentationTheory.Lie.AbstractCartan
import Canon.RepresentationTheory.Lie.AbstractCartan.Sanity

noncomputable section

open LieAlgebra AbstractCartan.Sanity

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.RepresentationTheory.Lie.AbstractCartan

/-- Inhabitant: `sl₂(ℂ)` with its diagonal Cartan and base is its own Langlands dual (`A₁`). -/
example : LanglandsDualData ℂ sl2CartanBase sl2 := sl2LanglandsDual

end RT.Witnesses.RepresentationTheory.Lie.AbstractCartan

end
