import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Canon.AlgebraicGeometry.Perverse.NearbyCycles.Sanity

open AlgebraicGeometry Scheme

namespace RT.Witnesses.AlgebraicGeometry.Perverse.NearbyCycles

example : Nonempty (TameTraitExtension.{0} 3) := WittTrait.nonempty_tameTraitExtension

example : Nonempty (PullPushFormalism.VanishingCycles WittTrait.pointFormalism
    WittTrait.closedPoint WittTrait.specialization) :=
  WittTrait.nonempty_vanishingCycles

end RT.Witnesses.AlgebraicGeometry.Perverse.NearbyCycles
