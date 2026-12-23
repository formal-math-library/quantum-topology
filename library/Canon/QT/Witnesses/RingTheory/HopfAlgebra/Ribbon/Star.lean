import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Canon.RingTheory.HopfAlgebra.Ribbon.Star.Sanity

noncomputable section

open TensorProduct HopfAlgebra

namespace QT.Witnesses.RingTheory.HopfAlgebra.Ribbon.Star

attribute [local instance] groupAlgebraStarRing groupAlgebraStarModule

/-- **Inhabitant.** `(ℂ[ℤ], 1 ⊗ 1)` as a quasitriangular Hopf `*`-algebra. -/
example : IsQuasitriangularStar (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) :=
  isQuasitriangularStar_laurent

/-- **Inhabitant.** `(ℂ[ℤ], 1 ⊗ 1, 1)` as a ribbon Hopf `*`-algebra. -/
example : IsRibbonStar (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1 := isRibbonStar_laurent

/-- **Inhabitant.** The twist equivalence of `(ℂ[ℤ], 1 ⊗ 1, 1)` by `F = T ⊗ T`. -/
example : StarTwistEquiv (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1
    (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1 :=
  starTwistEquiv_laurent

end QT.Witnesses.RingTheory.HopfAlgebra.Ribbon.Star
