import Canon.RingTheory.GradedAlgebra.Biangular
import Canon.RingTheory.GradedAlgebra.Biangular.Sanity
import Mathlib.GroupTheory.Perm.Basic

namespace QT.Witnesses.RingTheory.GradedAlgebra.Biangular

/-- The group ring `ℚ[S₃]`, graded by `Lσ = ℚ · σ`, is a biangular `S₃`-algebra: the
source's example (Turaev, HQFTs in dimension 2, §7.1, prose, pdf p. 42), at a non-abelian
group. -/
theorem groupRing_perm_three_isBiangularAlgebra :
    IsBiangularAlgebra (MonoidAlgebra.grade ℚ (A := ℚ) (Equiv.Perm (Fin 3))) :=
  BiangularSanity.groupRing_isBiangularAlgebra (π := Equiv.Perm (Fin 3)) (K := ℚ)

end QT.Witnesses.RingTheory.GradedAlgebra.Biangular

