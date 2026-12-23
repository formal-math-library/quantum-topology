import Canon.AlgebraicTopology.RationalHomotopy.PLDeRham
import Canon.AlgebraicTopology.RationalHomotopy.PLDeRham.Sanity

namespace RT.Witnesses.AlgebraicTopology.RationalHomotopy.PLDeRham

open BigradedDGAlgebraTower

/-- The tower `n ↦ (ℤ/3ⁿ⁺¹)[Ω]` has `Ω ≠ 0` at every level and non-injective transitions. -/
theorem omegaTowerThree_nondegenerate :
    (∀ n, omegaTowerThree.omega n ≠ 0) ∧
      ∀ n, ¬ Function.Injective (omegaTowerThree.transition n) :=
  ⟨omegaTowerThree_omega_ne_zero, omegaTowerThree_transition_not_injective⟩

end RT.Witnesses.AlgebraicTopology.RationalHomotopy.PLDeRham
