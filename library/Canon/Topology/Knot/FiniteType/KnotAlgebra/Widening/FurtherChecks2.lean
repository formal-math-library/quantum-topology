import Canon.Topology.Knot.FiniteType.KnotAlgebra


namespace KnotAlgebraFurtherChecks2

open LaurentPolynomial

theorem crossingSign_cdm_leftTrefoil (D : Khovanov.PlaneDiagram) (i j : Fin D.n) (p q : ℝ)
    (ho : D.velocity i p = (3, -4)) (hu : D.velocity j q = (-3, -4)) :
    D.crossingSign i p j q = -1 := by
  rw [Khovanov.PlaneDiagram.crossingSign, ho, hu]
  exact sign_neg (by norm_num)

theorem coeff_three_expSubstitution_leftTrefoil :
    PowerSeries.coeff 3 (expSubstitution ℤ ℚ (1/2) (T (-2) + T (-6) - T (-8))) = 6 := by
  simp only [map_add, map_sub, LaurentPolynomial.expSubstitution, LaurentPolynomial.T,
    AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

end KnotAlgebraFurtherChecks2
