/-
The proof that the vacua of `sl(N)` at level `K` form a modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.Statements
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor

/-!
# Conformal blocks form a modular functor

The covariantly constant sections of the vacua, with their images under morphisms, their products
on disjoint unions and their sewing, satisfy the axioms of a modular functor.

## Main results

* `FarTopology.ConformalBlocks.exists_isVacuaModularFunctor_proved`
-/

namespace FarTopology.ConformalBlocks

/-- **The conformal blocks of `sl(N)` at level `K` form a modular functor** (Tsuchiya, Ueno and
Yamada; Andersen and Ueno).

Route: finite dimension of the vacua is `FarTopology.ConformalBlocks.finiteDimensional_vacua`;
propagation of vacua is `FarTopology.ConformalBlocks.exists_dualAnnihilator_equiv_forgetNone`;
the ghost vacua have the frames of `FurtherNotions.Ghost.exists_isPreferredFrame`, with the connection
form of `FurtherNotions.Ghost.exists_isConnectionForm` and the logarithms of
`FarTopology.ConformalBlocks.existsUnique_isFrameLogarithm`; flatness of the connection of the
product is `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.isFlatOnVacua`, parallel
transport is `FarTopology.ConformalBlocks.hasParallelTransport`, and so a section is determined by
its vacuum at one curve, `FarTopology.ConformalBlocks.bijective_vacuumValue`; morphisms act by
`FarTopology.ConformalBlocks.existsUnique_isSectionImage` and disjoint unions by
`FarTopology.ConformalBlocks.exists_labeledProduct_equiv_of_bijective`; the sewing elements are
`FarTopology.ConformalBlocks.exists_sewingFamily`, factorisation is
`FarTopology.ConformalBlocks.eq_zero_of_hasSum_sewingTensor` with
`FarTopology.ConformalBlocks.eventually_finrank_vacua_le`, convergence and flatness of the sewn
series are `FarTopology.ConformalBlocks.exists_sewnForm_germ`, the glueing isomorphisms
`FarTopology.ConformalBlocks.exists_isSewnNear_equiv_of_germ` and their commutation
`FarTopology.ConformalBlocks.isSectionImage_sewing_comm`; glueing respects morphisms by
`FarTopology.ConformalBlocks.isSectionImage_of_isGluedMorphism` and disjoint unions by
`FarTopology.ConformalBlocks.glueing_sum_left` and
`FarTopology.ConformalBlocks.glueing_sum_right`; the sections of an empty surface form a line by
`FarTopology.ConformalBlocks.finrank_sectionSpace_empty`; the dimensions on the sphere are
`FarTopology.ConformalBlocks.finrank_vacua_markedSphere_one` and
`FarTopology.ConformalBlocks.finrank_vacua_markedSphere_two`.  The frames of the abelian vacua at
two Lagrangian subgroups differ by an exponent with the derivative
`FarTopology.ConformalBlocks.hasDerivAt_of_isFrameExponent`, additive up to the Maslov index by
`FarTopology.ConformalBlocks.IsFrameExponent.add_sub`.  Departures: the abelian vacua are read in
these frames instead of being constructed; sections are carried along smooth paths of curves instead
of over Teichmüller space; commutation is proved by uniqueness of asymptotic coefficients along a
path of the two parameters instead of on a family over a bidisc; `K ≥ 1` is not used. -/
theorem exists_isVacuaModularFunctor_proved {N K : ℕ} (hN : 2 ≤ N) (_hK : 1 ≤ K) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor V :=
  exists_isVacuaIdentification_level hN K

end FarTopology.ConformalBlocks
