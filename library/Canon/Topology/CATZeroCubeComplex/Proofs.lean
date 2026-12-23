/-
Proof that cubulated hyperbolic groups are virtually special.
-/
import Canon.Lemmas.CubeComplex.Agol.FillableSystems
import Canon.Lemmas.CubeComplex.Filling.DeepImages
import Canon.Lemmas.CubeComplex.Filling.ImagesGood
import Canon.Lemmas.CubeComplex.Filling.LinkedFillable
import Canon.Lemmas.Topology.CubeComplex.CATZero.VirtuallySpecial
import Canon.Topology.CATZeroCubeComplex.Statements

/-!
# Cubulated hyperbolic groups are virtually special: proof

Agol's theorem, by induction on hyperplanes.
-/

universe u v

namespace CubeComplex

attribute [local instance high] MulAction.instMulAction

/-- Cubulated word-hyperbolic groups are virtually special.

Route: separable quasiconvex subgroups give the special quotient by the Haglund–Wise criterion
(`CubeComplex.IsCATZero.exists_special_quotient_of_isSeparable`). They are proved for all cubulated
groups by induction on hyperplanes (`HalfspaceSystem.induction_on_hyperplanes`): Agol's weak
separation gives a kernel with finite images of the hyperplane stabilisers
(`DehnFilling.exists_normal_finite_image`), whose walls are coloured
(`Agol.exists_invariant_colouring_measure`) and glued into a special action
(`Agol.exists_finiteIndex_isSpecialAction`), and virtual retractions onto quasiconvex subgroups
give separability (`HalfspaceSystem.IsSpecialAction.isSeparable_of_isQuasiconvex`). The malnormal
special quotient theorem enters in two halves: some filling below each threshold is cubulated
(`Agol.exists_filling_hasProperCofiniteSystem`) and deep cubulated fillings keep separability
(`Filling.exists_deep_hasSeparableQuasiconvexSubgroups`), by the malnormal combination theorem
(`Agol.hasCombinations`).
Departures: virtual specialness is carried as separability of quasiconvex subgroups; fillings are
cubulated by parity walls of linked hyperplanes in place of Hsu–Wise walls, and their separability
goes by induction on classes of hyperplanes, a hierarchy inside one median graph; the gluing
equalises facet stabilisers by imitators, so it needs no special quotient or combination theorem
of its own. -/
theorem IsCATZero.exists_finiteIndex_isSpecial_quotient_proved {G : Type u} [Group G]
    (hG : Group.IsWordHyperbolic G) {X : Type v} [TopologicalSpace X] [MulAction G X]
    {K : CubeComplex X} (hK : K.IsCATZero) (haction : K.IsCubicalAction G)
    [ProperlyDiscontinuousSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCancelSMul H X ∧
      ∃ L : CubeComplex (MulAction.orbitRel.Quotient H X),
        K.IsQuotientComplex H L ∧ L.IsSpecial :=
  hK.exists_special_quotient_of_forall_halfspaceSystem
    (fun _ _ _ _ _ _ Y hG hstep _ _ hnext hstab hused =>
      Agol.hasSeparableQuasiconvexSubgroups_of_fillings
        (Agol.isFillable_hasProperCofiniteSystem
          (fun hH ha hq hm hg => Agol.exists_filling_hasProperCofiniteSystem hH ha hq hm hg)
          fun hH ha hg hq hm => Filling.exists_deep_hasSeparableQuasiconvexSubgroups
            (fun hS hR hN hL K _ hK => hS.hasSeparableQuasiconvexSubgroups_quotient hR hN hL K hK)
            hH ha hg hq hm)
        Y hG hstep hnext hstab hused)
    haction hG

end CubeComplex
