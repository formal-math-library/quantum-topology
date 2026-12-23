import Canon.Skein.Cluster.Ensemble.Mutation.Sanity


noncomputable section
open CategoryTheory AlgebraicGeometry Module
namespace ClusterAlgebra.Feed.MutationSanity

theorem mutateAPrime_eq_character_basisChangeDual {I : Type} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (i : Feed I) (k a : I)
    (χ : Multiplicative i.toFeedLattice.dualLattice →* Kˣ) :
    i.mutateAPrime k (fun j => (χ (.ofAdd (i.toFeedLattice.quasidualBasis j)) : K)) a =
      (χ (.ofAdd (i.basisChangeDual k ((i.mutate k).toFeedLattice.quasidualBasis a))) : K) := by
  rw [Feed.basisChangeDual, Basis.equiv_apply, Equiv.refl_apply, Basis.map_apply,
    dualMutationAut_apply, toFeed_toFeedLattice]
  by_cases h : a = k
  · subst h
    rw [if_pos rfl, Feed.mutateAPrime, Function.update_self, Feed.monomialMinus, ofAdd_add,
      map_mul, ofAdd_neg, map_inv, ofAdd_sum, map_prod, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.coe_prod, div_eq_mul_inv, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val, ← Int.toNat_eq_max, zpow_natCast]
  · rw [if_neg h, Feed.mutateAPrime, Function.update_of_ne h]

end ClusterAlgebra.Feed.MutationSanity
end
