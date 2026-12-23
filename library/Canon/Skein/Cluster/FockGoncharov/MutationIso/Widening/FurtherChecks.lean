import Canon.Skein.Cluster.FockGoncharov.MutationIso

noncomputable section

open AlgebraicGeometry Module latticeTorus

namespace ClusterEnsemble.MutationIsoFurtherChecks

open LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- Characterisation (the source's (15)): a seed isomorphism `σ` pulls the character of the
quasidual basis vector `f'_{σ a}` back to that of `f_a`, `σ^* A'_{σ a} = A_a`, for every seed
isomorphism (`Canon.Skein.Cluster.FockGoncharov.MutationIso`).
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered.
Catalogue: qt-con-seed-mutation-as-positive-birational-isomorphism. -/
theorem aIso_iso_basis {s t : LatticeSeed I Λ} (e : s.Iso t) (a : I) :
    (ClusterStep.iso e).aIso.pullback
      (algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.aPositive t).Λ)
      (torusScheme ℚ (LatticeSeed.aPositive t).Λ).functionField
      (AddMonoidAlgebra.single (t.quasidualBasis (e.σ a)) (1 : ℚ))) =
      algebraMap (AddMonoidAlgebra ℚ (LatticeSeed.aPositive s).Λ)
        (torusScheme ℚ (LatticeSeed.aPositive s).Λ).functionField
        (AddMonoidAlgebra.single (s.quasidualBasis a) (1 : ℚ)) := by
  have h := monomialPullback_algebraMap (Λ₁ := s.aPositive.Λ) (Λ₂ := t.aPositive.Λ)
    (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toAddEquiv
    (AddMonoidAlgebra.single (t.quasidualBasis (e.σ a)) (1 : ℚ))
  replace h := h.trans (congrArg (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ)
    (torusScheme ℚ s.aPositive.Λ).functionField)
    (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
  refine h.trans (congrArg (fun w => algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ)
    (torusScheme ℚ s.aPositive.Λ).functionField (AddMonoidAlgebra.single w (1 : ℚ))) ?_)
  exact (Basis.equiv_apply (b := t.quasidualBasis) (b' := s.quasidualBasis) (e := e.σ.symm)
    (e.σ a)).trans (congrArg s.quasidualBasis (e.σ.symm_apply_apply a))

end ClusterEnsemble.MutationIsoFurtherChecks
