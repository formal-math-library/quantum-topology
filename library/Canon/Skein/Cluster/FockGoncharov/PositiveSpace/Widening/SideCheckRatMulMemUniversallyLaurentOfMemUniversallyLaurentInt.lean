import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity

namespace PositiveSpaceSanity

open CategoryTheory AlgebraicGeometry

/-- Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem rat_mul_mem_universallyLaurent_of_mem_universallyLaurentInt (X : PositiveSpace.{0})
    (α : X.G) (q : ℚ) {F : (torusScheme ℚ (X.ψ.obj α).Λ).functionField}
    (hF : F ∈ X.universallyLaurentInt α) :
    algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) _ (AddMonoidAlgebra.single 0 q) * F ∈
      X.universallyLaurent α := by
  refine Subring.mul_mem _ ?_ (universallyLaurentInt_le_universallyLaurent X α hF)
  simp only [PositiveSpace.universallyLaurent, Subring.mem_iInf, Subring.mem_comap]
  intro β f
  refine ⟨AddMonoidAlgebra.single 0 q, ?_⟩
  exact RingHom.congr_fun (Subsingleton.elim
    ((algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _).comp AddMonoidAlgebra.singleZeroRingHom)
    (((X.ψ.map f).pullback.toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ) _)).comp
      AddMonoidAlgebra.singleZeroRingHom)) q

end PositiveSpaceSanity
