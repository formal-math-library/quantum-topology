import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RealValues

/-!
# The skein algebras at opposite parameters

A sign of framed links in the thickening of a connected surface, which flips at Kauffman triples,
identifies the skein algebra at `A` with that at `-A`.

## Main results

* `Canon.SkeinAlgebra.nonempty_algEquiv_neg`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F]

/-- On a connected surface without boundary the skein algebras at `A` and `-A` are isomorphic. -/
theorem nonempty_algEquiv_neg (hE : Module.finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Nonempty (SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R (-A)) := by
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : ContractibleSpace openUnitInterval :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  obtain ⟨s, hs, hcirc⟩ := Skein.exists_isFlipSign (I := I.prod 𝓘(ℝ))
    (o := Skein.thickeningOrientation o)
    (by rw [Module.finrank_prod, hE, Module.finrank_self])
  exact ⟨(exists_signEquiv (R := R) hs hcirc rfl).choose⟩

end Canon.SkeinAlgebra

end
