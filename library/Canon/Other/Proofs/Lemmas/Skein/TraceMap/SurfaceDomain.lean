import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRingDomain
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceAlgebraEquiv

/-!
# The skein algebra at `A = -1` of a surface of finite type is a domain

At `A = -1` the skein algebra of a connected surface of finite type is the character ring of its
fundamental group, a free or orientable surface group.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [ConnectedSpace F]

/-- The skein algebra at `A = -1` over the complex numbers of a connected surface of finite type is
a domain. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra_neg_one (hF : IsFiniteTypeSurface I F)
    (o : ManifoldOrientation I F) : IsDomain (SkeinAlgebra o ℂ (-1)) := by
  have := hF.t2Space
  obtain ⟨x⟩ := ‹ConnectedSpace F›.toNonempty
  obtain ⟨φ, -⟩ := SkeinAlgebra.exists_algEquiv_characterRing hF.1 o x
  have := isDomain_characterRing_of_free_or_orientableWord (hF.isFreeGroup_or_orientableWord o x)
  exact φ.toMulEquiv.isDomain _

end Canon

end
