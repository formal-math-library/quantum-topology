import Canon.Other.Proofs.Lemmas.Skein.Coefficients.SignEquiv
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceDomain

/-!
# The skein algebra at the parameters `1` and `-1`

A sign of framed links in the thickened surface identifies the skein algebra at `1` with that at
`-1`, so at both parameters the skein algebra of a connected surface is the character ring of its
fundamental group, and a domain for a surface of finite type.

## Main results

* `Canon.SkeinAlgebra.nonempty_algEquiv_characterRing_of_eq_one_or_neg_one`
* `Canon.IsFiniteTypeSurface.isDomain_skeinAlgebra_of_eq_one_or_neg_one`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [ConnectedSpace F]

/-- At `1` and `-1` the skein algebra is the character ring. -/
theorem SkeinAlgebra.nonempty_algEquiv_characterRing_of_eq_one_or_neg_one [T2Space F]
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) (x : F) {ε : ℂˣ}
    (hε : ε = 1 ∨ ε = -1) :
    Nonempty (SkeinAlgebra o ℂ ε ≃ₐ[ℂ] characterRing (FundamentalGroup F x)) := by
  obtain ⟨φ, -⟩ := SkeinAlgebra.exists_algEquiv_characterRing hE o x
  rcases hε with rfl | rfl
  · exact ⟨(SkeinAlgebra.nonempty_algEquiv_neg hE o ℂ 1).some.trans φ⟩
  · exact ⟨φ⟩

/-- At `1` and `-1` the skein algebra of a connected surface of finite type is a domain. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra_of_eq_one_or_neg_one
    (hF : IsFiniteTypeSurface I F) (o : ManifoldOrientation I F) {ε : ℂˣ} (hε : ε = 1 ∨ ε = -1) :
    IsDomain (SkeinAlgebra o ℂ ε) := by
  have := hF.t2Space
  obtain ⟨x⟩ := ‹ConnectedSpace F›.toNonempty
  obtain ⟨φ⟩ := SkeinAlgebra.nonempty_algEquiv_characterRing_of_eq_one_or_neg_one hF.1 o x hε
  have := isDomain_characterRing_of_free_or_orientableWord (hF.isFreeGroup_or_orientableWord o x)
  exact φ.toMulEquiv.isDomain _

end Canon

end
