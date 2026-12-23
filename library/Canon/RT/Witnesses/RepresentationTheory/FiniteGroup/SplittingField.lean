import Canon.RepresentationTheory.FiniteGroup.SplittingField
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.DualNumber

namespace RT.Witnesses.RepresentationTheory.FiniteGroup.SplittingField

open Module IsLocalRing DualNumber

/-- Over a local ring `R`, the quotient map `R → R/m` onto the residue field is a projective
cover: a proper ideal lies in `m`, so `m` is superfluous. -/
theorem isProjectiveCover_mkQ_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    IsProjectiveCover (maximalIdeal R).mkQ := by
  refine ⟨inferInstance, Submodule.mkQ_surjective _, fun N hN => ?_⟩
  by_contra hNt
  rw [Submodule.ker_mkQ, sup_eq_right.2 (le_maximalIdeal hNt)] at hN
  exact (maximalIdeal.isMaximal R).ne_top hN

/-- The projective cover `𝔽₂[ε] → 𝔽₂[ε]/(ε)` of the trivial module `𝔽₂` over the dual numbers
`𝔽₂[ε] ≅ 𝔽₂[C₂]`: the regular module, indecomposable projective, onto its head. -/
def dualNumberCover :
    ProjectiveCover (ZMod 2)[ε] ((ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) where
  P := (ZMod 2)[ε]
  π := (maximalIdeal (ZMod 2)[ε]).mkQ
  isProjectiveCover := isProjectiveCover_mkQ_maximalIdeal _

/-- The cover `dualNumberCover` is not an isomorphism: `ε ≠ 0` lies in the kernel. -/
theorem dualNumberCover_ker_ne_bot :
    LinearMap.ker (maximalIdeal (ZMod 2)[ε]).mkQ ≠ ⊥ := by
  rw [Submodule.ker_mkQ, maximalIdeal_eq_span_singleton_eps, Ne, Ideal.span_singleton_eq_bot]
  exact fun h => by simpa using congrArg TrivSqZeroExt.snd h

end RT.Witnesses.RepresentationTheory.FiniteGroup.SplittingField
