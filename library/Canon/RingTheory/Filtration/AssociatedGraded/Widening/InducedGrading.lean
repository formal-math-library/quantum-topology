import Canon.RingTheory.Filtration.AssociatedGraded
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace InducedGradingWidening

/-- The family `ℤ → Submodule ℚ ℚ` all of whose pieces are the whole of `ℚ`: not a grading.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
def constTop : ℤ → Submodule ℚ ℚ := fun _ => ⊤

/-- An instance outside the source's case: the family induced from `constTop` by the zero
morphism `ℤ → ℤ` is the whole of `ℚ` over `0`.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
theorem inducedGrading_constTop_zero :
    GradedAlgebra.inducedGrading (0 : ℤ →+ ℤ) constTop 0 = ⊤ :=
  eq_top_iff.mpr (le_iSup₂_of_le 0 (AddMonoidHom.zero_apply 0) le_rfl)

/-- An instance outside the source's case: the family induced from `constTop` by the zero
morphism `ℤ → ℤ` is `0` over `1`, a degree outside the image of the morphism.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
theorem inducedGrading_constTop_one :
    GradedAlgebra.inducedGrading (0 : ℤ →+ ℤ) constTop 1 = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun l hl => by simp at hl)

/-- The source's standing assumption fails at this instance: `constTop` is not an internal
direct sum decomposition of `ℚ`, since its pieces over `0` and `1` are both `ℚ`.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
theorem not_isInternal_constTop : ¬ DirectSum.IsInternal constTop := fun h => by
  have hd : Disjoint (constTop 0) (constTop 1) :=
    h.submodule_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide)
  exact top_ne_bot (disjoint_self.mp hd)

/-- The source's standing assumption fails at this instance: `constTop` carries no structure of
a graded algebra.
See more: Muller, Skein algebras and cluster algebras of marked surfaces, §7.5, unnumbered (p. 35).
Catalogue: qt-con-grading-induced-by-a-morphism-of-abelian-groups. -/
theorem isEmpty_gradedAlgebra_constTop : IsEmpty (GradedAlgebra constTop) :=
  ⟨fun _ => not_isInternal_constTop (DirectSum.Decomposition.isInternal constTop)⟩

end InducedGradingWidening
