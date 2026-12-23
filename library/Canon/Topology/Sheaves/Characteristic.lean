import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u

open CategoryTheory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- The characteristic sheaf `χ_W` of an open subset `W` of a topological space `X`: the sheaf of
sets on `X` with `χ_W(W')` a single point if `W' ⊆ W` and empty otherwise, with the unique
restriction maps. It is the presheaf `W' ↦ (W' ⟶ W)` represented by `W` in the poset `Opens X`,
which is a sheaf: compatible inclusions `U i ≤ W` glue to `⨆ i, U i ≤ W`, uniquely.
See more: Lurie, Higher Algebra, Appendix A.2, proof of Proposition A.2.1 (unnumbered), p. 1408.
Catalogue: qt-con-characteristic-sheaf-of-an-open-subset. -/
def characteristic (W : Opens X) : TopCat.Sheaf (Type u) X :=
  ⟨yoneda.obj W, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types (X := X)
    (yoneda.obj W)).2 fun _ U sf _ ↦ ⟨homOfLE (iSup_le fun i ↦ leOfHom (sf i)),
      fun i ↦ Subsingleton.elim (α := U i ⟶ W) _ _,
      fun _ _ ↦ Subsingleton.elim (α := iSup U ⟶ W) _ _⟩⟩

end TopCat.Sheaf
