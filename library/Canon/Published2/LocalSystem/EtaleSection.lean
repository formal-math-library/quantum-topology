import Mathlib.Topology.Sheaves.EtaleSpace

/-!
# Sections of the étalé space

The étalé space of a presheaf `F` on a space `X` is Mathlib's `TopCat.Presheaf.EtaleSpace`; its
points are the germs of `F`, and `base` is the projection to `X`.

## Main definitions

* `Published2.LocalSystem.etaleSection`: the section of the étalé space given by a section of `F`.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf

universe u v w

noncomputable section

namespace Published2.LocalSystem

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v} {FC : C → C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits.{v} C]
  [Limits.PreservesFilteredColimits (forget C)]

/-- The continuous map `x ↦ s_x` from the open set `U` to the étalé space of the presheaf `F`,
which sends a point of `U` to the germ there of the section `s` of `F` over `U`. It is a section
of the projection to `X`.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.56.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 7.5.7
See more: standard textbooks -/
def etaleSection {F : X.Presheaf C} {U : Opens X} (s : ToType (F.obj (op U))) :
    C(U, F.EtaleSpace) where
  toFun x := ⟨x, F.germ U x x.2 s⟩
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨V, t, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun x ⟨hxV, hx⟩ => ?_
    obtain ⟨W, hxW, iU, iV, hW⟩ := F.germ_eq x.1 x.2 hxV s t hx
    filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hxW] with y hy
    refine ⟨iV.le hy, ?_⟩
    change F.germ U y.1 y.2 s = F.germ V y.1 _ t
    rw [← F.germ_res_apply iU y.1 hy s, hW, F.germ_res_apply]

end Published2.LocalSystem
