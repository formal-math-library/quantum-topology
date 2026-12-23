import Canon.Topology.Sheaves.Characteristic
import Mathlib.Topology.UnitInterval

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Sheaf

section General

variable {X : TopCat.{u}}

/-- `χ_W` has a section over `V` exactly when `V ⊆ W`. -/
theorem characteristic_nonempty_iff (W V : Opens X) :
    Nonempty ((characteristic W).presheaf.obj (op V)) ↔ V ≤ W :=
  ⟨fun ⟨f⟩ ↦ leOfHom (show V ⟶ W from f), fun h ↦ ⟨show V ⟶ W from homOfLE h⟩⟩

/-- `χ_W` has at most one section over every open `V`: its values are a point or empty. -/
theorem characteristic_subsingleton (W V : Opens X) :
    Subsingleton ((characteristic W).presheaf.obj (op V)) :=
  inferInstanceAs (Subsingleton (V ⟶ W))

/-- The characteristic sheaf of the whole space, `χ_X`, is the terminal sheaf of sets on `X`. -/
theorem characteristic_top_isTerminal : Nonempty (IsTerminal (characteristic (⊤ : Opens X))) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦ homOfLE le_top
        naturality := fun _ V _ ↦ ConcreteCategory.ext_apply fun _ ↦
          Subsingleton.elim (α := V.unop ⟶ (⊤ : Opens X)) _ _ })
    (fun _ _ ↦ CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun (V : (Opens X)ᵒᵖ) ↦
      ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim (α := V.unop ⟶ (⊤ : Opens X)) _ _)))⟩

end General

section UnitInterval

/-- The open subset `[0, 1)` of the unit interval `[0, 1]`. -/
def unitIntervalBelowOne : Opens (TopCat.of unitInterval) :=
  ⟨{x | (x : ℝ) < 1}, isOpen_lt continuous_subtype_val continuous_const⟩

/-- On `X = [0, 1]` with `W = [0, 1)`: `χ_W` has a section over `W` but no global section, since
`[0, 1] ⊄ [0, 1)`. -/
theorem characteristic_unitIntervalBelowOne :
    IsEmpty ((characteristic unitIntervalBelowOne).presheaf.obj (op ⊤)) ∧
      Nonempty ((characteristic unitIntervalBelowOne).presheaf.obj (op unitIntervalBelowOne)) := by
  refine ⟨⟨fun f ↦ ?_⟩,
    ⟨show unitIntervalBelowOne ⟶ unitIntervalBelowOne from 𝟙 _⟩⟩
  have h : (⟨1, unitInterval.one_mem⟩ : unitInterval) ∈ unitIntervalBelowOne :=
    leOfHom (show (⊤ : Opens (TopCat.of unitInterval)) ⟶ unitIntervalBelowOne from f)
      (Opens.mem_top _)
  exact lt_irrefl (1 : ℝ) h

end UnitInterval

end TopCat.Sheaf
