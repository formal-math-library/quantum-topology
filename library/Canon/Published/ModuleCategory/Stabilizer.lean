/-
The stabilizer of an object of a module category over twisted graded vector spaces.
-/
import Canon.Published.VecG.SingleTensorIso
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Stabilizers in module categories over `Vec_G^ω`

A right module category over the category `Vec_G^ω` of `G`-graded vector spaces, with associator
twisted by a 3-cocycle `ω`, has an action of the group `G` on the isomorphism classes of its
objects: `g` sends the class of `m` to that of `m ⊗ δ_g`. When the module category is semisimple and
indecomposable, the simple objects form one orbit `L \ G`, and the stabilizers of the simple objects
are the conjugates of the subgroup `L`.

## Main definition

* `Published.ModuleCategory.stabilizer`: the stabilizer of an object.
-/

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat TensorCat.VecG

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {M : Type*} [Category* M]
  [MonoidalRightAction (VecG k ω) M]

/-- The *stabilizer* of an object `m` of a right module category over `Vec_G^ω`: the subgroup of the
elements `g` of `G` for which `m ⊗ δ_g` is isomorphic to `m`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.7
See more: egno-tensor-categories p.154
Convention: `Vec_G^ω` acts from the right, as in the first source; it acts from the left in the second one. -/
def stabilizer (m : M) : Subgroup G where
  carrier := {g | Nonempty (m ⊙ᵣ single k ω g ≅ m)}
  one_mem' := ⟨ρᵣ m⟩
  mul_mem' := by
    rintro g h ⟨a⟩ ⟨b⟩
    exact ⟨asIso (m ⊴ᵣ (Published.VecG.singleTensorIso rfl).inv) ≪≫ αᵣ m _ _ ≪≫
      asIso (a.hom ⊵ᵣ single k ω h) ≪≫ b⟩
  inv_mem' := by
    rintro g ⟨a⟩
    exact ⟨asIso (a.inv ⊵ᵣ single k ω g⁻¹) ≪≫ (αᵣ m _ _).symm ≪≫
      asIso (m ⊴ᵣ (Published.VecG.singleTensorIso (mul_inv_cancel g)).hom) ≪≫ ρᵣ m⟩

end Published.ModuleCategory
