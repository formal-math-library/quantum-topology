import Canon.TensorCat.DualCoend
import Canon.TensorCat.DoubleDualIso

/-!
# The antipode of the coend of `X ⊗ X∨`

Let `C` be a braided monoidal category with duals and `F = ∫^{L ∈ C} L ⊗ L∨` its coend.  The
antipode `γ_F : F ⟶ F` lets the two strands of every component `L ⊗ L∨` cross and turns the
strand `L` round to `L∨∨`, so that the component is read as `L∨ ⊗ L∨∨`.

## Main definitions

* `TensorCat.IsDualCoendAntipode ι F i γ`: the endomorphism `γ` is the antipode of the coend `F`.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D]

/-- The tangle of the antipode on the component of `L`: the braiding `c_{L,L∨}` followed by the
loop `u_{-1}^2 : L ⟶ L∨∨` through the inverse of the same braiding, as a morphism from `L ⊗ L∨`
to `L∨ ⊗ L∨∨`. -/
def dualCoendAntipodeTangle (L : C) : L ⊗ (ᘁL : C) ⟶ (ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C) :=
  (β_ L (ᘁL : C)).hom ≫ (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv

/-- The endomorphism `γ` of `F` is the antipode `γ_F` of the coend `F = ∫^{L ∈ C} L ⊗ L∨`: the
object `F` with the morphisms `i_L` is the coend, and for every object `L` of `C`
`γ ∘ i_L = i_{L∨} ∘ (L∨ ⊗ u_{-1}^2) ∘ c_{L,L∨}`
as morphisms from `L ⊗ L∨` to `F`, where `u_{-1}^2 : L ⟶ L∨∨` is the loop through the inverse
braiding.  These equations determine `γ`.

Convention: `L∨` with `ev : L ⊗ L∨ ⟶ 𝟙` is Mathlib's left dual `ᘁL`; the tangle of the source is written out as a composite, with the crossings for which `γ` satisfies `m ∘ (F ⊗ γ) ∘ Δ = η ∘ ε`; `Ĉ` is any category with a functor `ι` from `C`, in the source a cocompletion of `C`; the twist is not used.

See more: standard textbooks
See more: lyubashenko-invariants-mcg p.6 -/
def IsDualCoendAntipode (ι : C ⥤ D) (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (γ : F ⟶ F) : Prop :=
  IsDualCoend ι F i ∧ ∀ L : C, i L ≫ γ = ι.map (dualCoendAntipodeTangle L) ≫ i (ᘁL : C)

end TensorCat
