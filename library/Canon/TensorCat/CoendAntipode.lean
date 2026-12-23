import Canon.TensorCat.CoendPairing

/-!
# The antipode of the coend of `X ⊗ X∨`

The coend `F = ∫ X ⊗ X∨` of a braided category with duals is a Hopf algebra: its comultiplication
is `(i_X ⊗ i_X) ∘ (X ⊗ coev_X ⊗ X∨)` on the component of `X`, its counit is `ev_X` there, its
unit is `i_𝟙` and its multiplication is `TensorCat.IsDualCoendMul`.  The antipode is the
inverse of the identity for the convolution that these define.

## Main definitions

* `TensorCat.coendUnit ι i`: the unit `𝟙 ⟶ F`.
* `TensorCat.IsCoendAntipode ι hm γ`: `γ` is the antipode of the coend.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The unit `η_F = i_𝟙 : 𝟙 ≅ 𝟙 ⊗ 𝟙∨ ⟶ F` of the coend. -/
def coendUnit (ι : C ⥤ D) [ι.Monoidal] {F : D} (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) :
    𝟙_ D ⟶ F :=
  letI : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  Functor.LaxMonoidal.ε ι ≫
    ι.map (η_ (ᘁ(𝟙_ C)) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫ i (𝟙_ C)

/-- The endomorphism `γ` of `F` is the antipode `γ_F` of the coend `F = ∫^{X ∈ C} X ⊗ X∨` with
its multiplication `m`: for every object `X` of `C`,
`m ∘ (γ ⊗ F) ∘ Δ_F ∘ i_X = η_F ∘ ε_F ∘ i_X = m ∘ (F ⊗ γ) ∘ Δ_F ∘ i_X`, where
`Δ_F ∘ i_X = (i_X ⊗ i_X) ∘ (X ⊗ coev_X ⊗ X∨)`, `ε_F ∘ i_X = ev_X` and `η_F = i_𝟙`.

Convention: the antipode is given by the Hopf algebra axiom for the structure of the coend, which determines it, and not by the tangle of the source; `X∨` is Mathlib's left dual `ᘁX`; the existence of `γ` is not asserted.

See more: lyubashenko-invariants-mcg p.6 -/
def IsCoendAntipode (ι : C ⥤ D) [ι.Monoidal] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {hF : IsDualCoend ι F i} {m : F ⊗ F ⟶ F}
    (_hm : IsDualCoendMul ι hF m) (γ : F ⟶ F) : Prop :=
  ∀ X : C,
    ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫
        ((i X ≫ γ) ⊗ₘ i X) ≫ m =
      ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι ≫ coendUnit ι i ∧
    ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫
        (i X ⊗ₘ (i X ≫ γ)) ≫ m =
      ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι ≫ coendUnit ι i

end TensorCat
