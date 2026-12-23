import Canon.TensorCat.CoendPairing
import Canon.TensorCat.NoetherianRibbon
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# 2-modular categories

Let `C` be a noetherian abelian ribbon category with finite-dimensional spaces of morphisms
and `ι : C ⥤ Ĉ` its cocompletion: `Ĉ` is cocomplete abelian, its tensor product is cocontinuous
and the objects of `C` are finitely presentable there and give every object as a filtered colimit.
In `Ĉ` one has the coend `F = ∫ X ⊗ X∨`, its pairing `ω`, the annihilator `Ann ω` and the quotient
`π : F ⟶ f`.  The twist `ν` of `C` induces an endomorphism `ν ⊗ 1` of `F`.  The category is
2-modular when `f` comes from `C` and `ν ⊗ 1` carries the annihilator into itself.

## Main definitions

* `TensorCat.IsCocompletion ι`: `ι` is the monoidal cocompletion of its source.
* `TensorCat.SatisfiesTwoModularAxioms ι θ F i ω π`: the axioms (M1) and (M2).
* `TensorCat.IsTwoModular k ι θ F i ω π`: the category `C` with the twist `θ` is 2-modular.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The monoidal functor `ι : C ⥤ Ĉ` is the cocompletion of the braided category `C` by filtered
colimits, with the extended tensor product.  For `C` with duals and finite colimits this says, by
`TensorCat.isCocompletion_iff_ind`, that `Ĉ` is the category of ind-objects of `C`, with the tensor
product `colim Xᵢ ⊗ colim Yⱼ = colim (Xᵢ ⊗ Yⱼ)`, to which the braiding of `C` extends.  Every
essentially small abelian `C` with duals has a cocompletion (`TensorCat.exists_isCocompletion`), and
only one up to braided equivalence (`TensorCat.IsCocompletion.exists_braided_equivalence`).

It is stated by properties: `Ĉ` is abelian and has small colimits, `ι` is fully faithful and right
exact, its values are finitely presentable, every object of `Ĉ` is a filtered colimit of them, the
tensor product of `Ĉ` preserves small colimits in each variable, and a braiding of `Ĉ` extends that
of `C`.

Convention: the cocompletion by filtered colimits, given by the properties that characterise ind-objects; the source's abelian `k`-linear hypotheses on `C` are asked in `TensorCat.IsTwoModular`, not here.

See more: lyubashenko-invariants-mcg p.6 -/
structure IsCocompletion [Abelian D] (ι : C ⥤ D) [ι.Monoidal] : Prop where
  /-- `ι` is full. -/
  full : ι.Full
  /-- `ι` is faithful. -/
  faithful : ι.Faithful
  /-- `ι` is right exact. -/
  preservesFiniteColimits : PreservesFiniteColimits ι
  /-- `Ĉ` has small colimits. -/
  hasColimits : HasColimitsOfSize.{v₁, v₁} D
  /-- The objects of `C` are finitely presentable in `Ĉ`. -/
  isFinitelyPresentable : ∀ X : C, IsFinitelyPresentable.{v₁} (ι.obj X)
  /-- Every object of `Ĉ` is a filtered colimit of objects of `C`. -/
  exists_filtered_colimit : ∀ M : D, ∃ (J : Type v₁) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ C) (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c)
  /-- The tensor product preserves small colimits in its second variable. -/
  preservesColimits_tensorLeft : ∀ M : D, PreservesColimitsOfSize.{v₁, v₁} (tensorLeft M)
  /-- The tensor product preserves small colimits in its first variable. -/
  preservesColimits_tensorRight : ∀ M : D, PreservesColimitsOfSize.{v₁, v₁} (tensorRight M)
  /-- The braiding of `C` extends to `Ĉ`. -/
  exists_braiding : ∃ _ : BraidedCategory D, ∀ X Y : C,
    Functor.LaxMonoidal.μ ι X Y ≫ ι.map (β_ X Y).hom =
      (β_ (ι.obj X) (ι.obj Y)).hom ≫ Functor.LaxMonoidal.μ ι Y X

variable [RigidCategory C]

/-- For the coend `F` with its morphisms `i_X`, the pairing `ω` of the coend, and a cokernel
`π : F ⟶ f` of the inclusion `incl` of the annihilator of `ω`, the axioms of 2-modularity:

* (M1) the object `f` is isomorphic to the image of an object of `C`;
* (M2) the endomorphism `N` of `F` with `N ∘ i_X = i_X ∘ (ν_X ⊗ X∨)` carries the annihilator
  into itself: there are `T' : Ann ω ⟶ Ann ω` and `T : f ⟶ f` with `N ∘ incl = incl ∘ T'` and
  `π ∘ N = T ∘ π`, where `ν` is the twist `θ`. -/
def SatisfiesTwoModularAxioms [Preadditive D] (ι : C ⥤ D) [ι.Monoidal] (θ : 𝟭 C ≅ 𝟭 C) (F : D)
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f) : Prop :=
  IsPairingOfCoend ι F i ω ∧ ι.essImage f ∧
    ∃ (K : D) (incl : K ⟶ F), IsPairingAnnihilator ω incl ∧
      (∃ w : incl ≫ π = 0, Nonempty (IsColimit (CokernelCofork.ofπ π w))) ∧
      ∃ N : F ⟶ F, (∀ L : C, i L ≫ N = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) ∧
        (∃ T' : K ⟶ K, incl ≫ N = T' ≫ incl) ∧ ∃ T : f ⟶ f, N ≫ π = π ≫ T

/-- The category `C` with the twist `θ` is 2-modular: it is a `k`-linear noetherian abelian
ribbon category with finite-dimensional spaces of morphisms, for the field `k = End(𝟙)`, in which
every element is to be a square, as the source assumes throughout; `ι : C ⥤ Ĉ` is its cocompletion,
and for the coend `F = ∫^{X ∈ C} X ⊗ X∨` in `Ĉ` with the morphisms `i_X : X ⊗ X∨ ⟶ F`, its pairing
`ω : F ⊗ F ⟶ 𝟙` and the projection `π : F ⟶ f` to the quotient `f = F / Ann ω`,

* the object `f` of `Ĉ` comes from an object of `C`;
* the endomorphism `ν ⊗ 1` of `F` carries `Ann ω` into `Ann ω`, and so descends to `f`.

Convention: the twist `ν` of the source is `θ`, with `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, which is the source's `c² = (ν_X⁻¹ ⊗ ν_Y⁻¹) ∘ ν_{X ⊗ Y}`; the cocompletion `Ĉ` is any category with the properties of `TensorCat.IsCocompletion`, and `F`, `ω`, `π` are given up to isomorphism by their universal properties; `k` has square roots, the standing assumption of p. 6.

See more: standard textbooks
See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.7 -/
def IsTwoModular (k : Type w) [Field k] [Preadditive C] [Linear k C] [Abelian D] (ι : C ⥤ D)
    [ι.Monoidal] (θ : 𝟭 C ≅ 𝟭 C) (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f) : Prop :=
  IsNoetherianAbelianRibbon k θ ∧ IsCocompletion ι ∧
    SatisfiesTwoModularAxioms ι θ F i ω π

end TensorCat
