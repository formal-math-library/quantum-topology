/-
Tests of the monoidal category of modules over a commutative algebra of the Drinfeld centre.
-/
import Canon.Lemmas.Published5.BraidedCentre
import Canon.Lemmas.Published5.CentralFree
import Canon.Lemmas.Published5.FluxBimodule

/-!
# Modules over a commutative algebra of the Drinfeld centre: tests

The category is that of right modules over the underlying algebra (`isEquivalence_forgetLeft`).  The
tensor product is the quotient of the one of `D` in which the algebra may be moved from one factor
to the other (`existsUnique_tensorπ_comp`), and its unit object is the algebra.  The tensor product
with a free module on `X` is the tensor product with `X` (`nonempty_free_tensor_iso`,
`nonempty_tensor_free_iso`).

For an algebra of a braided category, the tensor product is `TensorCat.RightMod.monoidal`.  The
example is the algebra `𝟙 ⊕ e` of the toric code.
-/

namespace Published5.CentralMod

universe v u

open CategoryTheory MonoidalCategory MonObj Limits TensorCat DrinfeldCenter
open scoped CategoryTheory.Obj

section General

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Every map of right modules is a morphism: it commutes with the left actions. -/
theorem exists_val_eq {A : DrinfeldCenter D} [MonObj A] (M N : CentralMod A) (f : M.X ⟶ N.X)
    (h : M.act ≫ f = f ▷ (forget D).obj A ≫ N.act) : ∃ g : M ⟶ N, val g = f :=
  ⟨homMk f h, rfl⟩

/-- The functor to the right modules over the underlying algebra that forgets the left action. -/
noncomputable def forgetLeft (A : DrinfeldCenter D) [MonObj A] :
    CentralMod A ⥤ RightMod ((forget D).obj A) where
  obj M := ⟨M.X, M.act, M.toBimod.actRight_one, M.toBimod.right_assoc⟩
  map f := ⟨val f, act_val f⟩

/-- The category is equivalent to the category of right modules over the underlying algebra. -/
theorem isEquivalence_forgetLeft (A : DrinfeldCenter D) [MonObj A] [IsCommMonObj A] :
    (forgetLeft A).IsEquivalence where
  faithful := ⟨fun h => hom_ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨homMk f.1 f.2, rfl⟩⟩
  essSurj := ⟨fun V => ⟨ofRightMod V, ⟨Iso.refl V⟩⟩⟩

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Over the unit object the tensor product is that of `D`, in the same order. -/
theorem nonempty_tensor_iso (M N : CentralMod (𝟙_ (DrinfeldCenter D))) :
    Nonempty ((M ⊗ N).X ≅ M.X ⊗ N.X) := by
  have hη : η[(forget D).obj (𝟙_ (DrinfeldCenter D))] = 𝟙 (𝟙_ D) := Category.id_comp _
  have hM : M.act = (ρ_ M.X).hom := by
    refine Eq.trans ?_ M.toBimod.actRight_one
    exact (Category.id_comp M.act).symm.trans (congrArg (· ≫ M.act)
      ((congrArg (M.X ◁ ·) hη).trans (MonoidalCategory.whiskerLeft_id M.X _)).symm)
  have hN : (halfBraiding (𝟙_ (DrinfeldCenter D)) N.X).hom ≫ N.act = (λ_ N.X).hom := by
    refine Eq.trans ?_ (lact_one N)
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _)
      ((congrArg (· ▷ N.X) hη).trans (id_whiskerRight _ N.X)).symm)
  have h : M.act ▷ N.X ≫ 𝟙 (M.X ⊗ N.X) = (α_ M.X _ N.X).hom ≫
      M.X ◁ ((halfBraiding (𝟙_ (DrinfeldCenter D)) N.X).hom ≫ N.act) ≫ 𝟙 (M.X ⊗ N.X) := by
    rw [hM, hN, Category.comp_id, Category.comp_id]
    exact (triangle M.X N.X).symm
  refine ⟨⟨tensorDesc (𝟙 _) h, tensorπ M N, ?_, tensorπ_desc _ h⟩⟩
  rw [← cancel_epi (tensorπ M N), tensorπ_desc_assoc, Category.id_comp, Category.comp_id]

variable {A : DrinfeldCenter D} [MonObj A] [IsCommMonObj A]

/-- The tensor product over `F(A)` is the universal quotient of the tensor product of `D` on which
it does not matter whether the algebra acts on the first factor from the right or, through the
half-braiding, on the second factor from the left. -/
theorem existsUnique_tensorπ_comp (M N : CentralMod A) {Z : D} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f =
      (α_ M.X _ N.X).hom ≫ M.X ◁ ((halfBraiding A N.X).hom ≫ N.act) ≫ f) :
    ∃! g : (M ⊗ N).X ⟶ Z, tensorπ M N ≫ g = f :=
  ⟨tensorDesc f h, tensorπ_desc f h, fun _ hg =>
    (cancel_epi (tensorπ M N)).1 (hg.trans (tensorπ_desc f h).symm)⟩

/-- The unit object is the underlying algebra, with its multiplication. -/
theorem tensorUnit_eq :
    (𝟙_ (CentralMod A)).X = (forget D).obj A ∧ (𝟙_ (CentralMod A)).act = μ[(forget D).obj A] :=
  ⟨rfl, rfl⟩

/-- The tensor product of the free module on `X` and `M` has the underlying object `X ⊗ M`. -/
theorem nonempty_free_tensor_iso (X : D) (M : CentralMod A) :
    Nonempty ((free A X ⊗ M).X ≅ X ⊗ M.X) :=
  ⟨(asIso (leftGen X M)).symm⟩

/-- The tensor product of `M` and the free module on `X` has the underlying object `M ⊗ X`. -/
theorem nonempty_tensor_free_iso (M : CentralMod A) (X : D) :
    Nonempty ((M ⊗ free A X).X ≅ M.X ⊗ X) :=
  ⟨(asIso (rightGen M X)).symm⟩

end General

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- For a commutative algebra of a braided category, taken in the centre by its braiding, the tensor
product is the one for which the algebra acts from the left through the braiding. -/
theorem nonempty_ofRight_tensor_iso {A : C} [MonObj A] [IsCommMonObj A] (V W : RightMod A) :
    Nonempty (ofRight (V ⊗ W) ≅ ofRight V ⊗ ofRight W) :=
  ⟨isoMk (Iso.refl (V ⊗ W).X) ((Category.comp_id _).trans
    ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)⟩

end Braided

/-! ### The toric code -/

section Toric

open ToricRep

/-- For the algebra `𝟙 ⊕ e` of the toric code, the module `fluxMod` with the left action through the
braiding is an object of the category. -/
theorem toric_leftThroughRight : leftThroughRight (toCentre chargeAlg) fluxBimod :=
  rfl

/-- With the left action through the inverse braiding the same right module is a bimodule as well,
and not an object of the category. -/
theorem toric_not_leftThroughRight : ¬ leftThroughRight (toCentre chargeAlg) fluxBimodInv :=
  fun h => braiding_act_ne_inv h.symm

end Toric

end Published5.CentralMod
