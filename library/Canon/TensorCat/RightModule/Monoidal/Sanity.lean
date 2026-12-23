import Canon.TensorCat.RightModule.Monoidal
import Canon.TensorCat.RightModule.Sanity
import Canon.Lemmas.TensorCat.RightModule.Central
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.TensorCat.LagrangianAlgebra.Sanity

/-!
# Tests for the tensor product of right modules over a commutative algebra

For a commutative algebra `A` in a braided monoidal category with coequalizers preserved by the
tensor product:

* the unit object is `A` with its multiplication; `M ⊗ N ⟶ M ⊗_A N` is universal among the
  morphisms that do not distinguish the action on `M` from the left action `c_{A,N}` on `N`;
  `A` acts through `N`; the unitors and the associator are induced by the actions and by the
  associator of the ambient category, `M ⊗_A f` and `g ⊗_A N` by `M ⊗ f` and `g ⊗ N`;
* `(X ⊗ A) ⊗_A N ≅ X ⊗ N`, so `(X ⊗ A) ⊗_A (Y ⊗ A) ≅ (X ⊗ Y) ⊗ A` as modules, and over the unit object the projection is an isomorphism;
* `X ↦ X ⊗ A` is a monoidal functor to the right modules, left adjoint to the forgetful functor,
  which takes the unit object to `A`; for a separable `A` it is a central one:
  it lifts to a braided functor to the Drinfeld centre, so free modules commute with all modules;
* over a condensable algebra of a braided fusion category the right modules form a fusion
  category, of dimension `FPdim C / FPdim A` over an algebraically closed field, with the algebra as simple unit; there is such an algebra of dimension `2` in the
  toric code.

In the toric code with `A = 𝟙 ⊕ e` the left unitor of the module `m ⊗ A` is not induced by the
inverse braiding followed by the action, so the two conventions for the left action differ, and
`A ⊗ A ⟶ A ⊗_A A` is not a monomorphism.
-/

namespace TensorCat

namespace RightMod

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits

universe v u

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The unit object is the algebra, acting on itself by multiplication. -/
theorem tensorUnit_eq : (𝟙_ (RightMod A)).X = A ∧ (𝟙_ (RightMod A)).act = μ[A] :=
  ⟨rfl, rfl⟩

/-- In `monoidal A` the tensor product of `M` and `N` is the coequalizer of the action on `M`
and the left action `c_{A,N}` followed by the action on `N`. -/
theorem monoidal_tensorObj_eq (M N : RightMod A) :
    ((monoidal A).tensorObj M N).X = coequalizer (M.act ▷ N.X)
      ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ∧
    (monoidal A).tensorUnit.X = A :=
  ⟨rfl, rfl⟩

/-- The projection identifies the action on `M` with the action on `N` after the braiding
`A ⊗ N ⟶ N ⊗ A`. -/
theorem tensorπ_coequalizes (M N : RightMod A) :
    (M.act ▷ N.X ≫ tensorπ M N : (M.X ⊗ A) ⊗ N.X ⟶ (M ⊗ N).X) =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ tensorπ M N :=
  tensorπ_condition M N

/-- The universal property of `M ⊗_A N`. -/
theorem existsUnique_tensorπ_comp {M N : RightMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    ∃! g : (M ⊗ N).X ⟶ Z, tensorπ M N ≫ g = f :=
  ⟨tensorDesc f h, tensorπ_desc f h, fun g hg => by
    rw [← cancel_epi (tensorπ M N), hg, tensorπ_desc]⟩

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
theorem tensorπ_comp_act (M N : RightMod A) :
    tensorπ M N ▷ A ≫ (M ⊗ N).act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ tensorπ M N :=
  tensorπ_act M N

/-- The right unitor is induced by the action, the left unitor by the braiding
`A ⊗ M ⟶ M ⊗ A` followed by the action. -/
theorem tensorπ_comp_unitors (M : RightMod A) :
    tensorπ M (𝟙_ (RightMod A)) ≫ (ρ_ M).hom.1 = M.act ∧
      tensorπ (𝟙_ (RightMod A)) M ≫ (λ_ M).hom.1 = (β_ A M.X).hom ≫ M.act :=
  ⟨tensorπ_rightUnitor M, tensorπ_leftUnitor M⟩

/-- The associator is induced by the associator of the ambient category. -/
theorem tensorπ_comp_associator (M N K : RightMod A) :
    tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) :=
  tensorπ_associator M N K

/-- `M ⊗_A f` and `g ⊗_A N` are induced by `M ⊗ f` and `g ⊗ N`. -/
theorem tensorπ_comp_whisker {M M' N N' : RightMod A} (f : N ⟶ N') (g : M ⟶ M') :
    tensorπ M N ≫ (M ◁ f).1 = M.X ◁ f.1 ≫ tensorπ M N' ∧
      tensorπ M N ≫ (g ▷ N).1 = g.1 ▷ N.X ≫ tensorπ M' N :=
  ⟨tensorπ_whiskerLeft M f, tensorπ_whiskerRight g N⟩

/-- An object as a right module over the unit object. -/
def unitMod (X : C) : RightMod (𝟙_ C) where
  X := X
  act := (ρ_ X).hom
  act_one := by simp
  act_mul := by
    simp
    monoidal

/-- Over the unit object the projection `X ⊗ Y ⟶ X ⊗_𝟙 Y` is an isomorphism. -/
theorem isIso_tensorπ_unitMod (X Y : C) : IsIso (tensorπ (unitMod X) (unitMod Y)) := by
  have h : (unitMod X).act ▷ (unitMod Y).X ≫ 𝟙 ((unitMod X).X ⊗ (unitMod Y).X) =
      (α_ (unitMod X).X (𝟙_ C) (unitMod Y).X).hom ≫
        (unitMod X).X ◁ ((β_ (𝟙_ C) (unitMod Y).X).hom ≫ (unitMod Y).act) ≫
          𝟙 ((unitMod X).X ⊗ (unitMod Y).X) := by
    simp [unitMod]
  refine ⟨tensorDesc (𝟙 ((unitMod X).X ⊗ (unitMod Y).X)) h, tensorπ_desc _ h, ?_⟩
  rw [← cancel_epi (tensorπ (unitMod X) (unitMod Y)), tensorπ_desc_assoc, Category.id_comp,
    Category.comp_id]

/-- The tensor product over `A` of the free module on an object `X` with a right module `N` is
`X ⊗ N`: the morphism `(X ⊗ A) ⊗ N ⟶ X ⊗ N` that lets `A` act on `N` from the left, through
the braiding `A ⊗ N ⟶ N ⊗ A`, induces an isomorphism `(X ⊗ A) ⊗_A N ≅ X ⊗ N`. -/
theorem exists_tensorObj_free_iso (X : C) (N : RightMod A) :
    ∃ i : (free A X ⊗ N).X ≅ X ⊗ N.X,
      tensorπ (free A X) N ≫ i.hom = (α_ X A N.X).hom ≫ X ◁ ((β_ A N.X).hom ≫ N.act) := by
  obtain ⟨l, hl⟩ : ∃ l : A ⊗ N.X ⟶ N.X, l = (β_ A N.X).hom ≫ N.act := ⟨_, rfl⟩
  have hl1 : η[A] ▷ N.X ≫ l = (λ_ N.X).hom := by
    rw [hl]
    exact lact_one N
  have hl2 : μ[A] ▷ N.X ≫ l = (α_ A A N.X).hom ≫ A ◁ l ≫ l := by
    rw [hl]
    exact lact_mul N
  have hcond : (free A X).act ▷ N.X ≫ tensorπ (free A X) N =
      (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ l ≫ tensorπ (free A X) N := by
    rw [hl]
    exact tensorπ_condition (free A X) N
  have nat : ∀ {Y : C} (u : X ⟶ Y), (u ▷ A) ▷ N.X ≫ (α_ Y A N.X).hom ≫ Y ◁ l =
      ((α_ X A N.X).hom ≫ X ◁ l) ≫ u ▷ N.X := by
    intro Y u
    rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]
  have hcoeq : ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l) =
      (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ ((α_ X A N.X).hom ≫ X ◁ l) := by
    calc ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l)
        = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫ X ◁ (μ[A] ▷ N.X ≫ l) := by monoidal
      _ = (α_ X A A).hom ▷ N.X ≫ (α_ X (A ⊗ A) N.X).hom ≫
            X ◁ ((α_ A A N.X).hom ≫ A ◁ l ≫ l) := by rw [hl2]
      _ = (α_ (X ⊗ A) A N.X).hom ≫ (X ⊗ A) ◁ l ≫ ((α_ X A N.X).hom ≫ X ◁ l) := by monoidal
  have hunit : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, MonObj.one_mul]
    monoidal
  have hsec : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l) = 𝟙 (X ⊗ N.X) := by
    calc ((ρ_ X).inv ≫ X ◁ η[A]) ▷ N.X ≫ ((α_ X A N.X).hom ≫ X ◁ l)
        = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫ X ◁ (η[A] ▷ N.X ≫ l) := by monoidal
      _ = (ρ_ X).inv ▷ N.X ≫ (α_ X (𝟙_ C) N.X).hom ≫ X ◁ (λ_ N.X).hom := by rw [hl1]
      _ = 𝟙 (X ⊗ N.X) := by monoidal
  obtain ⟨f, hf⟩ : ∃ f : (free A X).X ⊗ N.X ⟶ X ⊗ N.X, f = (α_ X A N.X).hom ≫ X ◁ l :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : X ⟶ (free A X).X, u = (ρ_ X).inv ≫ X ◁ η[A] := ⟨_, rfl⟩
  have hcoeq' : (free A X).act ▷ N.X ≫ f =
      (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f := by
    rw [hf, ← hl]
    exact hcoeq
  obtain ⟨j, hj⟩ : ∃ j : (free A X).X ⟶ (free A X).X ⊗ A, j = u ▷ A := ⟨_, rfl⟩
  have hja : j ≫ (free A X).act = 𝟙 (free A X).X := by
    rw [hj, hu]
    exact hunit
  have huf : u ▷ N.X ≫ f = 𝟙 (X ⊗ N.X) := by
    rw [hu, hf]
    exact hsec
  have hnat : j ▷ N.X ≫ (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ l =
      f ≫ u ▷ N.X := by
    rw [hj, hf]
    exact nat u
  refine ⟨⟨tensorDesc f hcoeq', u ▷ N.X ≫ tensorπ (free A X) N, ?_, ?_⟩,
    (tensorπ_desc f hcoeq').trans (by rw [hf, hl])⟩
  · rw [← cancel_epi (tensorπ (free A X) N), tensorπ_desc_assoc]
    refine Eq.trans ?_ (Category.comp_id _).symm
    calc f ≫ u ▷ N.X ≫ tensorπ (free A X) N
        = j ▷ N.X ≫ (α_ (free A X).X A N.X).hom ≫ (free A X).X ◁ l ≫
            tensorπ (free A X) N := by
          rw [← Category.assoc, ← hnat, Category.assoc, Category.assoc]
      _ = (j ≫ (free A X).act) ▷ N.X ≫ tensorπ (free A X) N := by
          rw [← hcond, comp_whiskerRight, Category.assoc]
      _ = tensorπ (free A X) N := by
          rw [hja, id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, tensorπ_desc, huf]

/-- The tensor product over `A` of two free modules is free on the tensor product: the functor
`X ↦ X ⊗ A` carries `⊗` to `⊗_A`. -/
theorem nonempty_free_tensor_iso (X Y : C) :
    Nonempty (free A X ⊗ free A Y ≅ free A (X ⊗ Y)) := by
  obtain ⟨i, hi⟩ := exists_tensorObj_free_iso X (free A Y)
  refine ⟨isoMk (i ≪≫ (α_ X Y A).symm : (free A X ⊗ free A Y).X ≅ (free A (X ⊗ Y)).X) ?_⟩
  have hact : ∀ (f : (free A X ⊗ free A Y).X ⟶ X ⊗ (free A Y).X),
      tensorπ (free A X) (free A Y) ≫ f =
        (α_ X A (free A Y).X).hom ≫ X ◁ ((β_ A (free A Y).X).hom ≫ (free A Y).act) →
      (free A X ⊗ free A Y).act ≫ f =
        f ▷ A ≫ (α_ X (free A Y).X A).hom ≫ X ◁ (free A Y).act := by
    intro f hf
    have : Epi (tensorπ (free A X) (free A Y) ▷ A) :=
      inferInstanceAs (Epi ((tensorRight A).map (tensorπ (free A X) (free A Y))))
    rw [← cancel_epi (tensorπ (free A X) (free A Y) ▷ A), ← Category.assoc, tensorπ_act,
      Category.assoc, Category.assoc, hf, ← comp_whiskerRight_assoc, hf]
    have key : ∀ {N : C} (act : N ⊗ A ⟶ N) (l : A ⊗ N ⟶ N),
        l ▷ A ≫ act = (α_ A N A).hom ≫ A ◁ act ≫ l →
        (α_ (X ⊗ A) N A).hom ≫ (X ⊗ A) ◁ act ≫ (α_ X A N).hom ≫ X ◁ l =
          ((α_ X A N).hom ≫ X ◁ l) ▷ A ≫ (α_ X N A).hom ≫ X ◁ act := by
      intro N act l hl
      calc (α_ (X ⊗ A) N A).hom ≫ (X ⊗ A) ◁ act ≫ (α_ X A N).hom ≫ X ◁ l
          = (α_ X A N).hom ▷ A ≫ (α_ X (A ⊗ N) A).hom ≫
              X ◁ ((α_ A N A).hom ≫ A ◁ act ≫ l) := by monoidal
        _ = (α_ X A N).hom ▷ A ≫ (α_ X (A ⊗ N) A).hom ≫ X ◁ (l ▷ A ≫ act) := by rw [← hl]
        _ = ((α_ X A N).hom ≫ X ◁ l) ▷ A ≫ (α_ X N A).hom ≫ X ◁ act := by monoidal
    exact key _ _ (lact_act (free A Y))
  have key : ∀ {Z : C} (a : Z ⊗ A ⟶ Z) (j : Z ≅ X ⊗ Y ⊗ A),
      a ≫ j.hom = j.hom ▷ A ≫ (α_ X (Y ⊗ A) A).hom ≫ X ◁ ((α_ Y A A).hom ≫ Y ◁ μ[A]) →
      a ≫ (j ≪≫ (α_ X Y A).symm).hom = (j ≪≫ (α_ X Y A).symm).hom ▷ A ≫
        (α_ (X ⊗ Y) A A).hom ≫ (X ⊗ Y) ◁ μ[A] := by
    intro Z a j hj
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hj, comp_whiskerRight, Category.assoc,
      Category.assoc, Category.assoc]
    congr 1
    monoidal
  exact key _ i (hact i.hom hi)

/-- The structure through `c_{A,M}` is the opposite of the one through `c_{M,A}⁻¹` (EGNO Exercise
8.8.4; Davydov, Müger, Nikshych and Ostrik write `⊗_+` and `⊗_-`): after `c_{N,M}⁻¹` the
projection to `N ⊗_A M` is the universal morphism out of `M ⊗ N` that does not distinguish the
action on `M` from the action `c_{N,A}⁻¹` on `N`, and it carries the action through `N` to that of
`N ⊗_A M`. -/
theorem tensorπ_opposite (M N : RightMod A) :
    (M.act ▷ N.X ≫ (β_ N.X M.X).inv ≫ tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ (β_ N.X M.X).inv ≫ tensorπ N M) ∧
    ((β_ N.X M.X).inv ▷ A ≫ tensorπ N M ▷ A ≫ (N ⊗ M).act =
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ (β_ N.X M.X).inv ≫ tensorπ N M) ∧
    ∀ {Z : C} (g : M.X ⊗ N.X ⟶ Z),
      M.act ▷ N.X ≫ g = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ g →
        ∃! h : (N ⊗ M).X ⟶ Z, (β_ N.X M.X).inv ≫ tensorπ N M ≫ h = g := by
  refine ⟨?_, ?_, fun {Z} g hg => ?_⟩
  · have h1 : M.act ▷ N.X ≫ (β_ N.X M.X).inv = (β_ N.X (M.X ⊗ A)).inv ≫ N.X ◁ M.act :=
      braiding_inv_naturality_left _ _
    have h2 : M.X ◁ N.act ≫ (β_ N.X M.X).inv = (β_ (N.X ⊗ A) M.X).inv ≫ N.act ▷ M.X :=
      braiding_inv_naturality_right _ _
    rw [reassoc_of% h1, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h2,
      tensorπ_condition, braiding_tensor_right_inv, braiding_tensor_left_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_inv_hom_assoc]
  · have h2 : M.X ◁ N.act ≫ (β_ N.X M.X).inv = (β_ (N.X ⊗ A) M.X).inv ≫ N.act ▷ M.X :=
      braiding_inv_naturality_right _ _
    rw [tensorπ_act, reassoc_of% h2, tensorπ_condition, braiding_tensor_left_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  · have h : N.act ▷ M.X ≫ (β_ N.X M.X).hom ≫ g =
        (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫ (β_ N.X M.X).hom ≫ g := by
      have h3 : M.X ◁ N.act ≫ g = M.X ◁ (β_ N.X A).hom ≫ (α_ M.X A N.X).inv ≫
          M.act ▷ N.X ≫ g := by
        rw [hg, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Iso.hom_inv_id_assoc]
      rw [braiding_naturality_left_assoc, h3, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        braiding_naturality_right_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
      simp only [Category.assoc]
    refine ⟨tensorDesc ((β_ N.X M.X).hom ≫ g) h, ?_, fun k hk => ?_⟩
    · show (β_ N.X M.X).inv ≫ tensorπ N M ≫ tensorDesc _ h = g
      rw [tensorπ_desc, Iso.inv_hom_id_assoc]
    · rw [← cancel_epi (tensorπ N M), tensorπ_desc, ← hk, Iso.hom_inv_id_assoc]

end Tensor

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable (A : C) [MonObj A] [IsCommMonObj A]

/-- The free module functor is a monoidal functor for `monoidal A`. -/
theorem free_functor_monoidal :
    ∃ (F : C ⥤ RightMod A) (_ : F.Monoidal) (i : ∀ X : C, F.obj X ≅ free A X),
      ∀ {X Y : C} (f : X ⟶ Y), (i X).inv.1 ≫ (F.map f).1 ≫ (i Y).hom.1 = f ▷ A :=
  exists_free_monoidal A

/-- The monoidal free module functor is left adjoint to the forgetful functor, whose value at
the unit object is `A`: the algebra is recovered from the functor as `I(𝟙)` for the right
adjoint `I` (EGNO Proposition 8.8.8). -/
theorem free_functor_adjunction :
    ∃ (F : C ⥤ RightMod A) (_ : F.Monoidal) (_ : F ⊣ forget A),
      (∀ X : C, Nonempty (F.obj X ≅ free A X)) ∧ (forget A).obj (𝟙_ (RightMod A)) = A := by
  obtain ⟨F, hF, i, hi⟩ := free_functor_monoidal A
  let η₀ : ∀ X : C, X ⟶ (forget A).obj (free A X) := fun X => (ρ_ X).inv ≫ X ◁ η[A]
  let u : ∀ X : C, X ⟶ (forget A).obj (F.obj X) := fun X => η₀ X ≫ (forget A).map (i X).inv
  have hu : ∀ (X : C) (M : RightMod A) (g : X ⟶ (forget A).obj M),
      ∃! f : F.obj X ⟶ M, u X ≫ (forget A).map f = g := fun X M g => by
    obtain ⟨f, hf, huniq⟩ := free_hom_unique X M g
    have e : ∀ f₀ : free A X ⟶ M,
        η₀ X ≫ (forget A).map f₀ = (ρ_ X).inv ≫ X ◁ η[A] ≫ f₀.1 :=
      fun f₀ => Category.assoc _ _ _
    refine ⟨(i X).hom ≫ f, ?_, fun f' hf' => ?_⟩
    · show (η₀ X ≫ _) ≫ _ = g
      rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, e]
      exact hf
    · rw [← huniq ((i X).inv ≫ f'), Iso.hom_inv_id_assoc]
      refine (e _).symm.trans ?_
      rw [Functor.map_comp, ← Category.assoc]
      exact hf'
  have hnat : ∀ {X Y : C} (g : X ⟶ Y),
      u X ≫ (forget A).map (F.map g) = g ≫ u Y := fun {X Y} g => by
    have h : η₀ X ≫ (forget A).map ((i X).inv ≫ F.map g ≫ (i Y).hom) = g ≫ η₀ Y := by
      refine (congrArg (η₀ X ≫ ·) (hi g)).trans ?_
      simp only [η₀]
      change ((ρ_ X).inv ≫ X ◁ η[A]) ≫ g ▷ A = g ≫ (ρ_ Y).inv ≫ Y ◁ η[A]
      rw [Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc]
    show (η₀ X ≫ _) ≫ _ = g ≫ η₀ Y ≫ _
    rw [← Category.assoc g, ← h, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    simp
  have adj : F ⊣ forget A := Adjunction.mkOfHomEquiv
    { homEquiv := fun X M => Equiv.ofBijective (fun f => u X ≫ (forget A).map f)
        ((Function.bijective_iff_existsUnique _).2 (hu X M))
      homEquiv_naturality_left_symm := fun {X' X M} f g => by
        apply (Equiv.ofBijective _ ((Function.bijective_iff_existsUnique _).2 (hu X' M))).injective
        rw [Equiv.apply_symm_apply]
        show f ≫ g = u X' ≫ (forget A).map (F.map f ≫ _)
        rw [Functor.map_comp, reassoc_of% (hnat f)]
        exact congrArg (f ≫ ·) (Equiv.apply_symm_apply
          (Equiv.ofBijective _ ((Function.bijective_iff_existsUnique _).2 (hu X M))) g).symm
      homEquiv_naturality_right := fun {X M M'} f g => by
        show u X ≫ (forget A).map (f ≫ g) = (u X ≫ (forget A).map f) ≫ (forget A).map g
        simp }
  exact ⟨F, hF, adj, fun X => ⟨i X⟩, rfl⟩

variable [IsIdempotentComplete C]

/-- The free module functor is central: it lifts to a braided functor to the Drinfeld centre of
the monoidal category of right modules, from `C` with the reverse braiding. -/
theorem free_functor_central (hA : IsSeparableAlgebra A) :
    ∃ (F : RevBraided C ⥤ Center (RightMod A)) (_ : F.Braided),
      ∀ X : C, Nonempty ((F.obj X).1 ≅ free A X) :=
  exists_free_central A hA

/-- A free module commutes with every module under `⊗_A`. -/
theorem nonempty_free_tensor_comm (hA : IsSeparableAlgebra A) (X : C) (N : RightMod A) :
    Nonempty (free A X ⊗ N ≅ N ⊗ free A X) := by
  obtain ⟨F, _, hF⟩ := exists_free_central A hA
  obtain ⟨i⟩ := hF X
  exact ⟨whiskerRightIso i.symm N ≪≫ (F.obj X).2.β N ≪≫ whiskerLeftIso N i⟩

end Central

section Fusion

universe w

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- Over a condensable algebra of a braided fusion category the right modules with `⊗_A` form a
fusion category: rigid and semisimple, with simple unit object. -/
theorem monoidal_isFusion [IsFusion k C] (hA : IsCondensable k A) :
    IsFusion k (RightMod A) ∧ Simple (𝟙_ (RightMod A)) := by
  have := isFiniteAbelian_and_isSemisimple k hA
  obtain ⟨_, _⟩ := this
  exact ⟨isFusion_of_isCondensable k A hA, simple_regular hA.2.2⟩

/-- Over an algebraically closed field the dimension of the category of right modules over a
condensable algebra is that of the category divided by that of the algebra (DMNO Lemma 3.11). -/
theorem FPdimCat_mul_FPdim [IsAlgClosed k] [IsFusion k C] [IsFusion k (RightMod A)]
    (hA : IsCondensable k A) :
    FPdimCat k (RightMod A) * FPdim A = FPdimCat k C := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have : IsFusion k (ProjMod (RevBraided.of A)) :=
    ProjMod.isFusion k (A := RevBraided.of A) ⟨inferInstance, hA.2.1, hA.2.2⟩
  rw [← FPdimCat_eq_of_isTensorEquivalent k (isTensorEquivalent_projMod k A hA.2.1)]
  exact ProjMod.FPdimCat_mul_FPdim k (A := RevBraided.of A)

end Fusion

section FusionExample

open groupCohomology VecG LagrangianAlgebraSanity

attribute [local instance] toric_isFusion

/-- In the toric code, with the braiding from the hyperbolic form, there is a commutative
algebra of dimension `2` whose right modules form a fusion category under `⊗_A`. -/
theorem exists_toric_isFusion :
    let T := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
    ∃ (_ : MonoidalPreadditive T) (_ : HasCoequalizers T)
      (_ : ∀ X : T, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : T, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (A : T) (_ : MonObj A) (_ : IsCommMonObj A),
      FPdim A = 2 ∧ IsFusion ℂ (RightMod A) := by
  intro T
  obtain ⟨A, hAm, hA, h2⟩ := exists_isLagrangianAlgebra_toric (k := ℂ)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := T)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := T)
  have := IsMultitensor.hasCoequalizers ℂ T
  have hl : ∀ X : T, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have hr : ∀ X : T, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have := hA.1.1
  exact ⟨inferInstance, inferInstance, hl, hr, A, hAm, hA.1.1, h2,
    isFusion_of_isCondensable ℂ A hA.1⟩

end FusionExample

section Toric

open ToricRep

/-- In the toric code the left unitor of the module `m ⊗ (𝟙 ⊕ e)` is not induced by the inverse
braiding followed by the action: the two conventions for the left action differ. -/
theorem toric_leftUnitor_ne_inv :
    tensorπ (𝟙_ (RightMod chargeAlg)) (free chargeAlg m) ≫ (λ_ (free chargeAlg m)).hom.1 ≠
      (β_ (free chargeAlg m).X chargeAlg).inv ≫ (free chargeAlg m).act := by
  intro h
  have h1 := (tensorπ_leftUnitor (free chargeAlg m)).symm.trans h
  have hloc : isLocal chargeAlg (free chargeAlg m) := by
    change (β_ (free chargeAlg m).X chargeAlg).hom ≫ (β_ chargeAlg (free chargeAlg m).X).hom ≫
      (free chargeAlg m).act = (free chargeAlg m).act
    rw [h1, Iso.hom_inv_id_assoc]
  exact toric_free_m_not_isLocal hloc

/-- In the toric code, for `A = 𝟙 ⊕ e`, the projection `A ⊗ A ⟶ A ⊗_A A` is not a monomorphism:
the tensor product over `A` is a proper quotient. -/
theorem toric_tensorπ_not_mono :
    ¬ Mono (tensorπ (𝟙_ (RightMod chargeAlg)) (𝟙_ (RightMod chargeAlg))) := by
  intro h
  have hi : IsIso ((forget chargeAlg).map (ρ_ (𝟙_ (RightMod chargeAlg))).hom) := inferInstance
  have hm : Mono (ρ_ (𝟙_ (RightMod chargeAlg))).hom.1 := @IsIso.mono_of_iso _ _ _ _ _ hi
  have hμ : Mono μ[chargeAlg] := by
    have e : tensorπ (𝟙_ (RightMod chargeAlg)) (𝟙_ (RightMod chargeAlg)) ≫
        (ρ_ (𝟙_ (RightMod chargeAlg))).hom.1 = μ[chargeAlg] :=
      tensorπ_rightUnitor (𝟙_ (RightMod chargeAlg))
    rw [← e]
    exact @mono_comp _ _ _ _ _ _ h _ hm
  exact ToricRep.mul_chargeAlg_not_mono hμ

end Toric

end RightMod

end TensorCat
