import Canon.Lemmas.ModularExtension.SVecSquareProduct
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.LocalModule.LineAlg
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.Witnesses.ChargeFluxRep

/-!
# Tests for the braided monoidal category of local modules

For a commutative algebra `A` in a braided monoidal category with coequalizers preserved by the
tensor product:

* the projection `M ⊗ N ⟶ M ⊗_A N` is an epimorphism that identifies the action of `A` on `M`
  with its action on `N` through the braiding `A ⊗ N ⟶ N ⊗ A`, or through the inverse braiding
  `N ⊗ A ⟶ A ⊗ N`, and it is universal for this;
* `A` acts on `M ⊗_A N` through `N`;
* the unit object is `A` with its multiplication, the unitors are induced by the actions, and
  the associator and the tensor product of morphisms by those of the ambient category;
* over the unit object, the tensor product of local modules is the tensor product;
* the tensor product over `A` of the free module `X ⊗ A` with a local module `N` is `X ⊗ N`;
* the free module `X ⊗ A` on an object that centralizes `A` is free: module maps out of it are
  the morphisms out of `X`; and the free module on `X ⊗ Y` is the tensor product over `A` of
  the free modules on `X` and on `Y`, the free module on the unit object being the unit;
* the braiding `M ⊗_A N ≅ N ⊗_A M` of local modules is induced by the braiding
  `c_{M,N} : M ⊗ N ≅ N ⊗ M` of the ambient category, its inverse by `c_{M,N}⁻¹`, and it is the
  only morphism `M ⊗_A N ⟶ N ⊗_A M` induced by `c_{M,N}`;
* the double braiding of local modules is induced by the double braiding of the ambient
  category; in a symmetric category every module over a commutative algebra is local, and the
  local modules form a symmetric category;
* the forgetful functor to the ambient category is lax braided.

In the toric code, for the algebra `𝟙 ⊕ e`: the projection `A ⊗ A ⟶ A ⊗_A A` is not a
monomorphism, the quotient is a proper one.

In the toric code the braiding of the electric line with the magnetic line, as local modules
over the unit object, is induced by minus the exchange of the two factors, and the braiding of
the magnetic line with the electric line by the exchange itself: the braiding of local modules
is not the reversed braiding.  Their double braiding is `-1`: the braiding of local modules is
not symmetric.

In the Deligne square of super vector spaces, the category of `ℤ/2 × ℤ/2`-graded vector spaces
with braiding `(-1)^(a a' + b b')`, the diagonal algebra `δ_(0, 0) ⊕ δ_(1, 1)` is condensable
and is not the unit object.  The free module functor on the first factor is a braided monoidal
equivalence from super vector spaces onto its local modules, and the free module on the odd
line has self-braiding `-1`, as the odd line itself has.

In the toric code in pointed form, `ℤ/2 × ℤ/2`-graded vector spaces with braiding `(-1)^(a b')`,
the electric algebra `𝟙 ⊕ e` is a Lagrangian algebra: its local modules form a category
equivalent to the category of vector spaces, while the free module on the magnetic line is a
module that is not local.  In the square of the toric code the local modules over the diagonal
algebra `𝟙 ⊕ (ε ⊠ ε)` of the fermion pair form a category braided equivalent to the toric code.
-/

namespace TensorCat

namespace LocalMod

open CategoryTheory MonoidalCategory MonObj BraidedCategory Limits

universe v u

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product of the monoidal category of local modules is `tensor`. -/
theorem tensorObj_eq_tensor (M N : LocalMod A) : M ⊗ N = tensor M N :=
  rfl

/-- The projection onto `M ⊗_A N` identifies the action of `A` on `M` with its action on `N`
after the braiding `A ⊗ N ⟶ N ⊗ A`. -/
theorem tensorπ_coequalizes (M N : LocalMod A) :
    (M.act ▷ N.X ≫ tensorπ M N : (M.X ⊗ A) ⊗ N.X ⟶ (M ⊗ N).X) =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ tensorπ M N :=
  tensorπ_condition M N

/-- The same with the inverse braiding `N ⊗ A ⟶ A ⊗ N`: for local modules the two conventions
for the left action give the same tensor product. -/
theorem tensorπ_coequalizes_inv (M N : LocalMod A) :
    (M.act ▷ N.X ≫ tensorπ M N : (M.X ⊗ A) ⊗ N.X ⟶ (M ⊗ N).X) =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ tensorπ M N := by
  rw [← lact_eq_inv]
  exact tensorπ_condition M N

/-- The projection onto `M ⊗_A N` is an epimorphism: two morphisms out of `M ⊗_A N` that agree
after the projection are equal. -/
theorem tensorπ_cancel {M N : LocalMod A} {Z : C} (g g' : (M ⊗ N).X ⟶ Z)
    (h : tensorπ M N ≫ g = tensorπ M N ≫ g') : g = g' :=
  (cancel_epi (tensorπ M N)).1 h

/-- The universal property of `M ⊗_A N`: a morphism out of `M ⊗ N` that does not see on which
factor the algebra acts factors uniquely through the projection. -/
theorem existsUnique_tensorπ_comp {M N : LocalMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    ∃! g : (M ⊗ N).X ⟶ Z, tensorπ M N ≫ g = f :=
  ⟨tensorDesc f h, tensorπ_desc f h, fun g hg => by
    rw [← cancel_epi (tensorπ M N), hg, tensorπ_desc]⟩

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
theorem tensorπ_comp_act (M N : LocalMod A) :
    tensorπ M N ▷ A ≫ (M ⊗ N).act =
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ tensorπ M N :=
  tensorπ_act M N

/-- The unit object of local modules is the algebra, acting on itself by multiplication. -/
theorem tensorUnit_eq : (𝟙_ (LocalMod A)).X = A ∧ (𝟙_ (LocalMod A)).act = μ[A] :=
  ⟨rfl, rfl⟩

/-- The right unitor `M ⊗_A A ≅ M` is induced by the action `M ⊗ A ⟶ M`. -/
theorem tensorπ_comp_rightUnitor (M : LocalMod A) :
    tensorπ M (𝟙_ (LocalMod A)) ≫ (ρ_ M).hom.1 = M.act :=
  tensorπ_rightUnitor M

/-- The left unitor `A ⊗_A M ≅ M` is induced by the left action: the braiding `A ⊗ M ⟶ M ⊗ A`
followed by the action. -/
theorem tensorπ_comp_leftUnitor (M : LocalMod A) :
    tensorπ (𝟙_ (LocalMod A)) M ≫ (λ_ M).hom.1 = (β_ A M.X).hom ≫ M.act :=
  tensorπ_leftUnitor M

/-- The associator of local modules is induced by the associator of the ambient category. -/
theorem tensorπ_comp_associator (M N K : LocalMod A) :
    tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) :=
  tensorπ_associator M N K

/-- The tensor product of two morphisms of local modules is induced by their tensor product in
the ambient category. -/
theorem tensorπ_comp_tensorHom {M₁ M₂ N₁ N₂ : LocalMod A} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    tensorπ M₁ N₁ ≫ (f ⊗ₘ g).1 = (f.1 ⊗ₘ g.1) ≫ tensorπ M₂ N₂ :=
  tensorπ_tensorHom f g

/-- An object as a local module over the unit object, which acts through the right unitor. -/
def unitMod (X : C) : LocalMod (𝟙_ C) where
  X := X
  act := (ρ_ X).hom
  act_one := by simp
  act_mul := by
    simp
    monoidal
  act_local := by simp

/-- Over the unit object the tensor product of local modules is the tensor product of the
ambient category: the projection `X ⊗ Y ⟶ X ⊗_𝟙 Y` is an isomorphism. -/
theorem isIso_tensorπ_unitMod (X Y : C) : IsIso (tensorπ (unitMod X) (unitMod Y)) := by
  have h : (unitMod X).act ▷ (unitMod Y).X ≫ 𝟙 ((unitMod X).X ⊗ (unitMod Y).X) =
      (α_ (unitMod X).X (𝟙_ C) (unitMod Y).X).hom ≫
        (unitMod X).X ◁ ((β_ (𝟙_ C) (unitMod Y).X).hom ≫ (unitMod Y).act) ≫
          𝟙 ((unitMod X).X ⊗ (unitMod Y).X) := by
    simp [unitMod]
  refine ⟨tensorDesc (𝟙 ((unitMod X).X ⊗ (unitMod Y).X)) h, tensorπ_desc _ h, ?_⟩
  rw [← cancel_epi (tensorπ (unitMod X) (unitMod Y)), tensorπ_desc_assoc, Category.id_comp,
    Category.comp_id]

/-- Over the unit object the underlying object of the tensor product of local modules is the
tensor product of the ambient category. -/
theorem nonempty_tensorObj_unitMod_iso (X Y : C) :
    Nonempty ((unitMod X ⊗ unitMod Y).X ≅ X ⊗ Y) :=
  have := isIso_tensorπ_unitMod X Y
  ⟨(asIso (tensorπ (unitMod X) (unitMod Y))).symm⟩

/-- The algebra, acting on itself by multiplication, is a unit for the tensor product on both
sides. -/
theorem nonempty_tensorObj_unit_iso (M : LocalMod A) :
    Nonempty (M ⊗ unit A ≅ M) ∧ Nonempty (unit A ⊗ M ≅ M) :=
  ⟨⟨ρ_ M⟩, ⟨λ_ M⟩⟩

/-- The tensor product over `A` of the free module on an object `X` with a local module `N` is
`X ⊗ N`: the morphism `(X ⊗ A) ⊗ N ⟶ X ⊗ N` that lets `A` act on `N` from the left, through
the braiding `A ⊗ N ⟶ N ⊗ A`, induces an isomorphism `(X ⊗ A) ⊗_A N ≅ X ⊗ N`. -/
theorem exists_tensorObj_free_iso (X : C) (h : Centralize X A) (N : LocalMod A) :
    ∃ i : (free A X h ⊗ N).X ≅ X ⊗ N.X,
      tensorπ (free A X h) N ≫ i.hom = (α_ X A N.X).hom ≫ X ◁ ((β_ A N.X).hom ≫ N.act) := by
  obtain ⟨l, hl⟩ : ∃ l : A ⊗ N.X ⟶ N.X, l = (β_ A N.X).hom ≫ N.act := ⟨_, rfl⟩
  have hl1 : η[A] ▷ N.X ≫ l = (λ_ N.X).hom := by
    rw [hl]
    exact lact_one N
  have hl2 : μ[A] ▷ N.X ≫ l = (α_ A A N.X).hom ≫ A ◁ l ≫ l := by
    rw [hl]
    exact lact_mul N
  have hcond : (free A X h).act ▷ N.X ≫ tensorπ (free A X h) N =
      (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l ≫ tensorπ (free A X h) N := by
    rw [hl]
    exact tensorπ_condition (free A X h) N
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
  obtain ⟨f, hf⟩ : ∃ f : (free A X h).X ⊗ N.X ⟶ X ⊗ N.X, f = (α_ X A N.X).hom ≫ X ◁ l :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : X ⟶ (free A X h).X, u = (ρ_ X).inv ≫ X ◁ η[A] := ⟨_, rfl⟩
  have hcoeq' : (free A X h).act ▷ N.X ≫ f =
      (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f := by
    rw [hf, ← hl]
    exact hcoeq
  obtain ⟨j, hj⟩ : ∃ j : (free A X h).X ⟶ (free A X h).X ⊗ A, j = u ▷ A := ⟨_, rfl⟩
  have hja : j ≫ (free A X h).act = 𝟙 (free A X h).X := by
    rw [hj, hu]
    exact hunit
  have huf : u ▷ N.X ≫ f = 𝟙 (X ⊗ N.X) := by
    rw [hu, hf]
    exact hsec
  have hnat : j ▷ N.X ≫ (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l =
      f ≫ u ▷ N.X := by
    rw [hj, hf]
    exact nat u
  refine ⟨⟨tensorDesc f hcoeq', u ▷ N.X ≫ tensorπ (free A X h) N, ?_, ?_⟩,
    (tensorπ_desc f hcoeq').trans (by rw [hf, hl])⟩
  · rw [← cancel_epi (tensorπ (free A X h) N), tensorπ_desc_assoc]
    refine Eq.trans ?_ (Category.comp_id _).symm
    calc f ≫ u ▷ N.X ≫ tensorπ (free A X h) N
        = j ▷ N.X ≫ (α_ (free A X h).X A N.X).hom ≫ (free A X h).X ◁ l ≫
            tensorπ (free A X h) N := by
          rw [← Category.assoc, ← hnat, Category.assoc, Category.assoc]
      _ = (j ≫ (free A X h).act) ▷ N.X ≫ tensorπ (free A X h) N := by
          rw [← hcond, comp_whiskerRight, Category.assoc]
      _ = tensorπ (free A X h) N := by
          rw [hja, id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, tensorπ_desc, huf]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The free module is free: for an object `X` that centralizes `A` and a local module `N`,
every morphism `g : X ⟶ N` of the ambient category is the restriction, along the unit
`X ⟶ X ⊗ A` of the algebra, of exactly one module map `X ⊗ A ⟶ N`, and that map is `g ⊗ A`
followed by the action of `N`.  So the free module functor is left adjoint to the forgetful
functor. -/
theorem existsUnique_free_hom (X : C) (h : Centralize X A) (N : LocalMod A) (g : X ⟶ N.X) :
    (∃! f : free A X h ⟶ N, ((ρ_ X).inv ≫ X ◁ η[A]) ≫ f.1 = g) ∧
      ∀ f : free A X h ⟶ N, ((ρ_ X).inv ≫ X ◁ η[A]) ≫ f.1 = g → f.1 = g ▷ A ≫ N.act := by
  have key : ∀ f : free A X h ⟶ N, ((ρ_ X).inv ≫ X ◁ η[A]) ≫ f.1 = g → f = freeDesc h N g := by
    intro f hf
    rw [eq_freeDesc h f]
    exact congrArg (freeDesc h N) hf
  exact ⟨⟨freeDesc h N g, freeGen_freeDesc h N g, key⟩,
    fun f hf => congrArg Subtype.val (key f hf)⟩

/-- The objects that centralize `A` are closed under the tensor product and contain the unit. -/
instance centralize_isMonoidal : ObjectProperty.IsMonoidal (fun X : C => Centralize X A) where
  prop_unit := centralize_unit_left A
  prop_tensor _ _ hX hY := Centralize.tensor_left hX hY

/-- The free module functor is monoidal: for objects `X` and `Y` that centralize `A` the free
module on `X ⊗ Y` is the tensor product over `A` of the free modules on `X` and on `Y`, by the
module map that sends the generators `X ⊗ Y` to the image in `(X ⊗ A) ⊗_A (Y ⊗ A)` of the
generators of the two factors; and the free module on the unit object is the unit object `A` of
local modules. -/
theorem exists_free_tensor_iso (X Y : C) (hX : Centralize X A) (hY : Centralize Y A) :
    (∃ i : free A (X ⊗ Y) (Centralize.tensor_left hX hY) ≅ free A X hX ⊗ free A Y hY,
      ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ η[A]) ≫ i.hom.1 =
        (((ρ_ X).inv ≫ X ◁ η[A]) ⊗ₘ ((ρ_ Y).inv ≫ Y ◁ η[A])) ≫
          tensorπ (free A X hX) (free A Y hY)) ∧
      Nonempty (free A (𝟙_ C) (centralize_unit_left A) ≅ 𝟙_ (LocalMod A)) := by
  let P : ObjectProperty C := fun X : C => Centralize X A
  let F := freeFunctor (A := A) P.ι (fun d => d.property)
  refine ⟨⟨(Functor.Monoidal.μIso F ⟨X, hX⟩ ⟨Y, hY⟩).symm, ?_⟩,
    ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  exact (freeFunctorGen_δ (A := A) P.ι (fun d => d.property) ⟨X, hX⟩ ⟨Y, hY⟩).trans
    (Category.id_comp _)

end Tensor

section ToricTensor

open ChargeFluxRep

/-- In the toric code, for the algebra `A = 𝟙 ⊕ e`, the projection `A ⊗ A ⟶ A ⊗_A A` is not a
monomorphism: the tensor product over `A` is a proper quotient of the tensor product. -/
theorem toric_tensorπ_not_mono :
    ¬ Mono (tensorπ (𝟙_ (LocalMod chargeAlg)) (𝟙_ (LocalMod chargeAlg))) := by
  intro h
  have hi : IsIso ((forget chargeAlg).map (ρ_ (𝟙_ (LocalMod chargeAlg))).hom) := inferInstance
  have hm : Mono (ρ_ (𝟙_ (LocalMod chargeAlg))).hom.1 := @IsIso.mono_of_iso _ _ _ _ _ hi
  have hμ : Mono μ[chargeAlg] := by
    have e : tensorπ (𝟙_ (LocalMod chargeAlg)) (𝟙_ (LocalMod chargeAlg)) ≫
        (ρ_ (𝟙_ (LocalMod chargeAlg))).hom.1 = μ[chargeAlg] :=
      tensorπ_rightUnitor (𝟙_ (LocalMod chargeAlg))
    rw [← e]
    exact @mono_comp _ _ _ _ _ _ h _ hm
  exact ToricRep.mul_chargeAlg_not_mono hμ

end ToricTensor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The braiding of local modules is induced by the braiding `c_{M,N}` of the ambient
category. -/
theorem tensorπ_comp_braiding (M N : LocalMod A) :
    tensorπ M N ≫ (β_ M N).hom.1 = (β_ M.X N.X).hom ≫ tensorπ N M :=
  tensorπ_braiding M N

/-- The inverse of the braiding of local modules is induced by `c_{M,N}⁻¹`. -/
theorem tensorπ_comp_braiding_inv (M N : LocalMod A) :
    tensorπ N M ≫ (β_ M N).inv.1 = (β_ M.X N.X).inv ≫ tensorπ M N := by
  have e : (β_ M N).hom.1 ≫ (β_ M N).inv.1 = 𝟙 (M ⊗ N).X :=
    congrArg Subtype.val (β_ M N).hom_inv_id
  rw [Iso.eq_inv_comp, ← Category.assoc, ← tensorπ_comp_braiding, Category.assoc, e,
    Category.comp_id]

/-- The braiding of local modules is the only morphism of local modules `M ⊗_A N ⟶ N ⊗_A M`
induced by the braiding `c_{M,N}` of the ambient category. -/
theorem eq_braiding_of_tensorπ_comp {M N : LocalMod A} (g : M ⊗ N ⟶ N ⊗ M)
    (h : tensorπ M N ≫ g.1 = (β_ M.X N.X).hom ≫ tensorπ N M) : g = (β_ M N).hom := by
  apply Subtype.ext
  rw [← cancel_epi (tensorπ M N), h, tensorπ_comp_braiding]

/-- The double braiding of local modules is induced by the double braiding of the ambient
category. -/
theorem tensorπ_comp_braiding_comp_braiding (M N : LocalMod A) :
    tensorπ M N ≫ ((β_ M N).hom ≫ (β_ N M).hom).1 =
      ((β_ M.X N.X).hom ≫ (β_ N.X M.X).hom) ≫ tensorπ M N := by
  have e : ((β_ M N).hom ≫ (β_ N M).hom).1 = (β_ M N).hom.1 ≫ (β_ N M).hom.1 := rfl
  rw [e, ← Category.assoc, tensorπ_comp_braiding, Category.assoc, tensorπ_comp_braiding,
    Category.assoc]

/-- The forgetful functor from local modules to the ambient category is lax braided: the
projections `M ⊗ N ⟶ M ⊗_A N` intertwine the braiding of the ambient category with the braiding
of local modules. -/
noncomputable instance forgetLaxBraided : (forget A).LaxBraided where
  braided M N := tensorπ_comp_braiding M N

end General

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Over a commutative algebra in a symmetric monoidal category the braiding of local modules
is a symmetry. -/
theorem braiding_comp_braiding_of_symmetric (M N : LocalMod A) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) := by
  apply Subtype.ext
  rw [← cancel_epi (tensorπ M N), tensorπ_comp_braiding_comp_braiding,
    SymmetricCategory.symmetry, Category.id_comp]
  exact (Category.comp_id _).symm

/-- Over a commutative algebra in a symmetric monoidal category every action is local, so that
every module is a local module, and the braiding of local modules is a symmetry. -/
theorem act_local_and_braiding_symmetric_of_symmetric :
    (∀ (X : C) (act : X ⊗ A ⟶ X), (β_ X A).hom ≫ (β_ A X).hom ≫ act = act) ∧
      ∀ M N : LocalMod A, (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) :=
  ⟨fun X act => by rw [SymmetricCategory.symmetry_assoc], braiding_comp_braiding_of_symmetric⟩

end Symmetric

section Toric

open ChargeFluxRep

/-- In the toric code the braiding of the electric line `e` with the magnetic line `m`, as local
modules over the unit object, is induced by minus the exchange `x ⊗ y ↦ y ⊗ x` of the two
factors. -/
theorem toric_tensorπ_comp_braiding_e_m :
    tensorπ (unitMod e) (unitMod m) ≫ (β_ (unitMod e) (unitMod m)).hom.1 =
      -((swap e m).hom ≫ tensorπ (unitMod m) (unitMod e)) := by
  have h : (β_ (unitMod e).X (unitMod m).X).hom =
      -((swap e m).hom : (unitMod e).X ⊗ (unitMod m).X ⟶ (unitMod m).X ⊗ (unitMod e).X) :=
    ToricRep.braiding_e_m
  exact (tensorπ_comp_braiding (unitMod e) (unitMod m)).trans
    ((congrArg (· ≫ tensorπ (unitMod m) (unitMod e)) h).trans (Preadditive.neg_comp _ _))

/-- In the toric code the braiding of the magnetic line `m` with the electric line `e`, as local
modules over the unit object, is induced by the exchange `x ⊗ y ↦ y ⊗ x` of the two factors,
without a sign. -/
theorem toric_tensorπ_comp_braiding_m_e :
    tensorπ (unitMod m) (unitMod e) ≫ (β_ (unitMod m) (unitMod e)).hom.1 =
      (swap m e).hom ≫ tensorπ (unitMod e) (unitMod m) := by
  have h : (β_ (unitMod m).X (unitMod e).X).hom =
      ((swap m e).hom : (unitMod m).X ⊗ (unitMod e).X ⟶ (unitMod e).X ⊗ (unitMod m).X) :=
    ToricRep.braiding_m_e
  exact (tensorπ_comp_braiding (unitMod m) (unitMod e)).trans
    (congrArg (· ≫ tensorπ (unitMod e) (unitMod m)) h)

/-- In the toric code the electric line `e` and the magnetic line `m`, as local modules over
the unit object, have double braiding `-1`. -/
theorem toric_braiding_e_m :
    (β_ (unitMod e) (unitMod m)).hom ≫ (β_ (unitMod m) (unitMod e)).hom =
      -𝟙 (unitMod e ⊗ unitMod m) := by
  apply Subtype.ext
  rw [← cancel_epi (tensorπ (unitMod e) (unitMod m)), tensorπ_comp_braiding_comp_braiding]
  have h : (β_ (unitMod e).X (unitMod m).X).hom ≫ (β_ (unitMod m).X (unitMod e).X).hom =
      -𝟙 ((unitMod e).X ⊗ (unitMod m).X) := ToricRep.braiding_e_m_comp_braiding_m_e
  have e' : (-𝟙 (unitMod e ⊗ unitMod m) : unitMod e ⊗ unitMod m ⟶ unitMod e ⊗ unitMod m).1 =
      -𝟙 (unitMod e ⊗ unitMod m).X := rfl
  rw [h, Preadditive.neg_comp, Category.id_comp, e', Preadditive.comp_neg, Category.comp_id]

/-- In the toric code the braiding of the local modules `e` and `m` over the unit object is not
a symmetry. -/
theorem toric_braiding_e_m_ne :
    (β_ (unitMod e) (unitMod m)).hom ≫ (β_ (unitMod m) (unitMod e)).hom ≠
      𝟙 (unitMod e ⊗ unitMod m) := by
  intro h
  have h1 := congrArg Subtype.val h
  have h2 := tensorπ_comp_braiding_comp_braiding (unitMod e) (unitMod m)
  rw [h1] at h2
  have h3 : (β_ (unitMod e).X (unitMod m).X).hom ≫ (β_ (unitMod m).X (unitMod e).X).hom =
      -𝟙 ((unitMod e).X ⊗ (unitMod m).X) := ToricRep.braiding_e_m_comp_braiding_m_e
  rw [h3] at h2
  have hi := isIso_tensorπ_unitMod (e : ChargeFluxRep) m
  have h4 : 𝟙 ((unitMod e).X ⊗ (unitMod m).X) = -𝟙 ((unitMod e).X ⊗ (unitMod m).X) := by
    rw [← cancel_mono (tensorπ (unitMod e) (unitMod m)), ← h2]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact ToricRep.neg_id_e_m_ne h4.symm

end Toric

section SVecSquare

open VecG groupCohomology

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- The diagonal algebra `δ_(0, 0) ⊕ δ_(1, 1)` of the Deligne square of super vector spaces is
condensable, and the free module functor `c ↦ c ⊗ A` on the first factor is a braided monoidal
equivalence from super vector spaces, in the matrix model, onto its local modules. -/
theorem sVecSq_exists_braided_equivalence :
    IsCondensable ℂ sVecSqAlg ∧
      ∃ (H : SVecModel ⥤ LocalMod sVecSqAlg) (_ : H.Braided), H.IsEquivalence ∧
        ∀ c : SVecModel, H.obj c =
          free sVecSqAlg ((pushforward sVecSqFst.toCocycleHom).obj c) (centralize_sVecSq _ _) :=
  ⟨isCondensable_sVecSqAlg, freeFunctor (A := sVecSqAlg) (pushforward sVecSqFst.toCocycleHom)
    (fun _ => centralize_sVecSq _ _), inferInstance, isEquivalence_freeFunctor_sVecSqFst,
    fun _ => rfl⟩

/-- In the matrix model of super vector spaces the odd line has self-braiding `-1`. -/
theorem sVecModel_braiding_odd :
    (β_ (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1))
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1))).hom =
      -𝟙 _ := by
  apply VecG.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_braiding_hom, mat_neg_apply, mat_id_apply, if_pos rfl, if_pos rfl]
  change ((zsign ℂ ((1 : ZMod 2) * 1) : ℂˣ) : ℂ) = -1
  rw [_root_.mul_one, zsign_one]
  rfl

/-- A braided additive functor sends an object with self-braiding `-1` to such an object. -/
theorem braiding_map_eq_neg_id {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Braided] [F.Additive] {X : C} (h : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = -𝟙 (F.obj X ⊗ F.obj X) := by
  have h1 := Functor.LaxBraided.braided (F := F) X X
  rw [h, F.map_neg, F.map_id, Preadditive.comp_neg, Category.comp_id] at h1
  have h2 := congrArg (· ≫ Functor.OplaxMonoidal.δ F X X) h1
  simp only [Preadditive.neg_comp, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h2
  exact h2.symm

/-- Over the diagonal algebra of the Deligne square of super vector spaces, the free local
module on the odd line of the first factor has self-braiding `-1`: the braiding of local
modules over this algebra is the braiding of super vector spaces. -/
theorem sVecSq_braiding_free_odd :
    (β_ (free sVecSqAlg ((pushforward sVecSqFst.toCocycleHom).obj
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1)))
        (centralize_sVecSq _ _))
      (free sVecSqAlg ((pushforward sVecSqFst.toCocycleHom).obj
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 1)))
        (centralize_sVecSq _ _))).hom = -𝟙 _ :=
  braiding_map_eq_neg_id (freeFunctor (A := sVecSqAlg) (pushforward sVecSqFst.toCocycleHom)
    (fun _ => centralize_sVecSq _ _)) sVecModel_braiding_odd

end SVecSquare

section Lagrangian

open VecG groupCohomology

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- The toric code as a pointed braided category: `ℤ/2 × ℤ/2`-graded vector spaces, the
braiding of the lines of degrees `(a, b)` and `(a', b')` being `(-1)^(a b')`. -/
abbrev ToricVec : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))

/-- The electric algebra `𝟙 ⊕ e` of the toric code, where `e` is the line of degree `(1, 0)`:
a Lagrangian algebra. -/
abbrev toricElectricAlg : ToricVec := lineAlg _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))

noncomputable instance : MonObj toricElectricAlg :=
  lineAlgMonObj (fun _ _ _ => rfl) _ (by decide)

instance : IsCommMonObj toricElectricAlg :=
  isCommMonObj_lineAlg (ζ := toricCocycle ℂ) (fun _ _ _ => rfl) _ (by decide)
    (by rw [toricCocycle_braid_self]; simp)

/-- The electric algebra of the toric code is condensable. -/
theorem isCondensable_toricElectricAlg : IsCondensable ℂ toricElectricAlg :=
  isCondensable_lineAlg (ζ := toricCocycle ℂ) (fun _ _ _ => rfl) _ (by decide)
    (by rw [toricCocycle_braid_self]; simp) (by decide) two_ne_zero

/-- **Condensing a Lagrangian algebra gives vector spaces.**  The local modules over the
electric algebra `𝟙 ⊕ e` of the toric code are the free modules on the multiples of the unit
object: the category of graded vector spaces of the trivial group is braided equivalent to
the category of local modules. -/
theorem isBraidedEquivalent_localMod_toricElectricAlg :
    IsBraidedEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)))
      (LocalMod toricElectricAlg) := by
  refine isBraidedEquivalent_localMod_lineAlg (AbelianCocycleHom.ofSubsingleton _ _)
    (fun _ _ _ => rfl) (by decide) rfl rfl (fun _ _ _ => Subsingleton.elim _ _)
    (fun g => g.toAdd.1 = 0) ?_ (fun _ => rfl) ?_ ?_
  · intro g
    have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
    exact h g.toAdd.1
  · intro g hg hp
    rw [toricCocycle_pairing, zsign_eq_one_iff ℂ two_ne_zero] at hp
    have hp' : g.toAdd.2 = 0 := by simpa using hp
    exact ⟨PUnit.unit, (Multiplicative.toAdd.injective (Prod.ext hg hp')).symm⟩
  · intro h
    exact (toricCocycle ℂ).2.pairing_one_left _

/-- In the toric code the magnetic line `m`, of degree `(0, 1)`, does not centralize the
electric algebra: its double braiding with `e` is `-1`.  So the free module `m ⊗ (𝟙 ⊕ e)` is
not a local module, and locality cuts the modules over the electric algebra down to the free
modules on multiples of the unit object. -/
theorem not_centralize_magnetic_toricElectricAlg :
    ¬ Centralize (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
      (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))) toricElectricAlg := by
  rw [VecG.centralize_iff]
  intro h
  have h1 := h PUnit.unit true
  rw [toricCocycle_pairing, zsign_eq_one_iff ℂ two_ne_zero] at h1
  exact absurd h1 (by decide)

/-- The local modules over the electric algebra of the toric code form a category tensor
equivalent to the category of finite dimensional vector spaces. -/
theorem isTensorEquivalent_localMod_toricElectricAlg :
    IsTensorEquivalent ℂ (LocalMod toricElectricAlg) (FGModuleCat ℂ) :=
  isBraidedEquivalent_localMod_toricElectricAlg.isTensorEquivalent.symm.trans
    (isTensorEquivalent_fgModuleCat_of_subsingleton _)

end Lagrangian

section Diagonal

open VecG groupCohomology

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- The square of the toric code as a pointed braided category: vector spaces graded by
`(ℤ/2 × ℤ/2) × (ℤ/2 × ℤ/2)`, with the product of the braidings of the two factors. -/
abbrev ToricSqVec : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle
    (mulAbelianCocycles₃.prod (toricCocycle ℂ) (toricCocycle ℂ)))

/-- The diagonal algebra `𝟙 ⊕ (ε ⊠ ε)` of the square of the toric code, where `ε` is the
fermion of degree `(1, 1)`. -/
abbrev toricSqDiagAlg : ToricSqVec :=
  lineAlg _ ((Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 1)) :
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2))

theorem toricSqDiag_braid_self :
    (mulAbelianCocycles₃.prod (toricCocycle ℂ) (toricCocycle ℂ)).1.2
      (Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 1))
      (Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 1)) = 1 := by
  rw [mulAbelianCocycles₃.prod_braid, toricCocycle_braid_self]
  simp

noncomputable instance : MonObj toricSqDiagAlg :=
  lineAlgMonObj (fun _ _ _ => mul_one 1) _ (by decide)

instance : IsCommMonObj toricSqDiagAlg :=
  isCommMonObj_lineAlg (ζ := mulAbelianCocycles₃.prod (toricCocycle ℂ) (toricCocycle ℂ))
    (fun _ _ _ => mul_one 1) _ (by decide) toricSqDiag_braid_self

/-- The diagonal algebra of the square of the toric code is condensable. -/
theorem isCondensable_toricSqDiagAlg : IsCondensable ℂ toricSqDiagAlg :=
  isCondensable_lineAlg (ζ := mulAbelianCocycles₃.prod (toricCocycle ℂ) (toricCocycle ℂ))
    (fun _ _ _ => mul_one 1) _ (by decide) toricSqDiag_braid_self (by decide) two_ne_zero

/-- **Condensing the diagonal fermion pair in the square of the toric code gives the toric
code.**  The local modules over `𝟙 ⊕ (ε ⊠ ε)` are the free modules on the objects
`X ⊠ e^(a + b)`, for `X` of degree `(a, b)`: the toric code is braided equivalent to the
category of local modules. -/
theorem isBraidedEquivalent_localMod_toricSqDiagAlg :
    IsBraidedEquivalent ℂ ToricVec (LocalMod toricSqDiagAlg) := by
  refine isBraidedEquivalent_localMod_lineAlg toricToricSection (fun _ _ _ => mul_one 1)
    (by decide) rfl rfl (fun p q h => congrArg Prod.fst h) (fun g => g.2.toAdd.2 = 0) ?_
    (fun _ => rfl) ?_ ?_
  · intro g
    have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
    exact h g.2.toAdd.2
  · intro g hg hp
    rw [prod_pairing_diag toricCocycle_pairing toricCocycle_pairing,
      zsign_eq_one_iff ℂ two_ne_zero] at hp
    refine ⟨g.1, Prod.ext rfl ?_⟩
    have h : ∀ a b c d : ZMod 2, d = 0 → a + b + (c + d) = 0 → (a + b, (0 : ZMod 2)) = (c, d) := by
      decide
    exact congrArg Multiplicative.ofAdd (h _ _ _ _ hg hp)
  · intro h
    rw [prod_pairing_diag toricCocycle_pairing toricCocycle_pairing]
    have h0 : ∀ a b : ZMod 2, a + b + (a + b + 0) = 0 := by decide
    exact (congrArg (zsign ℂ) (h0 _ _)).trans (zsign_zero ℂ)

end Diagonal

end LocalMod

end TensorCat
