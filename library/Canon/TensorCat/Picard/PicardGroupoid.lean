/-
The Picard categorical group of a braided fusion category.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InducedClass
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ModuleProduct
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The Picard categorical group

Over a braided fusion category `C` the finite semisimple module categories, with the equivalences
up to isomorphism as morphisms and the relative Deligne product over `C` as tensor product, form a
monoidal groupoid. The invertible module categories make up the Picard categorical group of `C`.

* `FurtherTheory.ModuleGroupoid k C`: the monoidal groupoid of module categories.
* `FurtherTheory.PicardGroupoid k C`: the Picard categorical group `Pic(C)`.
* `FurtherTheory.PicardGroup k C`: the Picard group, its isomorphism classes.
-/

noncomputable section

namespace FurtherTheory

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe w

/-- The finite semisimple module categories over a braided finite tensor category, as the objects
of a groupoid whose morphisms are the equivalences of module categories up to isomorphism. -/
def ModuleGroupoid (k : Type w) [Field k] (C : FinTensorCat.{w, w, w + 1} k)
    [BraidedCategory C.carrier] :=
  SemisimpleModuleCat k C

namespace ModuleGroupoid

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

section Morphisms

variable {M N P : SemisimpleModuleCat k C}

/-- The equivalences of module categories among the bimodule functors. -/
def IsModuleEquivalence (F : M.toBimod ⟶ N.toBimod) : Prop :=
  IsModuleFunctor F ∧ F.toFunctor.IsEquivalence

theorem isModuleEquivalence_id (M : SemisimpleModuleCat k C) : IsModuleEquivalence (𝟙 M.toBimod) :=
  ModuleProduct.isEquivalence_id M

theorem IsModuleEquivalence.comp {F : M.toBimod ⟶ N.toBimod} {G : N.toBimod ⟶ P.toBimod}
    (hF : IsModuleEquivalence F) (hG : IsModuleEquivalence G) : IsModuleEquivalence (F ≫ G) :=
  ModuleProduct.isEquivalence_comp hF hG

variable (M N) in
/-- Isomorphism of equivalences of module categories. -/
def isoSetoid : Setoid { F : M.toBimod ⟶ N.toBimod // IsModuleEquivalence F } :=
  (isIsomorphicSetoid (M.toBimod ⟶ N.toBimod)).comap Subtype.val

theorem isoSetoid_of_iso {F G : { F : M.toBimod ⟶ N.toBimod // IsModuleEquivalence F }}
    (e : F.1 ≅ G.1) : isoSetoid M N F G :=
  ⟨e⟩

theorem isoSetoid_comp {F F' : { F : M.toBimod ⟶ N.toBimod // IsModuleEquivalence F }}
    {G G' : { G : N.toBimod ⟶ P.toBimod // IsModuleEquivalence G }} (h : isoSetoid M N F F')
    (h' : isoSetoid N P G G') :
    isoSetoid M P ⟨F.1 ≫ G.1, F.2.comp G.2⟩ ⟨F'.1 ≫ G'.1, F'.2.comp G'.2⟩ := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := And.intro h h'
  exact ⟨Bicategory.whiskerRightIso e _ ≪≫ Bicategory.whiskerLeftIso _ e'⟩

end Morphisms

instance category : Category (ModuleGroupoid k C) where
  Hom M N := Quotient (isoSetoid M N)
  id M := Quotient.mk _ ⟨𝟙 (toBimod M), isModuleEquivalence_id M⟩
  comp := Quotient.map₂ (fun F G => ⟨F.1 ≫ G.1, F.2.comp G.2⟩)
    fun _ _ h _ _ h' => isoSetoid_comp h h'
  id_comp := by
    rintro M N ⟨F⟩
    exact Quotient.sound (isoSetoid_of_iso (Bicategory.leftUnitor F.1))
  comp_id := by
    rintro M N ⟨F⟩
    exact Quotient.sound (isoSetoid_of_iso (Bicategory.rightUnitor F.1))
  assoc := by
    rintro M N P Q ⟨F⟩ ⟨G⟩ ⟨H⟩
    exact Quotient.sound (isoSetoid_of_iso (Bicategory.associator F.1 G.1 H.1))

variable {M N P M' N' P' : ModuleGroupoid k C}

/-- The morphism that an equivalence of module categories names. -/
def homMk {F : toBimod M ⟶ toBimod N} (hF : IsModuleEquivalence F) : M ⟶ N :=
  Quotient.mk _ ⟨F, hF⟩

/-- An equivalence that names the morphism `f`. -/
def rep (f : M ⟶ N) : toBimod M ⟶ toBimod N :=
  (Quotient.out f).1

theorem isModuleEquivalence_rep (f : M ⟶ N) : IsModuleEquivalence (rep f) :=
  (Quotient.out f).2

theorem homMk_rep (f : M ⟶ N) : homMk (isModuleEquivalence_rep f) = f :=
  Quotient.out_eq f

theorem nonempty_rep_homMk {F : toBimod M ⟶ toBimod N} (hF : IsModuleEquivalence F) :
    Nonempty (rep (homMk hF) ≅ F) :=
  Quotient.mk_out (s := isoSetoid M N) ⟨F, hF⟩

theorem isIso_homMk {F : toBimod M ⟶ toBimod N} (hF : IsModuleEquivalence F) :
    IsIso (homMk hF) := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence F hF.2
  exact ⟨homMk ⟨hF.1.of_inverse η ε, Functor.IsEquivalence.mk' F.toFunctor
    (FinBimodCat.toFunctorIso ε).symm (FinBimodCat.toFunctorIso η)⟩,
    Quotient.sound ⟨η⟩, Quotient.sound ⟨ε⟩⟩

instance : IsGroupoid (ModuleGroupoid k C) where
  all_isIso f := homMk_rep f ▸ isIso_homMk _

/-- Morphisms `M ⟶ M'` and `N ⟶ N'` induce one from the product of `M` and `N` to that of `M'` and
`N'`. -/
theorem exists_induced (c : Product M N P) (c' : Product M' N' P') (f : M ⟶ M') (g : N ⟶ N') :
    ∃ h : P ⟶ P', c.1.IsInduced c'.1 (rep f) (rep g) (rep h) := by
  obtain ⟨H, hH, h⟩ := ModuleProduct.exists_induced c c' (isModuleEquivalence_rep f)
    (isModuleEquivalence_rep g)
  obtain ⟨e⟩ := nonempty_rep_homMk hH
  exact ⟨homMk hH, IsInducedFunctor.of_iso e.symm h⟩

/-- The morphism that `f` and `g` induce between products. -/
def induced (c : Product M N P) (c' : Product M' N' P') (f : M ⟶ M') (g : N ⟶ N') : P ⟶ P' :=
  (exists_induced c c' f g).choose

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- The product `M ⊠_C N`: a choice, unique up to equivalence. -/
def prod (M N : ModuleGroupoid k C) : ModuleGroupoid k C :=
  (exists_product M N).choose

/-- The chosen product is one. -/
def product (M N : ModuleGroupoid k C) : Product M N (prod M N) :=
  (exists_product M N).choose_spec.some

/-- The product is associative. -/
theorem exists_associator (M N K : ModuleGroupoid k C) :
    ∃ a : prod (prod M N) K ≅ prod M (prod N K),
      FinBimodCat.Composite.IsAssociator (product M N).1 (product (prod M N) K).1 (product N K).1
        (product M (prod N K)).1 (rep a.hom) := by
  obtain ⟨F, hF, h⟩ := ModuleProduct.exists_associator (product M N) (product (prod M N) K)
    (product N K) (product M (prod N K))
  obtain ⟨e⟩ := nonempty_rep_homMk hF
  exact ⟨asIso (homMk hF), IsAssociator.of_iso e.symm h⟩

/-- The product `M ⊠_C N` of module categories as a tensor product, with unit `C` and unit
constraints `l` and `r`. -/
@[reducible]
def monoidalStruct (l : ∀ M : ModuleGroupoid k C, prod (self C) M ≅ M)
    (r : ∀ M : ModuleGroupoid k C, prod M (self C) ≅ M) :
    MonoidalCategoryStruct (ModuleGroupoid k C) where
  tensorObj := prod
  tensorHom f g := induced (product _ _) (product _ _) f g
  whiskerLeft M _ _ g := induced (product _ _) (product _ _) (𝟙 M) g
  whiskerRight f N := induced (product _ _) (product _ _) f (𝟙 N)
  tensorUnit := self C
  associator M N K := (exists_associator M N K).choose
  leftUnitor := l
  rightUnitor := r

open InducedClass in
/-- The laws of a monoidal category hold for unit constraints `C ⊠_C M ≅ M` and `M ⊠_C C ≅ M`
that send `x ⊠ m` and `m ⊠ x` to `x ⊙ₗ m`. -/
theorem exists_unitors :
    ∃ (l : ∀ M : ModuleGroupoid k C, prod (self C) M ≅ M)
      (r : ∀ M : ModuleGroupoid k C, prod M (self C) ≅ M),
      (∃ m : MonoidalCategory (ModuleGroupoid k C),
        m.toMonoidalCategoryStruct = monoidalStruct l r) ∧
      ∀ (M : ModuleGroupoid k C) (x : C.carrier) (m : SemisimpleModuleCat.carrier M),
        Nonempty ((rep (l M).hom).toFunctor.obj
          (((product (self C) M).1.functor.functor.obj x).obj m) ≅ x ⊙ₗ m) ∧
        Nonempty ((rep (r M).hom).toFunctor.obj
          (((product M (self C)).1.functor.functor.obj m).obj x) ≅ x ⊙ₗ m) := by
  let Φ : ModuleGroupoid k C ⥤ EquivClassCat C C :=
    { obj := fun M => ⟨toBimod M⟩
      map := fun f => ⟨Quotient.map (fun F => ⟨F.1, F.2.2⟩) (fun _ _ h => h) f⟩
      map_comp := by
        rintro M N P ⟨F, hF⟩ ⟨G, hG⟩
        exact homMk_comp (M := ⟨toBimod M⟩) (M' := ⟨toBimod N⟩) (M'' := ⟨toBimod P⟩) hF.2 hG.2 _ }
  have hΦ {M N : ModuleGroupoid k C} (f : M ⟶ N) : Φ.map f = EquivClassCat.homMk
      (M := ⟨toBimod M⟩) (N := ⟨toBimod N⟩) (rep f) (isModuleEquivalence_rep f).2 :=
    congrArg Φ.map (homMk_rep f).symm
  have : Φ.Faithful := ⟨by
    rintro M N ⟨F⟩ ⟨G⟩ h
    exact Quotient.sound (Quotient.exact
      (s := EquivClassCat.equivsSetoid ⟨toBimod M⟩ ⟨toBimod N⟩) (a := ⟨F.1, F.2.2⟩)
      (b := ⟨G.1, G.2.2⟩) (congrArg ULift.down h))⟩
  choose L hL hL' using fun M => ModuleProduct.exists_leftUnitor (k := k) (product (self C) M)
  choose R hR hR' using fun M => ModuleProduct.exists_rightUnitor (k := k) (product M (self C))
  refine ⟨fun M => asIso (homMk (hL M)), fun M => asIso (homMk (hR M)), ?_, fun M x m => ?_⟩
  · let := monoidalStruct (fun M => asIso (homMk (hL M))) (fun M => asIso (homMk (hR M)))
    let U : (⟨toBimod (self C)⟩ : EquivClassCat C C) ≅ 𝟙_ (EquivClassCat C C) :=
      asIso (EquivClassCat.homMk (M := ⟨toBimod (self C)⟩) (N := 𝟙_ (EquivClassCat C C))
        (selfToRegular C) (inferInstanceAs (𝟭 C.carrier).IsEquivalence))
    refine InducedClass.exists_monoidalCategory Φ (fun M N => (product M N).1)
      (fun {X X' Y Y'} f g => ?_) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun X Y Z => ?_) U
      (fun X => ?_) (fun X => ?_)
    · have h := Induces.of_isInduced (M := ⟨toBimod X⟩) (M' := ⟨toBimod X'⟩) (N := ⟨toBimod Y⟩)
        (N' := ⟨toBimod Y'⟩) (P := ⟨toBimod (prod X Y)⟩) (P' := ⟨toBimod (prod X' Y')⟩)
        (isModuleEquivalence_rep f).2 (isModuleEquivalence_rep g).2 (isModuleEquivalence_rep _).2
        (exists_induced (product X Y) (product X' Y') f g).choose_spec
      rw [← hΦ, ← hΦ, ← hΦ] at h
      exact h
    · have h := (exists_associator X Y Z).choose_spec
      obtain ⟨e⟩ := EquivClassCat.rep_homMk (M := ⟨toBimod (prod (prod X Y) Z)⟩)
        (N := ⟨toBimod (prod X (prod Y Z))⟩) _
        (isModuleEquivalence_rep (exists_associator X Y Z).choose.hom).2
      rw [← hΦ] at e
      have h' := IsAssociator.of_iso e.symm h
      exact h'
    · exact Induces.of_isInduced (M := ⟨toBimod (self C)⟩) (M' := 𝟙_ (EquivClassCat C C))
        (N := ⟨toBimod X⟩) (N' := ⟨toBimod X⟩) (P := ⟨toBimod (prod (self C) X)⟩)
        (P' := ⟨toBimod X⟩) _ _ (hL X).2 (hL' X)
    · exact Induces.of_isInduced (M := ⟨toBimod X⟩) (M' := ⟨toBimod X⟩)
        (N := ⟨toBimod (self C)⟩) (N' := 𝟙_ (EquivClassCat C C))
        (P := ⟨toBimod (prod X (self C))⟩) (P' := ⟨toBimod X⟩) _ _ (hR X).2 (hR' X)
  · obtain ⟨i⟩ := nonempty_rep_homMk (hL M)
    obtain ⟨j⟩ := nonempty_rep_homMk (hR M)
    obtain ⟨e, -⟩ := hL' M
    obtain ⟨e', -⟩ := hR' M
    exact ⟨⟨(FinBimodCat.toFunctorIso i).app _ ≪≫ e x m⟩,
      ⟨(FinBimodCat.toFunctorIso j).app _ ≪≫ e' m x⟩⟩

instance monoidalCategory : MonoidalCategory (ModuleGroupoid k C) :=
  letI := monoidalStruct (k := k) (C := C) exists_unitors.choose exists_unitors.choose_spec.choose
  InducedClass.monoidalCategoryOfExists exists_unitors.choose_spec.choose_spec.1

/-- Every product of two module categories is isomorphic to their tensor product. -/
theorem nonempty_iso_of_product (c : Product M N P) : Nonempty (M ⊗ N ≅ P) := by
  obtain ⟨H, hH, -⟩ := ModuleProduct.exists_induced (product M N) c
    (ModuleProduct.isEquivalence_id M) (ModuleProduct.isEquivalence_id N)
  exact ⟨asIso (homMk hH)⟩

variable (k C) in
/-- The invertible module categories. -/
def invertible : ObjectProperty (ModuleGroupoid k C) := SemisimpleModuleCat.IsInvertible

instance : (invertible k C).IsMonoidal where
  prop_unit := isInvertible_self
  prop_tensor M N := PicardClosure.isInvertible_product_of_fusion (product M N)

theorem isUnit_toSkeleton (X : (invertible k C).FullSubcategory) : IsUnit (toSkeleton X) := by
  obtain ⟨N, ⟨c⟩⟩ := X.property
  obtain ⟨c'⟩ := PicardClosure.nonempty_product_symm ⟨c⟩
  obtain ⟨e⟩ := nonempty_iso_of_product c
  obtain ⟨e'⟩ := nonempty_iso_of_product c'
  exact (isUnit_toSkeleton_iff X).2 ⟨⟨N, X.obj, ⟨c'⟩⟩, ⟨(invertible k C).isoMk e⟩,
    ⟨(invertible k C).isoMk e'⟩⟩

instance : IsCategoricalGroup (invertible k C).FullSubcategory where
  all_isIso f := isIso_of_reflects_iso f (invertible k C).ι
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    exact isUnit_toSkeleton X

end ModuleGroupoid

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : FinTensorCat.{w, w, w + 1} k)
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- The invertible module categories over `C`, the equivalences between them up to isomorphism, and
the tensor product `⊠_C`. -/
@[reducible]
def PicardGroupoid.bundle :
    (P : Type (w + 2)) × (_ : Category.{w + 1} P) × MonoidalCategory P :=
  ⟨(ModuleGroupoid.invertible k C).FullSubcategory, inferInstance, inferInstance⟩

/-- The Picard categorical group `Pic(C)` of a braided fusion category `C` over an algebraically
closed field of characteristic zero. The objects are the invertible module categories over `C`
(`TensorCat.SemisimpleModuleCat.IsInvertible`), the morphisms are the equivalences of module
categories up to isomorphism, the tensor product is `⊠_C` and the unit is `C`.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.281
Convention: module categories are finite and semisimple, and `C` need not be modular; one product `M ⊠_C N` is chosen for each `M` and `N`, another choice giving a monoidally equivalent category. -/
def PicardGroupoid : Type (w + 2) := (PicardGroupoid.bundle k C).1

instance PicardGroupoid.category : Category (PicardGroupoid k C) := (bundle k C).2.1

instance PicardGroupoid.monoidalCategory : MonoidalCategory (PicardGroupoid k C) :=
  (bundle k C).2.2

instance : IsCategoricalGroup (PicardGroupoid k C) :=
  inferInstanceAs (IsCategoricalGroup (ModuleGroupoid.invertible k C).FullSubcategory)

/-- The Picard group of a braided fusion category `C`: the equivalence classes of invertible
module categories over `C`, with the product `[M] [N] = [M ⊠_C N]`.

See more: egno-tensor-categories p.281 -/
def PicardGroup : GrpCat :=
  @GrpCat.of (Skeleton (PicardGroupoid k C)) (groupOfIsUnit IsCategoricalGroup.isUnit_skeleton)

end FurtherTheory

end
