/-
Tests for the Deligne tensor product of a family of linear categories.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Published3.TensorCat.DeligneFamily
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Tests for the Deligne tensor product of a family of linear categories

For two categories it is the Deligne tensor product of two linear categories, and for one category
it is this category.  The projections of two categories to one of them are not multilinear.
-/

noncomputable section

universe w v u

open CategoryTheory Limits TensorProduct

namespace Published3.DeligneFamily.Test

variable {k : Type w} [Field k]

section Place

variable {ι : Type*} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- The object at the place `i` is the given one. -/
def atPlaceEval (X : ∀ i, C i) (i : ι) : atPlace X i ⋙ Pi.eval C i ≅ 𝟭 _ :=
  eqToIso (by rw [atPlace, Functor.pi'_eval, dif_pos rfl]; rfl)

/-- The other objects are those of the family. -/
def atPlaceEvalOfNe (X : ∀ i, C i) {i j : ι} (h : i ≠ j) :
    atPlace X i ⋙ Pi.eval C j ≅ (Functor.const _).obj (X j) :=
  eqToIso (by rw [atPlace, Functor.pi'_eval, dif_neg h])

variable [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {P : Type u} [Category.{v} P]
  [Preadditive P] [Linear k P]

/-- A tensor product has the object `0`, as an abelian category. -/
theorem hasZeroObject {T : (∀ i, C i) ⥤ P} (h : IsTensorProduct k T) : HasZeroObject P := by
  obtain ⟨a, -⟩ := h.abelian
  infer_instance

/-- **Uniqueness.**  The values of the universal functor detect natural transformations. -/
theorem natTrans_ext {T : (∀ i, C i) ⥤ P} (h : IsTensorProduct k T) {L : Type u} [Category.{v} L]
    [Abelian L] [Linear k L] {G G' : P ⥤ L} (hG : TensorCat.IsRightExactLinear k G)
    (hG' : TensorCat.IsRightExactLinear k G') {θ θ' : G ⟶ G'}
    (hθ : ∀ X, θ.app (T.obj X) = θ'.app (T.obj X)) : θ = θ' := by
  have := h.isEquivalence L
  let X : ObjectProperty.FullSubcategory (C := P ⥤ L) (TensorCat.IsRightExactLinear k) := ⟨G, hG⟩
  let Y : ObjectProperty.FullSubcategory (C := P ⥤ L) (TensorCat.IsRightExactLinear k) := ⟨G', hG'⟩
  let a : X ⟶ Y := ObjectProperty.homMk θ
  let a' : X ⟶ Y := ObjectProperty.homMk θ'
  have h1 : (compFunctor k L h.isRightExactMultilinear).map a =
      (compFunctor k L h.isRightExactMultilinear).map a' :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext hθ))
  exact congrArg (·.hom) ((compFunctor k L h.isRightExactMultilinear).map_injective h1)

end Place

section Two

variable (C : Bool → Type u) [∀ i, Category.{v} (C i)]

/-- A family of two objects is a pair. -/
def pairs : C false × C true ≌ ∀ b, C b where
  functor := Functor.pi' (Bool.rec (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.snd _ _))
  inverse := (Pi.eval C false).prod' (Pi.eval C true)
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun _ => Pi.isoMk (Bool.rec (Iso.refl _) (Iso.refl _)))
    (fun _ => funext (Bool.rec ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  functor_unitIso_comp _ := funext (Bool.rec (Category.comp_id _) (Category.comp_id _))

variable (L : Type u) [Category.{v} L]

/-- The functors of a family of two objects are the functors of two variables. -/
def curried : ((∀ b, C b) ⥤ L) ≌ (C false ⥤ C true ⥤ L) :=
  (pairs C).symm.congrLeft.trans Functor.currying.symm

variable {C L} [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [Preadditive L] [Linear k L]

/-- **Two variables.**  For two variables the right exact multilinear functors are the right exact
bilinear ones. -/
theorem isRightExactMultilinear_iff (F : (∀ b, C b) ⥤ L) :
    IsRightExactMultilinear k F ↔
      TensorCat.IsRightExactBilinear k ((curried C L).functor.obj F) := by
  let e₀ (X : ∀ b, C b) : atPlace X false ⋙ F ≅ ((curried C L).functor.obj F).flip.obj (X true) :=
    Functor.isoWhiskerRight
      (NatIso.pi' (G := CategoryTheory.Prod.sectL _ (X true) ⋙ (pairs C).functor)
        (Bool.rec (atPlaceEval X false) (atPlaceEvalOfNe X Bool.false_ne_true))) F
  let e₁ (X : ∀ b, C b) : atPlace X true ⋙ F ≅ ((curried C L).functor.obj F).obj (X false) :=
    Functor.isoWhiskerRight
      (NatIso.pi' (G := CategoryTheory.Prod.sectR (X false) _ ⋙ (pairs C).functor)
        (Bool.rec (atPlaceEvalOfNe X Bool.false_ne_true.symm) (atPlaceEval X true))) F
  refine ⟨fun h => ⟨fun X => ?_, fun Y => ?_⟩, fun h X => Bool.rec ?_ ?_⟩
  · by_cases h1 : IsEmpty (C true)
    · exact TensorCat.isRightExactLinear_of_isEmpty _
    · obtain ⟨Y⟩ := not_isEmpty_iff.1 h1
      exact (h _ true).of_iso (e₁ ((pairs C).functor.obj (X, Y)))
  · by_cases h1 : IsEmpty (C false)
    · exact TensorCat.isRightExactLinear_of_isEmpty _
    · obtain ⟨X⟩ := not_isEmpty_iff.1 h1
      exact (h _ false).of_iso (e₀ ((pairs C).functor.obj (X, Y)))
  · exact (h.2 (X true)).of_iso (e₀ X).symm
  · exact (h.1 (X false)).of_iso (e₁ X).symm

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- **Two categories.**  The tensor product of a family of two categories is the Deligne tensor
product of two categories. -/
theorem isTensorProduct_iff (T : (∀ b, C b) ⥤ P) :
    IsTensorProduct k T ↔ TensorCat.IsDeligneTensorProduct k ((curried C P).functor.obj T) := by
  have key (hT : IsRightExactMultilinear k T) (L : Type u) [Category.{v} L] [Abelian L]
      [Linear k L] : (compFunctor k L hT).IsEquivalence ↔
        (TensorCat.postcompBilinear k L _
          ((isRightExactMultilinear_iff T).1 hT)).IsEquivalence := by
    have : (TensorCat.rightExactBilinear k (C false) (C true) L).IsClosedUnderIsomorphisms :=
      ⟨fun e h => h.of_iso e⟩
    let E := (curried C L).congrFullSubcategory (P := IsRightExactMultilinear k)
      (Q := TensorCat.rightExactBilinear k (C false) (C true) L)
      (funext fun F => propext (isRightExactMultilinear_iff F).symm)
    let e : compFunctor k L hT ⋙ E.functor ≅ TensorCat.postcompBilinear k L _
        ((isRightExactMultilinear_iff T).1 hT) := Iso.refl _
    have h1 : (compFunctor k L hT).IsEquivalence ↔ (compFunctor k L hT ⋙ E.functor).IsEquivalence :=
      ⟨fun _ => inferInstance, fun _ => Functor.isEquivalence_of_comp_right _ E.functor⟩
    exact h1.trans (Functor.isEquivalence_iff_of_iso e)
  exact ⟨fun h => ⟨(isRightExactMultilinear_iff T).1 h.1, h.2, fun L => (key h.1 L).1 (h.3 L)⟩,
    fun h => ⟨(isRightExactMultilinear_iff T).2 h.1, h.2, fun L => (key _ L).2 (h.3 L)⟩⟩

variable (k) in
/-- **Modules.**  The finitely generated modules over `A ⊗ B` are a tensor product of those over two
finite-dimensional algebras `A` and `B`. -/
theorem exists_isTensorProduct (A : Bool → Type v) [∀ b, Ring (A b)] [∀ b, Algebra k (A b)]
    [∀ b, Module.Finite k (A b)] :
    ∃ T : (∀ b, FGModuleCat.{v} (A b)) ⥤ FGModuleCat.{v} (A false ⊗[k] A true),
      IsTensorProduct k T :=
  have h := TensorCat.FiniteModules.isDeligneTensorProduct_tensorFunctor k (A false) (A true)
  let E := curried (fun b => FGModuleCat.{v} (A b)) (FGModuleCat.{v} (A false ⊗[k] A true))
  ⟨E.inverse.obj _, (isTensorProduct_iff _).2 (h.of_iso (E.counitIso.app _).symm)⟩

end Two

section One

variable (C : Unit → Type u) [∀ i, Category.{v} (C i)]

/-- A family of one object is an object. -/
def singles : C () ≌ ∀ i, C i where
  functor := Functor.pi' fun _ => 𝟭 _
  inverse := Pi.eval C ()
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

variable {C} [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]

/-- A functor of one variable is right exact multilinear when it is right exact linear. -/
theorem isRightExactMultilinear_eval_iff {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (G : C () ⥤ L) :
    IsRightExactMultilinear k (Pi.eval C () ⋙ G) ↔ TensorCat.IsRightExactLinear k G := by
  let e (X : ∀ i, C i) : atPlace X () ⋙ Pi.eval C () ⋙ G ≅ G :=
    Functor.isoWhiskerRight (atPlaceEval X ()) G
  refine ⟨fun h => ?_, fun h X _ => h.of_iso (e X).symm⟩
  by_cases h1 : IsEmpty (C ())
  · exact TensorCat.isRightExactLinear_of_isEmpty _
  · obtain ⟨X⟩ := not_isEmpty_iff.1 h1
    exact (h (fun _ => X) ()).of_iso (e fun _ => X)

/-- **One category.**  The tensor product of one abelian category is this category. -/
theorem isTensorProduct_eval
    (h : ∃ a : Abelian (C ()), a.toPreadditive = ‹∀ i, Preadditive (C i)› ()) :
    IsTensorProduct k (Pi.eval C ()) where
  isRightExactMultilinear :=
    (isRightExactMultilinear_eval_iff (𝟭 _)).2 TensorCat.isRightExactLinear_id
  abelian := h
  isEquivalence L _ _ _ := by
    have : ObjectProperty.IsClosedUnderIsomorphisms (C := (∀ i, C i) ⥤ L)
        (IsRightExactMultilinear k) :=
      ⟨fun e h X i => (h X i).of_iso (Functor.isoWhiskerLeft (atPlace X i) e)⟩
    let E := ((singles C).congrLeft (E := L)).congrFullSubcategory
      (P := TensorCat.IsRightExactLinear k) (Q := IsRightExactMultilinear k)
      (funext fun G => propext (isRightExactMultilinear_eval_iff G))
    exact E.isEquivalence_functor

end One

section Fails

variable (k)

/-- The space of dimension one is not `0`. -/
theorem not_isZero_field : ¬ IsZero (FGModuleCat.of k k) := fun h =>
  one_ne_zero (α := k) (congrArg (fun f : FGModuleCat.of k k ⟶ FGModuleCat.of k k => f.hom.hom 1)
    (h.eq_of_src (𝟙 _) 0))

/-- **Projections.**  The first of two vector spaces does not depend linearly on the second. -/
theorem not_isRightExactMultilinear_eval :
    ¬ IsRightExactMultilinear k (Pi.eval (fun _ : Bool => FGModuleCat.{w} k) false) := by
  intro h
  let X (_ : Bool) : FGModuleCat.{w} k := FGModuleCat.of k k
  obtain ⟨h1, -⟩ := (h X true).of_iso (atPlaceEvalOfNe X Bool.false_ne_true.symm)
  exact not_isZero_field k ((IsZero.iff_id_eq_zero _).2
    (((Functor.const (FGModuleCat.{w} k)).obj (X false)).map_zero (X true) (X true)))

/-- **No tensor product.**  A functor with the value `0` is not universal. -/
theorem not_isTensorProduct_of_isZero (T : (Unit → FGModuleCat.{w} k) ⥤ FGModuleCat.{w} k)
    (hT : ∀ X, IsZero (T.obj X)) : ¬ IsTensorProduct k T := by
  intro h
  have := h.isEquivalence (FGModuleCat.{w} k)
  let F : ObjectProperty.FullSubcategory (C := (Unit → FGModuleCat.{w} k) ⥤ FGModuleCat.{w} k)
      (IsRightExactMultilinear k) :=
    ⟨Pi.eval _ (), (isRightExactMultilinear_eval_iff (𝟭 _)).2 TensorCat.isRightExactLinear_id⟩
  let Φ := compFunctor k (FGModuleCat.{w} k) h.isRightExactMultilinear
  have e := (ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso F)
  obtain ⟨h1, -⟩ := (Φ.objPreimage F).property
  refine not_isZero_field k (IsZero.of_iso ?_ (e.app fun _ => FGModuleCat.of k k).symm)
  exact (Φ.objPreimage F).obj.map_isZero (hT _)

end Fails

end Published3.DeligneFamily.Test

end
