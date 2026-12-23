import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Copower
import Canon.PrTensor.Presentation.Proofs.Model.UnitVect

/-!
# Copowers of a coded category by vector spaces

A copower of a linear category by the code of vector spaces is a bifunctor `(V, X) ↦ V ⊙ X`
together with morphisms `X ⟶ V ⊙ X` for the elements of `V`, universal among families depending
linearly on the element. It is linear and cocontinuous in both variables, and it exists in every
category with small coproducts; in the code of vector spaces the tensor product from either side
is one.

## Main definitions

* `BraidedDualizability.TensModel.UnitVect.Copower`: a choice of copowers;
* `BraidedDualizability.TensModel.UnitVect.copower`,
  `BraidedDualizability.TensModel.UnitVect.rightCopower`: choices for every coded category, equal
  to the tensor product from the left and from the right on the code of vector spaces.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

universe u

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

variable (k C) in
/-- Copowers of the objects of a linear category by vector spaces. -/
structure Copower where
  /-- The bifunctor `(V, X) ↦ V ⊙ X`. -/
  act : (code k).Obj ⥤ C ⥤ C
  /-- The morphism into the copower given by an element. -/
  ι : ∀ (V : (code k).Obj) (X : C), Elem V →ₗ[k] (X ⟶ (act.obj V).obj X)
  /-- It is natural in the vector space. -/
  ι_left : ∀ {V W : (code k).Obj} (f : V ⟶ W) (X : C) (v : Elem V),
    ι V X v ≫ (act.map f).app X = ι W X (v ≫ f)
  /-- It is natural in the object. -/
  ι_right : ∀ (V : (code k).Obj) {X Y : C} (g : X ⟶ Y) (v : Elem V),
    ι V X v ≫ (act.obj V).map g = g ≫ ι V Y v
  /-- It is universal. -/
  bijective : ∀ (V : (code k).Obj) (X Z : C),
    Function.Bijective fun g : (act.obj V).obj X ⟶ Z ↦ Linear.rightComp k X g ∘ₗ ι V X

attribute [reassoc] Copower.ι_left Copower.ι_right

namespace Copower

variable (c : Copower k C)

/-- The copower of an object by a space. -/
abbrev obj (V : (code k).Obj) (X : C) : C :=
  (c.act.obj V).obj X

/-- The morphism out of a copower given by a linear family. -/
def desc {V : (code k).Obj} {X Z : C} (l : Elem V →ₗ[k] (X ⟶ Z)) : c.obj V X ⟶ Z :=
  ((c.bijective V X Z).2 l).choose

/-- The defining property of a morphism out of a copower. -/
@[reassoc (attr := simp)]
theorem ι_desc {V : (code k).Obj} {X Z : C} (l : Elem V →ₗ[k] (X ⟶ Z)) (v : Elem V) :
    c.ι V X v ≫ c.desc l = l v :=
  LinearMap.congr_fun ((c.bijective V X Z).2 l).choose_spec v

/-- Morphisms out of a copower are known on the members of its family. -/
theorem hom_ext {V : (code k).Obj} {X Z : C} {g g' : c.obj V X ⟶ Z}
    (h : ∀ v, c.ι V X v ≫ g = c.ι V X v ≫ g') : g = g' :=
  (c.bijective V X Z).1 (LinearMap.ext h)

/-- Copowers by a fixed space are additive. -/
instance (V : (code k).Obj) : (c.act.obj V).Additive where
  map_add := c.hom_ext fun v ↦ by simp [c.ι_right]

/-- Copowers by a fixed space are linear. -/
instance (V : (code k).Obj) : (c.act.obj V).Linear k where
  map_smul g r := c.hom_ext fun v ↦ by simp [c.ι_right]

/-- Copowers of a fixed object are additive. -/
instance (X : C) : (c.act.flip.obj X).Additive where
  map_add := c.hom_ext fun v ↦ by simp [c.ι_left]

/-- Copowers of a fixed object are linear. -/
instance (X : C) : (c.act.flip.obj X).Linear k where
  map_smul g r := c.hom_ext fun v ↦ by simp [c.ι_left]

/-- Copowers by a fixed space are linear and cocontinuous. -/
theorem cocontinuous_left (V : (code k).Obj) : IsCocontinuousLinear k (c.act.obj V) := by
  refine ⟨inferInstance, inferInstance, ⟨fun {J _} ↦ ⟨fun {K} ↦ ⟨fun {t} ht ↦ ⟨?_⟩⟩⟩⟩⟩
  refine
    { desc := fun s ↦ c.desc (Z := s.pt)
        { toFun := fun v ↦ ht.desc ⟨s.pt,
            { app := fun j ↦ c.ι V (K.obj j) v ≫ s.ι.app j
              naturality := fun j j' f ↦ by
                have := c.ι V (K.obj j) v ≫= s.w f
                refine ((c.ι_right_assoc V (K.map f) v (s.ι.app j')).symm.trans this).trans ?_
                simp }⟩
          map_add' := fun v v' ↦ ht.hom_ext fun j ↦ by
            simp [Preadditive.add_comp]
          map_smul' := fun r v ↦ ht.hom_ext fun j ↦ by
            simp [Linear.smul_comp] }
      fac := fun s j ↦ c.hom_ext fun v ↦ ?_
      uniq := fun s f hf ↦ c.hom_ext fun v ↦ ht.hom_ext fun j ↦ ?_ }
  · change c.ι V (K.obj j) v ≫ (c.act.obj V).map (t.ι.app j) ≫ c.desc _ = _
    rw [c.ι_right_assoc, ι_desc]
    exact ht.fac _ j
  · refine Eq.trans ?_ (congrArg (t.ι.app j ≫ ·) (c.ι_desc _ v).symm)
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [ht.fac]
    exact ((c.ι_right_assoc V (t.ι.app j) v f).symm).trans
      (congrArg (c.ι V (K.obj j) v ≫ ·) (hf j))

end Copower

namespace Copower

/-- Copowers from a choice of universal families. -/
def ofFamily (obj : (code k).Obj → C → C) (ι : ∀ V X, Elem V →ₗ[k] (X ⟶ obj V X))
    (h : ∀ V X Z, Function.Bijective fun g : obj V X ⟶ Z ↦ Linear.rightComp k X g ∘ₗ ι V X) :
    Copower k C where
  act :=
    { obj := fun V ↦
        { obj := obj V
          map := fun {X Y} g ↦
            ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose
          map_id := fun X ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ (𝟙 X) ∘ₗ ι V X)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e ⊢
            rw [e]; simp)
          map_comp := fun {X Y Z} f g ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ (f ≫ g) ∘ₗ ι V Z)).choose_spec v
            have e₁ := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ f ∘ₗ ι V Y)).choose_spec v
            have e₂ := LinearMap.congr_fun
              ((h V Y _).2 (Linear.leftComp k _ g ∘ₗ ι V Z)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e e₁ e₂ ⊢
            rw [e, reassoc_of% e₁, e₂, Category.assoc]) }
      map := fun {V W} f ↦
        { app := fun X ↦ ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose
          naturality := fun X Y g ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose_spec v
            have e' := LinearMap.congr_fun
              ((h W X _).2 (Linear.leftComp k _ g ∘ₗ ι W Y)).choose_spec (v ≫ f)
            have e₁ := LinearMap.congr_fun
              ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose_spec v
            have e₂ := LinearMap.congr_fun
              ((h V Y _).2 (ι W Y ∘ₗ Linear.rightComp k _ f)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e e' e₁ e₂ ⊢
            rw [reassoc_of% e, e₂, reassoc_of% e₁, e']) }
      map_id := fun V ↦ by
        refine NatTrans.ext (funext fun X ↦ (h V X _).1 (LinearMap.ext fun v ↦ ?_))
        have e := LinearMap.congr_fun
          ((h V X _).2 (ι V X ∘ₗ Linear.rightComp k _ (𝟙 V))).choose_spec v
        simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.comp_id] at e ⊢
        rw [e]
        exact (Category.comp_id _).symm
      map_comp := fun {U V W} f g ↦ by
        refine NatTrans.ext (funext fun X ↦ (h U X _).1 (LinearMap.ext fun v ↦ ?_))
        have e := LinearMap.congr_fun
          ((h U X _).2 (ι W X ∘ₗ Linear.rightComp k _ (f ≫ g))).choose_spec v
        have e₁ := LinearMap.congr_fun
          ((h U X _).2 (ι V X ∘ₗ Linear.rightComp k _ f)).choose_spec v
        have e₂ := LinearMap.congr_fun
          ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ g)).choose_spec (v ≫ f)
        simp only [LinearMap.comp_apply, Linear.rightComp_apply, NatTrans.comp_app] at e e₁ e₂ ⊢
        rw [e, reassoc_of% e₁, e₂, Category.assoc] }
  ι := ι
  ι_left {V W} f X v :=
    LinearMap.congr_fun ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose_spec v
  ι_right V {X Y} g v :=
    LinearMap.congr_fun ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose_spec v
  bijective := h

/-- Every category with small coproducts has copowers by vector spaces. -/
theorem exists_copower [IsLocallyPresentable.{u} C] : Nonempty (Copower k C) := by
  have : HasColimitsOfSize.{u, u} C := hasColimitsOfSize_of_isLocallyPresentable C
  refine ⟨ofFamily (fun V X ↦ Canon.Copower.obj ((decode k).obj V) X)
    (fun V X ↦ Canon.Copower.ι _ X ∘ₗ (elemEquiv V).toLinearMap)
    fun V X Z ↦ ⟨fun g g' e ↦ Canon.Copower.hom_ext fun x ↦ ?_, fun l ↦ ?_⟩⟩
  · simpa using LinearMap.congr_fun e ((elemEquiv V).symm x)
  · exact ⟨Canon.Copower.desc (l ∘ₗ (elemEquiv V).symm.toLinearMap),
      LinearMap.ext fun v ↦ by simp⟩

variable [IsLocallyPresentable.{u} C]

omit [IsLocallyPresentable.{u} C] in
/-- Every copower by a space is the copower by the space that it decodes to. -/
def standardIso [HasCoproducts.{u} C] (c : Copower k C) (V : (code k).Obj) (X : C) :
    Canon.Copower.obj ((decode k).obj V) X ≅ c.obj V X where
  hom := Canon.Copower.desc (c.ι V X ∘ₗ (elemEquiv V).symm.toLinearMap)
  inv := c.desc (Canon.Copower.ι _ X ∘ₗ (elemEquiv V).toLinearMap)
  hom_inv_id := Canon.Copower.hom_ext fun x ↦ by
    simp [LinearEquiv.apply_symm_apply]
  inv_hom_id := c.hom_ext fun v ↦ by simp

omit [IsLocallyPresentable.{u} C] in
/-- The comparison with the copower by the decoded space on the members of the family. -/
@[reassoc]
theorem ι_standardIso_hom [HasCoproducts.{u} C] (c : Copower k C) (V : (code k).Obj) (X : C)
    (v : Elem V) :
    Canon.Copower.ι _ X (elemEquiv V v) ≫ (c.standardIso V X).hom = c.ι V X v := by
  simp [standardIso]

/-- Copowers of a fixed object are linear and cocontinuous. -/
theorem cocontinuous_right (c : Copower k C) (X : C) :
    IsCocontinuousLinear k (c.act.flip.obj X) := by
  have : HasColimitsOfSize.{u, u} C := hasColimitsOfSize_of_isLocallyPresentable C
  refine ⟨inferInstance, inferInstance, ?_⟩
  let := Canon.Copower.leftAction k C
  have := (Canon.Copower.isCocontinuousLinear_mapLeft (k := k) X).preservesColimits
  let G : (code k).Obj ⥤ C :=
    decode k ⋙ MonoidalLeftAction.actionRight (ModuleCat.{u} k) X
  let e : G ≅ c.act.flip.obj X := NatIso.ofComponents (fun V ↦ c.standardIso V X)
    fun {V W} f ↦ Canon.Copower.hom_ext fun x ↦ by
      obtain ⟨v, rfl⟩ := (elemEquiv V).surjective x
      change Canon.Copower.ι _ X _ ≫ Canon.Copower.mapLeft ((decode k).map f) X ≫
          (c.standardIso W X).hom =
        Canon.Copower.ι _ X _ ≫ (c.standardIso V X).hom ≫ (c.act.map f).app X
      rw [Canon.Copower.ι_mapLeft_assoc, ← elemEquiv_comp, ι_standardIso_hom,
        ι_standardIso_hom_assoc, c.ι_left]
  exact preservesColimits_of_natIso e

end Copower

/-- An element into a tensor product from the left. -/
def leftElem (V X : (code k).Obj) : Elem V →ₗ[k] (X ⟶ V ⊗ X) where
  toFun v := (λ_ X).inv ≫ v ▷ X
  map_add' v v' := by simp [MonoidalPreadditive.add_whiskerRight]
  map_smul' r v := by simp [MonoidalLinear.smul_whiskerRight]

/-- An element into a tensor product from the right. -/
def rightElem (V X : (code k).Obj) : Elem V →ₗ[k] (X ⟶ X ⊗ V) where
  toFun v := (ρ_ X).inv ≫ X ◁ v
  map_add' v v' := by simp [MonoidalPreadditive.whiskerLeft_add]
  map_smul' r v := by simp [MonoidalLinear.whiskerLeft_smul]

/-- An element put in from the left, on an element. -/
@[simp]
theorem comp_leftElem {V X : (code k).Obj} (v : Elem V) (x : Elem X) :
    x ≫ leftElem V X v = pair v x := by
  change x ≫ (λ_ X).inv ≫ v ▷ X = (λ_ (𝟙_ _)).inv ≫ (v ⊗ₘ x)
  rw [tensorHom_def', ← Category.assoc x, MonoidalCategory.leftUnitor_inv_naturality,
    Category.assoc]

/-- An element put in from the right, on an element. -/
@[simp]
theorem comp_rightElem {V X : (code k).Obj} (v : Elem V) (x : Elem X) :
    x ≫ rightElem V X v = pair x v := by
  change x ≫ (ρ_ X).inv ≫ X ◁ v = (λ_ (𝟙_ _)).inv ≫ (x ⊗ₘ v)
  rw [tensorHom_def, ← Category.assoc x, MonoidalCategory.rightUnitor_inv_naturality,
    Category.assoc, unitors_inv_equal]

/-- An element put in from the left, on an element, with a further morphism. -/
@[simp]
theorem comp_leftElem_assoc {V X Z : (code k).Obj} (v : Elem V) (x : Elem X) (g : V ⊗ X ⟶ Z) :
    x ≫ leftElem V X v ≫ g = pair v x ≫ g := by
  rw [← Category.assoc, comp_leftElem]

/-- An element put in from the right, on an element, with a further morphism. -/
@[simp]
theorem comp_rightElem_assoc {V X Z : (code k).Obj} (v : Elem V) (x : Elem X) (g : X ⊗ V ⟶ Z) :
    x ≫ rightElem V X v ≫ g = pair x v ≫ g := by
  rw [← Category.assoc, comp_rightElem]

/-- The tensor product from the left as copower. -/
def tensorCopower : Copower k (code k).Obj where
  act := curriedTensor _
  ι := leftElem
  ι_left f X v := hom_ext fun x ↦ by
    rw [comp_leftElem, comp_leftElem_assoc]
    exact pair_whiskerRight v x f
  ι_right V X Y g v := hom_ext fun x ↦ by
    rw [comp_leftElem_assoc, ← Category.assoc, comp_leftElem]
    exact pair_whiskerLeft v x g
  bijective V X Z := by
    refine ⟨fun g g' e ↦ tensor_hom_ext fun v x ↦ ?_, fun l ↦ ?_⟩
    · simpa using congrArg (x ≫ ·) (LinearMap.congr_fun e v)
    · let e := LinearEquiv.ofBijective _ (bijective_pair V X)
      let b : Elem V →ₗ[k] Elem X →ₗ[k] Elem Z :=
        LinearMap.mk₂ k (fun v x ↦ x ≫ l v) (fun v v' x ↦ by simp) (fun r v x ↦ by simp)
          (fun v x x' ↦ by simp) (fun r v x ↦ by simp)
      refine ⟨(UnitVect.homEquiv (V ⊗ X) Z).symm (TensorProduct.lift b ∘ₗ e.symm.toLinearMap),
        LinearMap.ext fun v ↦ hom_ext fun x ↦ ?_⟩
      change x ≫ leftElem V X v ≫ _ = x ≫ l v
      rw [comp_leftElem_assoc, comp_homEquiv_symm, ← pair_eq]
      change TensorProduct.lift b (e.symm (e (v ⊗ₜ x))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl

/-- The tensor product from the right as copower. -/
def tensorRightCopower : Copower k (code k).Obj where
  act := (curriedTensor _).flip
  ι := rightElem
  ι_left f X v := hom_ext fun x ↦ by
    rw [comp_rightElem, comp_rightElem_assoc]
    exact pair_whiskerLeft x v f
  ι_right V X Y g v := hom_ext fun x ↦ by
    rw [comp_rightElem_assoc, ← Category.assoc, comp_rightElem]
    exact pair_whiskerRight x v g
  bijective V X Z := by
    refine ⟨fun g g' e ↦ tensor_hom_ext fun x v ↦ ?_, fun l ↦ ?_⟩
    · simpa using congrArg (x ≫ ·) (LinearMap.congr_fun e v)
    · refine ⟨(β_ X V).hom ≫ tensorCopower.desc l, LinearMap.ext fun v ↦ hom_ext fun x ↦ ?_⟩
      let g : V ⊗ X ⟶ Z := tensorCopower.desc l
      change x ≫ rightElem V X v ≫ (β_ X V).hom ≫ g = x ≫ l v
      rw [comp_rightElem_assoc, ← Category.assoc, pair_braiding, ← comp_leftElem_assoc]
      exact congrArg (x ≫ ·) (tensorCopower.ι_desc l v)

open scoped Classical in
/-- A choice of copowers for a coded category, the tensor product from the left on the code of
vector spaces. -/
def copower (A : PrCode k) : Copower k A.Obj :=
  if h : A = code k then h ▸ tensorCopower else Copower.exists_copower.some

open scoped Classical in
/-- A second choice of copowers for a coded category, the tensor product from the right on the
code of vector spaces. -/
def rightCopower (A : PrCode k) : Copower k A.Obj :=
  if h : A = code k then h ▸ tensorRightCopower else Copower.exists_copower.some

/-- The chosen copower of the code of vector spaces is the tensor product from the left. -/
theorem copower_code : copower (code k) = tensorCopower := by
  simp [copower]

/-- The second copower of the code of vector spaces is the tensor product from the right. -/
theorem rightCopower_code : rightCopower (code k) = tensorRightCopower := by
  simp [rightCopower]

end BraidedDualizability.TensModel.UnitVect

end
