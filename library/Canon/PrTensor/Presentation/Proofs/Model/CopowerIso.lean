import Canon.PrTensor.Presentation.Proofs.Model.Copower
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Comparisons of copowers

Any two copowers by the same space agree, a copower by a tensor product is an iterated one, and a
bilinear bifunctor carries two copowers to a copower by the tensor product. Each comparison is the
one respecting the universal families, so equations between composites of comparisons are checked
on those families; `BraidedDualizability.TensModel.IsSpanningFamily` is the notion used to cancel
them under bifunctors, which preserve it when they are cocontinuous in each variable.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u v₁ u₁ v₂ u₂

/-- A family of morphisms into an object spans it if morphisms out of the object are known on the
members of the family. -/
def IsSpanningFamily {C : Type u₁} [Category.{v₁} C] {I : Type*} {X Z : C}
    (j : I → (X ⟶ Z)) : Prop :=
  ∀ ⦃Y : C⦄ ⦃g g' : Z ⟶ Y⦄, (∀ i, j i ≫ g = j i ≫ g') → g = g'

namespace IsSpanningFamily

variable {C : Type u₁} [Category.{v₁} C]

/-- Morphisms out of a spanned object are known on the family. -/
theorem hom_ext {I : Type*} {X Z Y : C} {j : I → (X ⟶ Z)} (hj : IsSpanningFamily j) {g g' : Z ⟶ Y}
    (h : ∀ i, j i ≫ g = j i ≫ g') : g = g' :=
  hj h

/-- An identity spans. -/
theorem id (X : C) : IsSpanningFamily fun _ : Unit ↦ 𝟙 X :=
  fun _ g g' h ↦ by simpa using h ()

/-- A small spanning family is carried to one by a functor preserving small colimits. -/
theorem map [HasColimitsOfSize.{v₁, v₁} C] {D : Type u₂} [Category.{v₁} D] (G : C ⥤ D)
    [PreservesColimitsOfSize.{v₁, v₁} G] {I : Type*} [Small.{v₁} I] {X Z : C} {j : I → (X ⟶ Z)}
    (hj : IsSpanningFamily j) : IsSpanningFamily fun i ↦ G.map (j i) := by
  intro Y g g' h
  let p : (∐ fun _ : Shrink.{v₁} I ↦ X) ⟶ Z := Sigma.desc fun i ↦ j ((equivShrink I).symm i)
  have : Epi p := ⟨fun a b e ↦ hj fun i ↦ by
    have := Sigma.ι (fun _ : Shrink.{v₁} I ↦ X) (equivShrink I i) ≫= e
    simpa [p] using this⟩
  have : G.PreservesEpimorphisms := preservesEpimorphisms_of_preservesColimitsOfShape G
  refine (cancel_epi (G.map p)).1
    ((isColimitCofanMkObjOfIsColimit G _ _ (coproductIsCoproduct fun _ : Shrink.{v₁} I ↦ X)).hom_ext
      fun ⟨i⟩ ↦ ?_)
  simp only [Cofan.mk_ι_app, ← Functor.map_comp_assoc]
  simpa [p] using h ((equivShrink I).symm i)

/-- Composites of members of two spanning families span. -/
theorem comp {I J : Type*} {X Y Z : C}
    {j : I → (X ⟶ Y)} (hj : IsSpanningFamily j) {l : J → (Y ⟶ Z)} (hl : IsSpanningFamily l) :
    IsSpanningFamily fun i : I × J ↦ j i.1 ≫ l i.2 :=
  fun _ g g' h ↦ hl fun s ↦ hj fun t ↦ by simpa using h (t, s)

/-- A family corresponding to a spanning one under an isomorphism spans. -/
theorem of_iso {I : Type*} {X Z Z' : C} {j : I → (X ⟶ Z)} (e : Z ≅ Z')
    (h : IsSpanningFamily fun i ↦ j i ≫ e.hom) : IsSpanningFamily j :=
  fun _ g g' hg ↦ (cancel_epi e.inv).1 (h fun i ↦ by simpa using hg i)

end IsSpanningFamily

/-- A bifunctor cocontinuous in each variable preserves small spanning families. -/
theorem IsSpanningFamily.bimap {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [IsLocallyPresentable.{u} C]
    {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [IsLocallyPresentable.{u} D]
    {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
    (Φ : C ⥤ D ⥤ E) (hl : ∀ X, IsCocontinuousLinear k (Φ.obj X))
    (hr : ∀ Y, IsCocontinuousLinear k (Φ.flip.obj Y))
    {I J : Type*} [Small.{u} I] [Small.{u} J] {X Z : C} {j : I → (X ⟶ Z)} (hj : IsSpanningFamily j)
    {Y W : D} {l : J → (Y ⟶ W)} (hl' : IsSpanningFamily l) :
    IsSpanningFamily fun i : I × J ↦ TensModel.bimap Φ (j i.1) (l i.2) := by
  have : HasColimitsOfSize.{u, u} C := hasColimitsOfSize_of_isLocallyPresentable C
  have : HasColimitsOfSize.{u, u} D := hasColimitsOfSize_of_isLocallyPresentable D
  have := (hr Y).preservesColimits
  have := (hl Z).preservesColimits
  exact (hj.map (Φ.flip.obj Y)).comp (hl'.map (Φ.obj Z))

namespace UnitVect.Copower

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]

/-- The family of a copower spans it. -/
theorem isSpanning (c : Copower k C) (V : (code k).Obj) (X : C) :
    IsSpanningFamily fun v : Elem V ↦ c.ι V X v :=
  fun _ _ _ h ↦ c.hom_ext h

/-- A cocontinuous linear functor carries the family of a copower to a universal one. -/
theorem bijective_map (c : Copower k C) {G : C ⥤ D} (hG : IsCocontinuousLinear k G)
    (V : (code k).Obj) (X : C) (Z : D) :
    Function.Bijective fun g : G.obj (c.obj V X) ⟶ Z ↦
      haveI := hG.additive
      haveI := hG.linear
      Linear.rightComp k (G.obj X) g ∘ₗ G.mapLinearMap k ∘ₗ c.ι V X := by
  have := hG.additive
  have := hG.linear
  have := hG.preservesColimits
  let b := Module.Basis.ofVectorSpace k (Elem V)
  have hc : IsColimit (Cofan.mk (c.obj V X) fun i ↦ c.ι V X (b i)) :=
    Cofan.IsColimit.mk _ (fun s ↦ c.desc (b.constr k fun i ↦ s.inj i))
      (fun s i ↦ by simp [cofan_mk_inj])
      fun s m hm ↦ c.hom_ext fun v ↦ LinearMap.congr_fun
        (b.ext (f₁ := Linear.rightComp k X m ∘ₗ c.ι V X) (f₂ := Linear.rightComp k X _ ∘ₗ c.ι V X)
          fun i ↦ by simpa [cofan_mk_inj] using hm i) v
  have hG' := isColimitCofanMkObjOfIsColimit G _ _ hc
  refine ⟨fun g g' e ↦ hG'.hom_ext fun ⟨i⟩ ↦ LinearMap.congr_fun e (b i), fun l ↦ ?_⟩
  refine ⟨hG'.desc (Cofan.mk Z fun i ↦ l (b i)), b.ext fun i ↦ ?_⟩
  exact hG'.fac (Cofan.mk Z fun i ↦ l (b i)) ⟨i⟩

/-- The morphism out of a copower by a tensor product given by a bilinear family. -/
def desc₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    (l : Elem V →ₗ[k] Elem W →ₗ[k] (X ⟶ Z)) : c.obj (V ⊗ W) X ⟶ Z :=
  c.desc (TensorProduct.lift l ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_pair V W)).symm.toLinearMap)

/-- The defining property of a morphism given by a bilinear family. -/
@[reassoc (attr := simp)]
theorem ι_pair_desc₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    (l : Elem V →ₗ[k] Elem W →ₗ[k] (X ⟶ Z)) (v : Elem V) (w : Elem W) :
    c.ι (V ⊗ W) X (pair v w) ≫ c.desc₂ l = l v w := by
  rw [desc₂, ι_desc, LinearMap.comp_apply]
  change TensorProduct.lift l ((LinearEquiv.ofBijective _ (bijective_pair V W)).symm
    (LinearEquiv.ofBijective _ (bijective_pair V W) (v ⊗ₜ w))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]

/-- Morphisms out of a copower by a tensor product are known on products of elements. -/
theorem hom_ext₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    {g g' : c.obj (V ⊗ W) X ⟶ Z}
    (h : ∀ (v : Elem V) (w : Elem W),
      c.ι (V ⊗ W) X (pair v w) ≫ g = c.ι (V ⊗ W) X (pair v w) ≫ g') : g = g' := by
  refine c.hom_ext fun u ↦ ?_
  obtain ⟨t, rfl⟩ := (bijective_pair V W).2 u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x y => exact h x y

/-- Morphisms out of a copower by the unit are known on its identity. -/
theorem hom_ext_unit (c : Copower k C) {X Z : C} {g g' : c.obj (𝟙_ (code k).Obj) X ⟶ Z}
    (h : c.ι _ X (𝟙 _) ≫ g = c.ι _ X (𝟙 _) ≫ g') : g = g' := by
  refine c.hom_ext fun v ↦ ?_
  obtain ⟨r, rfl⟩ := bijective_smul_id.2 v
  simp [h]

/-- A member of the family followed by a map of both arguments. -/
@[reassoc (attr := simp)]
theorem ι_bimap (c : Copower k C) {V W : (code k).Obj} {X Y : C} (f : V ⟶ W) (g : X ⟶ Y)
    (v : Elem V) : c.ι V X v ≫ TensModel.bimap c.act f g = g ≫ c.ι W Y (v ≫ f) := by
  rw [TensModel.bimap, c.ι_left_assoc, c.ι_right]

/-- A member of the family followed by a map of both arguments, in the other order. -/
@[simp]
theorem ι_bimap_flip (c : Copower k C) {V W : (code k).Obj} {X Y : C} (f : V ⟶ W) (g : X ⟶ Y)
    (v : Elem V) : c.ι V X v ≫ TensModel.bimap c.act.flip g f = g ≫ c.ι W Y (v ≫ f) := by
  change c.ι V X v ≫ (c.act.obj V).map g ≫ (c.act.map f).app Y = _
  rw [c.ι_right_assoc, c.ι_left]

/-- The copower by the unit is the object itself. -/
def unitIso (c : Copower k C) (X : C) : c.obj (𝟙_ (code k).Obj) X ≅ X where
  hom := c.desc (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X) ∘ₗ
    (unitScalar k (code k).Obj bijective_smul_id).toLinearMap)
  inv := c.ι _ X (𝟙 _)
  hom_inv_id := c.hom_ext fun v ↦ by
    conv_rhs => rw [← unitScalar_smul_id bijective_smul_id v]
    simp
  inv_hom_id := by
    obtain h : unitScalar k (code k).Obj bijective_smul_id (𝟙 _) = 1 :=
      bijective_smul_id.1 ((unitScalar_smul_id bijective_smul_id _).trans (one_smul k _).symm)
    simp [h]

/-- The copower by the unit on the identity element. -/
@[reassoc (attr := simp)]
theorem ι_unitIso_hom (c : Copower k C) (X : C) :
    c.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ (c.unitIso X).hom = 𝟙 X :=
  (c.unitIso X).inv_hom_id

/-- Any two copowers by a space agree. -/
def compareIso (c d : Copower k C) (V : (code k).Obj) (X : C) : c.obj V X ≅ d.obj V X where
  hom := c.desc (d.ι V X)
  inv := d.desc (c.ι V X)
  hom_inv_id := c.hom_ext fun v ↦ by simp
  inv_hom_id := d.hom_ext fun v ↦ by simp

/-- The comparison on a member of the family. -/
@[reassoc (attr := simp)]
theorem ι_compareIso_hom (c d : Copower k C) (V : (code k).Obj) (X : C) (v : Elem V) :
    c.ι V X v ≫ (c.compareIso d V X).hom = d.ι V X v :=
  c.ι_desc _ v

/-- A copower by a tensor product is an iterated copower. -/
def assocIso (c d e : Copower k C) (V W : (code k).Obj) (X : C) :
    c.obj (V ⊗ W) X ≅ d.obj V (e.obj W X) where
  hom := c.desc₂ (LinearMap.mk₂ k (fun v w ↦ e.ι W X w ≫ d.ι V _ v)
    (fun v v' w ↦ by simp) (fun r v w ↦ by simp) (fun v w w' ↦ by simp) (fun r v w ↦ by simp))
  inv := d.desc
    { toFun := fun v ↦ e.desc
        { toFun := fun w ↦ c.ι (V ⊗ W) X (pair v w)
          map_add' := fun w w' ↦ by simp
          map_smul' := fun r w ↦ by simp }
      map_add' := fun v v' ↦ e.hom_ext fun w ↦ by simp
      map_smul' := fun r v ↦ e.hom_ext fun w ↦ by simp }
  hom_inv_id := c.hom_ext₂ fun v w ↦ by simp
  inv_hom_id := d.hom_ext fun v ↦ by
    refine e.hom_ext fun w ↦ ?_
    simp

/-- The associator of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_assocIso_hom (c d e : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    c.ι (V ⊗ W) X (pair v w) ≫ (assocIso c d e V W X).hom = e.ι W X w ≫ d.ι V _ v := by
  simp [assocIso]

/-- An iterated copower is a copower by the tensor product in the opposite order. -/
def revAssocIso (c d e : Copower k C) (V W : (code k).Obj) (X : C) :
    d.obj W (e.obj V X) ≅ c.obj (V ⊗ W) X :=
  (assocIso c d e W V X).symm ≪≫ (c.act.mapIso (β_ W V)).app X

/-- The reversing associator of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_revAssocIso_hom (c d e : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    e.ι V X v ≫ d.ι W _ w ≫ (revAssocIso c d e V W X).hom = c.ι (V ⊗ W) X (pair v w) := by
  rw [← ι_assocIso_hom_assoc c d e]
  simp [revAssocIso, c.ι_left]

/-- Two iterated copowers commute. -/
def commIso (c d e f : Copower k C) (V W : (code k).Obj) (X : C) :
    d.obj W (e.obj V X) ≅ c.obj V (f.obj W X) :=
  revAssocIso c d e V W X ≪≫ assocIso c c f V W X

/-- The commutation of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_commIso_hom (c d e f : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    e.ι V X v ≫ d.ι W _ w ≫ (commIso c d e f V W X).hom = f.ι W X w ≫ c.ι V _ v := by
  simp [commIso]

section Pair

variable (Φ : C ⥤ D ⥤ E) (hl : ∀ X, IsCocontinuousLinear k (Φ.obj X))
  (hr : ∀ Y, IsCocontinuousLinear k (Φ.flip.obj Y))

include hl hr in
/-- A linear bifunctor maps the members of two copowers bilinearly. -/
theorem bimap_bilinear (c : Copower k C) (d : Copower k D) (V W : (code k).Obj) (X : C) (Y : D) :
    ∃ l : Elem V →ₗ[k] Elem W →ₗ[k] ((Φ.obj X).obj Y ⟶ (Φ.obj (c.obj V X)).obj (d.obj W Y)),
      ∀ v w, l v w = TensModel.bimap Φ (c.ι V X v) (d.ι W Y w) := by
  have := (hl (c.obj V X)).additive
  have := (hl (c.obj V X)).linear
  have := (hr Y).additive
  have := (hr Y).linear
  refine ⟨LinearMap.mk₂ k (fun v w ↦ TensModel.bimap Φ (c.ι V X v) (d.ι W Y w))
    (fun v v' w ↦ ?_) (fun r v w ↦ ?_) (fun v w w' ↦ ?_) (fun r v w ↦ ?_), fun v w ↦ rfl⟩
  · change (Φ.flip.obj Y).map _ ≫ _ = (Φ.flip.obj Y).map _ ≫ _ + (Φ.flip.obj Y).map _ ≫ _
    rw [map_add, Functor.map_add, Preadditive.add_comp]
  · change (Φ.flip.obj Y).map _ ≫ _ = r • ((Φ.flip.obj Y).map _ ≫ _)
    rw [map_smul, Functor.map_smul, Linear.smul_comp]
  · simp [TensModel.bimap, Functor.map_add]
  · simp [TensModel.bimap, Functor.map_smul]

variable (c : Copower k C) (d : Copower k D) (e : Copower k E)

include hl hr in
/-- A linear family on the members of two copowers comes from a morphism out of the value. -/
theorem exists_bimap_ι (V W : (code k).Obj) (X : C) (Y : D) {Z : E}
    (l : Elem V →ₗ[k] Elem W →ₗ[k] ((Φ.obj X).obj Y ⟶ Z)) :
    ∃ g : (Φ.obj (c.obj V X)).obj (d.obj W Y) ⟶ Z,
      ∀ v w, TensModel.bimap Φ (c.ι V X v) (d.ι W Y w) ≫ g = l v w := by
  have := (hl X).additive
  have := (hl X).linear
  have := (hr (d.obj W Y)).additive
  have := (hr (d.obj W Y)).linear
  let β : ((Φ.obj X).obj (d.obj W Y) ⟶ Z) ≃ₗ[k] (Elem W →ₗ[k] ((Φ.obj X).obj Y ⟶ Z)) :=
    LinearEquiv.ofBijective
      { toFun := fun g ↦ Linear.rightComp k _ g ∘ₗ (Φ.obj X).mapLinearMap k ∘ₗ d.ι W Y
        map_add' := fun g g' ↦ LinearMap.ext fun w ↦ by simp
        map_smul' := fun r g ↦ LinearMap.ext fun w ↦ by simp }
      (d.bijective_map (hl X) W Y Z)
  obtain ⟨g, hg⟩ := (c.bijective_map (hr (d.obj W Y)) V X Z).2 (β.symm.toLinearMap ∘ₗ l)
  refine ⟨g, fun v w ↦ ?_⟩
  have h : TensModel.bimap Φ (c.ι V X v) (d.ι W Y w) =
      (Φ.obj X).map (d.ι W Y w) ≫ (Φ.map (c.ι V X v)).app (d.obj W Y) :=
    ((Φ.map (c.ι V X v)).naturality (d.ι W Y w)).symm
  rw [h, Category.assoc]
  refine (congrArg ((Φ.obj X).map (d.ι W Y w) ≫ ·) (LinearMap.congr_fun hg v)).trans ?_
  exact LinearMap.congr_fun (β.apply_symm_apply (l v)) w

variable [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D]

/-- A linear bifunctor carries two copowers to the copower by the tensor product. -/
def pairIso (V W : (code k).Obj) (X : C) (Y : D) :
    (Φ.obj (c.obj V X)).obj (d.obj W Y) ≅ e.obj (V ⊗ W) ((Φ.obj X).obj Y) where
  hom := (exists_bimap_ι Φ hl hr c d V W X Y
    ((TensorProduct.mk k (Elem V) (Elem W)).compr₂
      (e.ι (V ⊗ W) ((Φ.obj X).obj Y) ∘ₗ sectionProduct (k := k) V W))).choose
  inv := e.desc₂ (bimap_bilinear Φ hl hr c d V W X Y).choose
  hom_inv_id := ((c.isSpanning V X).bimap Φ hl hr (d.isSpanning W Y)).hom_ext fun i ↦ by
    rw [← Category.assoc, (exists_bimap_ι Φ hl hr c d V W X Y _).choose_spec, Category.comp_id]
    refine (ι_pair_desc₂ e _ i.1 i.2).trans ?_
    exact (bimap_bilinear Φ hl hr c d V W X Y).choose_spec _ _
  inv_hom_id := e.hom_ext₂ fun v w ↦ by
    rw [ι_pair_desc₂_assoc, (bimap_bilinear Φ hl hr c d V W X Y).choose_spec,
      (exists_bimap_ι Φ hl hr c d V W X Y _).choose_spec, Category.comp_id]
    rfl

/-- The comparison for a bifunctor on the families. -/
@[simp]
theorem bimap_ι_pairIso_hom {V W : (code k).Obj} {X : C} {Y : D} (v : Elem V) (w : Elem W) :
    TensModel.bimap Φ (c.ι V X v) (d.ι W Y w) ≫ (pairIso Φ hl hr c d e V W X Y).hom =
      e.ι (V ⊗ W) _ (pair v w) :=
  (exists_bimap_ι Φ hl hr c d V W X Y _).choose_spec v w

end Pair

end UnitVect.Copower

end BraidedDualizability.TensModel

end
