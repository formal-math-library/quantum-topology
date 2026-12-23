import Canon.PrTensor.Presentation.Proofs.Model.LevelCoherence
import Canon.PrTensor.Presentation.Proofs.Model.UnitIcon

/-!
# Comparisons of products with an empty colour

Over an empty colour whose unit cell generates freely, a comparison of the unit cells extends in
exactly one way to a comparison of the products having that colour as a factor. The extension
respects associativity in whichever place the empty colour stands.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k]

namespace LevelHom.Comparison

variable {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}
  {hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)}
  {E S T U W : Fin m → Bool} {hE : IsColourEmpty E} {s : IsColourSum E S S}

/-- A comparison with an empty colour respects the unit isomorphisms. -/
def RespectsUnit (o : ∀ {i j : P} (h : i ≤ j),
      (L'.one hE).cell i j h ≅ ((hom E).app i j h).obj ((L.one hE).cell i j h))
    (e : Comparison hom s) : Prop :=
  ∀ ⦃i j : P⦄ (h : i ≤ j) (X : (L.collage S).Cell i j h),
    (L'.prod s).map h (o h).hom (𝟙 (((hom S).app i j h).obj X)) ≫ (e.iso h _ X).hom ≫
        ((hom S).app i j h).map (L.υ hE s h X).hom =
      (L'.υ hE s h _).hom

variable {o : ∀ {i j : P} (h : i ≤ j),
  (L'.one hE).cell i j h ≅ ((hom E).app i j h).obj ((L.one hE).cell i j h)}

/-- At the unit cell such a comparison is made of the unit isomorphisms. -/
theorem RespectsUnit.iso_one {e : Comparison hom s} (he : RespectsUnit (o := o) e) {i j : P}
    (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    (e.iso h ((L.one hE).cell i j h) X).hom =
      (L'.prod s).map h (o h).inv (𝟙 (((hom S).app i j h).obj X)) ≫ (L'.υ hE s h _).hom ≫
        ((hom S).app i j h).map (L.υ hE s h X).inv := by
  rw [← reassoc_of% he h X, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id, CollageProduct.map_comp_assoc, Iso.inv_hom_id, Category.comp_id,
    CollageProduct.map_id, Category.id_comp]

/-- Comparisons with an empty colour which respect the unit isomorphisms are equal. -/
theorem RespectsUnit.iso_eq (hL : L.IsUnitCollage) {e e' : Comparison hom s}
    (he : RespectsUnit (o := o) e) (he' : RespectsUnit (o := o) e') {i j : P} (h : i ≤ j)
    (V : (L.collage E).Cell i j h) (X : (L.collage S).Cell i j h) :
    (e.iso h V X).hom = (e'.iso h V X).hom := by
  refine hL.app_eq hE h
    (((hom E).cocontinuous i j h).comp
      ((L'.prod s).cocontinuous_right i j h (((hom S).app i j h).obj X)))
    (((L.prod s).cocontinuous_right i j h X).comp ((hom S).cocontinuous i j h))
    (fun V => (e.iso h V X).hom) (fun V => (e'.iso h V X).hom) (fun {V V'} t => ?_)
    (fun {V V'} t => ?_) ?_ V
  · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((hom S).app i j h).map ((((L.prod s).functor i j h).map t).app X)
    rw [CollageProduct.map_app, CollageProduct.map_app, e.iso_naturality_left]
  · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((hom S).app i j h).map ((((L.prod s).functor i j h).map t).app X)
    rw [CollageProduct.map_app, CollageProduct.map_app, e'.iso_naturality_left]
  rw [he.iso_one, he'.iso_one]

variable (s) in
/-- A comparison of unit cells extends to the comparison of products with an empty colour. -/
theorem exists_respectsUnit (hL : L.IsUnitCollage)
    (o_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      ((L'.one hE).compIso h h').hom ≫ (o (h.trans h')).hom =
        (L'.collage E).mulHom h h' (o h).hom (o h').hom ≫ ((hom E).μ h h' _ _).hom ≫
          ((hom E).app i l (h.trans h')).map ((L.one hE).compIso h h').hom)
    (o_unit : ∀ i, ((L'.one hE).unitIso i).hom ≫ (o le_rfl).hom =
      ((hom E).ε i).hom ≫ ((hom E).app i i le_rfl).map ((L.one hE).unitIso i).hom) :
    ∃ e : Comparison hom s, RespectsUnit (o := o) e := by
  choose ν hν using fun (i j : P) (h : i ≤ j) (X : (L.collage S).Cell i j h) =>
    hL.exists_natIso hE h
      (((hom E).cocontinuous i j h).comp
        ((L'.prod s).cocontinuous_right i j h (((hom S).app i j h).obj X)))
      (((L.prod s).cocontinuous_right i j h X).comp ((hom S).cocontinuous i j h))
      (((L'.prod s).pairs i j h).mapIso (Iso.prod (o h).symm (Iso.refl _)) ≪≫
        L'.υ hE s h _ ≪≫ ((hom S).app i j h).mapIso (L.υ hE s h X).symm)
  let e : ∀ {i j : P} (h : i ≤ j) (V : (L.collage E).Cell i j h)
      (X : (L.collage S).Cell i j h),
      L'.times s h (((hom E).app i j h).obj V) (((hom S).app i j h).obj X) ≅
        ((hom S).app i j h).obj (L.times s h V X) := fun {i j} h V X => (ν i j h X).app V
  have hν₁ : ∀ {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h),
      (e h ((L.one hE).cell i j h) X).hom =
        (L'.prod s).map h (o h).inv (𝟙 (((hom S).app i j h).obj X)) ≫ (L'.υ hE s h _).hom ≫
          ((hom S).app i j h).map (L.υ hE s h X).inv := fun {i j} h X => hν i j h X
  have he₁ : ∀ {i j : P} (h : i ≤ j) {V V' : (L.collage E).Cell i j h} (f : V ⟶ V')
      (X : (L.collage S).Cell i j h),
      (L'.prod s).map h (((hom E).app i j h).map f) (𝟙 _) ≫ (e h V' X).hom =
        (e h V X).hom ≫ ((hom S).app i j h).map ((L.prod s).map h f (𝟙 X)) :=
    fun {i j} h V V' f X => by
      rw [← CollageProduct.map_app, ← CollageProduct.map_app]
      exact (ν i j h X).hom.naturality f
  have he₂ : ∀ {i j : P} (h : i ≤ j) {X X' : (L.collage S).Cell i j h} (g : X ⟶ X')
      (V : (L.collage E).Cell i j h),
      (L'.prod s).map h (𝟙 _) (((hom S).app i j h).map g) ≫ (e h V X').hom =
        (e h V X).hom ≫ ((hom S).app i j h).map ((L.prod s).map h (𝟙 V) g) := by
    intro i j h X X' g V
    refine hL.app_eq hE h
      (((hom E).cocontinuous i j h).comp
        ((L'.prod s).cocontinuous_right i j h (((hom S).app i j h).obj X)))
      (((L.prod s).cocontinuous_right i j h X').comp ((hom S).cocontinuous i j h))
      (fun V => (L'.prod s).map h (𝟙 _) (((hom S).app i j h).map g) ≫ (e h V X').hom)
      (fun V => (e h V X).hom ≫ ((hom S).app i j h).map ((L.prod s).map h (𝟙 V) g))
      (fun {V V'} t => ?_) (fun {V V'} t => ?_) ?_ V
    · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
        _ ≫ ((hom S).app i j h).map ((((L.prod s).functor i j h).map t).app X')
      rw [CollageProduct.map_app, CollageProduct.map_app, CollageProduct.map_comp_assoc,
        Category.comp_id, Category.id_comp, Category.assoc, ← he₁ h t X',
        CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id]
    · change (((L'.prod s).functor i j h).map _).app _ ≫ _ =
        _ ≫ ((hom S).app i j h).map ((((L.prod s).functor i j h).map t).app X')
      rw [CollageProduct.map_app, CollageProduct.map_app, reassoc_of% he₁ h t X, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, CollageProduct.map_comp, CollageProduct.map_comp,
        Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    rw [hν₁, hν₁, CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id,
      ← Category.id_comp (((hom S).app i j h).map g), ← Category.comp_id (o h).inv,
      ← CollageProduct.map_comp_assoc, reassoc_of% L'.υ_naturality hE s]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [Category.comp_id]
    refine congrArg (fun t => _ ≫ _ ≫ ((hom S).app i j h).map t) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (L.υ_naturality hE s h g).symm
  have he : ∀ {i j : P} (h : i ≤ j) {V V' : (L.collage E).Cell i j h} (f : V ⟶ V')
      {X X' : (L.collage S).Cell i j h} (g : X ⟶ X'),
      (L'.prod s).map h (((hom E).app i j h).map f) (((hom S).app i j h).map g) ≫
          (e h V' X').hom =
        (e h V X).hom ≫ ((hom S).app i j h).map ((L.prod s).map h f g) := by
    intro i j h V V' f X X' g
    rw [← Category.comp_id (((hom E).app i j h).map f),
      ← Category.id_comp (((hom S).app i j h).map g), ← CollageProduct.map_comp_assoc, he₂,
      reassoc_of% he₁, ← Functor.map_comp, CollageProduct.map_comp, Category.comp_id,
      Category.id_comp]
  have hone : ∀ {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h),
      (L'.prod s).map h (o h).hom (𝟙 (((hom S).app i j h).obj X)) ≫ (e h _ X).hom =
        (L'.υ hE s h _).hom ≫ ((hom S).app i j h).map (L.υ hE s h X).inv := fun {i j} h X => by
    rw [hν₁, CollageProduct.map_comp_assoc, Iso.hom_inv_id, Category.comp_id,
      CollageProduct.map_id, Category.id_comp]
  refine ⟨{
    iso := fun h V X => e h V X
    iso_naturality := fun h => he h
    iso_comp := fun {i j l} h h' V X V' X' => CollageProductHom.comp_ext
      (Φ := L.prod s) (Φ' := L'.prod s) e he (E := fun _ _ _ => PUnit)
      (fun i j h _ => (L.one hE).cell i j h)
      (fun i j h {_ _ _ _ _} hA hA' f g hf hg w X =>
        hL.app_eq hE h hA hA' f g hf hg (w PUnit.unit) X)
      (fun {i j l} h h' _ Z _ Z' => ?_) h h' V X V' X'
    iso_unit := fun i => ?_ }, fun i j h X => ?_⟩
  · have : IsIso ((L'.collage S).mulHom h h'
        ((L'.prod s).map h (o h).hom (𝟙 (((hom S).app i j h).obj Z)))
        ((L'.prod s).map h' (o h').hom (𝟙 (((hom S).app j l h').obj Z')))) := by
      refine ⟨(L'.collage S).mulHom h h' ((L'.prod s).map h (o h).inv (𝟙 _))
        ((L'.prod s).map h' (o h').inv (𝟙 _)), ?_, ?_⟩ <;>
      simp [Collage.mulHom_comp, CollageProduct.map_comp]
    rw [← cancel_epi ((L'.collage S).mulHom h h'
        ((L'.prod s).map h (o h).hom (𝟙 (((hom S).app i j h).obj Z)))
        ((L'.prod s).map h' (o h').hom (𝟙 (((hom S).app j l h').obj Z')))),
      reassoc_of% (L'.prod s).interchange_naturality h h', CollageProduct.map_comp_assoc,
      Collage.mulHom_id, Category.id_comp, Collage.mulHom_comp_assoc, hone, hone,
      ← Collage.mulHom_comp_assoc, (hom S).μ_naturality_assoc]
    have oc : (L'.collage E).mulHom h h' (o h).hom (o h').hom ≫ ((hom E).μ h h' _ _).hom =
        ((L'.one hE).compIso h h').hom ≫ (o (h.trans h')).hom ≫
          ((hom E).app i l (h.trans h')).map ((L.one hE).compIso h h').inv := by
      rw [reassoc_of% o_comp h h', ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [oc]
    have sp : (L'.prod s).map (h.trans h') (((L'.one hE).compIso h h').hom ≫
        (o (h.trans h')).hom ≫
          ((hom E).app i l (h.trans h')).map ((L.one hE).compIso h h').inv)
        ((hom S).μ h h' Z Z').hom =
        (L'.prod s).map (h.trans h') ((L'.one hE).compIso h h').hom (𝟙 _) ≫
          (L'.prod s).map (h.trans h') (𝟙 _) ((hom S).μ h h' Z Z').hom ≫
            (L'.prod s).map (h.trans h') (o (h.trans h')).hom (𝟙 _) ≫
              (L'.prod s).map (h.trans h')
                (((hom E).app i l (h.trans h')).map ((L.one hE).compIso h h').inv)
                (((hom S).app i l (h.trans h')).map (𝟙 _)) := by
      simp [CollageProduct.map_comp]
    rw [sp]
    simp only [Category.assoc]
    rw [he, reassoc_of% hone, reassoc_of% L'.υ_naturality hE s, reassoc_of% L'.υ_comp hE s]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    simp only [← Functor.map_comp]
    refine congrArg _ ?_
    have : IsIso ((L.collage S).mulHom h h' (L.υ hE s h Z).hom (L.υ hE s h' Z').hom) :=
      ⟨(L.collage S).mulHom h h' (L.υ hE s h Z).inv (L.υ hE s h' Z').inv,
        by simp [Collage.mulHom_comp], by simp [Collage.mulHom_comp]⟩
    rw [← cancel_epi ((L.collage S).mulHom h h' (L.υ hE s h Z).hom (L.υ hE s h' Z').hom),
      Collage.mulHom_comp_assoc, Iso.hom_inv_id, Iso.hom_inv_id, Collage.mulHom_id,
      Category.id_comp, ← reassoc_of% L.υ_comp hE s h h', Iso.hom_inv_id_assoc,
      CollageProduct.map_comp, Iso.hom_inv_id, Category.comp_id, CollageProduct.map_id,
      Category.comp_id]
  · have ou : ((hom E).ε i).hom = ((L'.one hE).unitIso i).hom ≫ (o le_rfl).hom ≫
        ((hom E).app i i le_rfl).map ((L.one hE).unitIso i).inv := by
      rw [reassoc_of% o_unit i, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have sp : (L'.prod s).map le_rfl ((hom E).ε i).hom ((hom S).ε i).hom =
        (L'.prod s).map le_rfl ((L'.one hE).unitIso i).hom (𝟙 _) ≫
          (L'.prod s).map le_rfl (𝟙 _) ((hom S).ε i).hom ≫
            (L'.prod s).map le_rfl (o le_rfl).hom (𝟙 _) ≫
              (L'.prod s).map le_rfl (((hom E).app i i le_rfl).map ((L.one hE).unitIso i).inv)
                (((hom S).app i i le_rfl).map (𝟙 _)) := by
      rw [ou]; simp [CollageProduct.map_comp]
    rw [sp]
    simp only [Category.assoc]
    rw [he, reassoc_of% hone, reassoc_of% L'.υ_naturality hE s, reassoc_of% L'.υ_unit hE s]
    simp only [← Functor.map_comp]
    refine congrArg (fun t => _ ≫ ((hom S).app i i le_rfl).map t) ?_
    have : IsIso ((L.prod s).map le_rfl ((L.one hE).unitIso i).hom
        (𝟙 ((L.collage S).unit i))) :=
      inferInstanceAs (IsIso (((L.prod s).pairs i i le_rfl).map
        (Iso.prod ((L.one hE).unitIso i) (Iso.refl ((L.collage S).unit i))).hom))
    rw [← cancel_mono ((L.prod s).map le_rfl ((L.one hE).unitIso i).hom (𝟙 ((L.collage S).unit i))),
      ← cancel_mono (L.υ hE s le_rfl ((L.collage S).unit i)).hom]
    simp only [Category.assoc, CollageProduct.map_comp_assoc, Iso.inv_hom_id, Category.comp_id,
      CollageProduct.map_id, Category.id_comp]
    exact (L.υ_unit hE s i).symm
  · rw [reassoc_of% hone, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- Comparisons which respect the unit isomorphisms respect associativity with the empty colour
first. -/
theorem respectsAssoc_of_unit (hL : L.IsUnitCollage) {h₁ : IsColourSum E T T}
    {h₂ : IsColourSum T U W} {h₄ : IsColourSum E W W} {e₁ : Comparison hom h₁}
    (he₁ : RespectsUnit (o := o) e₁) (e : Comparison hom h₂) {e₄ : Comparison hom h₄}
    (he₄ : RespectsUnit (o := o) e₄) : RespectsAssoc e₁ e e e₄ := by
  intro i j h V Y Z
  refine hL.app_eq hE h
    (((hom E).cocontinuous i j h).comp
      (((L'.prod h₁).cocontinuous_right i j h (((hom T).app i j h).obj Y)).comp
        ((L'.prod h₂).cocontinuous_right i j h (((hom U).app i j h).obj Z))))
    (((L.prod h₄).cocontinuous_right i j h (L.times h₂ h Y Z)).comp ((hom W).cocontinuous i j h))
    (fun V => (L'.prod h₂).map h (e₁.iso h V Y).hom (𝟙 (((hom U).app i j h).obj Z)) ≫
      (e.iso h _ Z).hom ≫ ((hom W).app i j h).map (L.α h₁ h₂ h₂ h₄ h V Y Z).hom)
    (fun V => (L'.α h₁ h₂ h₂ h₄ h _ _ _).hom ≫
      (L'.prod h₄).map h (𝟙 (((hom E).app i j h).obj V)) (e.iso h Y Z).hom ≫
        (e₄.iso h V _).hom)
    (fun {V V'} t => ?_) (fun {V V'} t => ?_) ?_ V
  · change (((L'.prod h₂).functor i j h).map
        (((L'.prod h₁).functor i j h).map (((hom E).app i j h).map t) |>.app _)).app _ ≫ _ =
      _ ≫ ((hom W).app i j h).map ((((L.prod h₄).functor i j h).map t).app (L.times h₂ h Y Z))
    simp only [CollageProduct.map_app, Category.assoc]
    rw [CollageProduct.map_comp_assoc, e₁.iso_naturality_left, Category.id_comp,
      ← Category.comp_id (𝟙 (((hom U).app i j h).obj Z)), ← CollageProduct.map_comp_assoc,
      reassoc_of% e.iso_naturality_left, ← Functor.map_comp, ← Functor.map_comp,
      L.α_naturality h₁ h₂ h₂ h₄, CollageProduct.map_id, Category.comp_id]
  · change (((L'.prod h₂).functor i j h).map
        (((L'.prod h₁).functor i j h).map (((hom E).app i j h).map t) |>.app _)).app _ ≫ _ =
      _ ≫ ((hom W).app i j h).map ((((L.prod h₄).functor i j h).map t).app (L.times h₂ h Y Z))
    simp only [CollageProduct.map_app, Category.assoc]
    rw [reassoc_of% L'.α_naturality h₁ h₂ h₂ h₄, CollageProduct.map_id,
      CollageProduct.map_comp_assoc, Category.comp_id, Category.id_comp,
      ← e₄.iso_naturality_left, CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id]
  have : IsIso ((L'.prod h₂).map h ((L'.prod h₁).map h (o h).hom
      (𝟙 (((hom T).app i j h).obj Y))) (𝟙 (((hom U).app i j h).obj Z))) :=
    inferInstanceAs (IsIso (((L'.prod h₂).pairs i j h).map
      (Iso.prod (((L'.prod h₁).pairs i j h).mapIso (Iso.prod (o h) (Iso.refl _)))
        (Iso.refl _)).hom))
  rw [← cancel_epi ((L'.prod h₂).map h ((L'.prod h₁).map h (o h).hom
      (𝟙 (((hom T).app i j h).obj Y))) (𝟙 (((hom U).app i j h).obj Z))),
    CollageProduct.map_comp_assoc, reassoc_of% L'.α_naturality h₁ h₂ h₂ h₄,
    CollageProduct.map_id, CollageProduct.map_comp_assoc]
  have n₁ : (L'.prod h₁).map h (o h).hom (𝟙 _) ≫ (e₁.iso h ((L.one hE).cell i j h) Y).hom =
      (L'.υ hE h₁ h _).hom ≫ ((hom T).app i j h).map (L.υ hE h₁ h Y).inv := by
    rw [← reassoc_of% he₁ h Y, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [n₁, Category.comp_id, Category.id_comp,
    ← Category.comp_id (𝟙 (((hom U).app i j h).obj Z)), ← CollageProduct.map_comp_assoc,
    reassoc_of% e.iso_naturality_left, ← Functor.map_comp]
  have sp : (L'.prod h₄).map h (o h).hom (e.iso h Y Z).hom =
      (L'.prod h₄).map h (𝟙 _) (e.iso h Y Z).hom ≫ (L'.prod h₄).map h (o h).hom (𝟙 _) := by
    simp [CollageProduct.map_comp]
  rw [Category.comp_id, sp, Category.assoc]
  have n₄ : (L'.prod h₄).map h (o h).hom (𝟙 _) ≫
        (e₄.iso h ((L.one hE).cell i j h) (L.times h₂ h Y Z)).hom =
      (L'.υ hE h₄ h _).hom ≫ ((hom W).app i j h).map (L.υ hE h₄ h _).inv := by
    rw [← reassoc_of% he₄ h, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [n₄, reassoc_of% L'.υ_naturality hE h₄, ← reassoc_of% L'.α_υ hE h₁ h₂ h₄]
  refine congrArg (fun t => _ ≫ _ ≫ _ ≫ ((hom W).app i j h).map t) ?_
  rw [← cancel_mono (L.υ hE h₄ h _).hom, Category.assoc, L.α_υ hE h₁ h₂ h₄,
    CollageProduct.map_comp, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id,
    CollageProduct.map_id]

end LevelHom.Comparison

end BraidedDualizability.TensModel

end
