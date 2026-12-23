import Canon.CategoryTheory.Triangulated.Recollement
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Abelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated

namespace RT.Witnesses.CategoryTheory.Triangulated.Recollement

section Product

open ZeroObject

variable (D : Type*) [Category* D] (D' : Type*) [Category* D']

instance prodPreadditive [Preadditive D] [Preadditive D'] : Preadditive (D × D') where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {D D'} in
@[simp] lemma prod_zero_fst [Preadditive D] [Preadditive D'] (X Y : D × D') :
    (0 : X ⟶ Y).1 = 0 := rfl

variable {D D'} in
@[simp] lemma prod_zero_snd [Preadditive D] [Preadditive D'] (X Y : D × D') :
    (0 : X ⟶ Y).2 = 0 := rfl

variable {D D'} in
@[simp] lemma prod_neg_fst [Preadditive D] [Preadditive D'] {X Y : D × D'} (f : X ⟶ Y) :
    (-f).1 = -f.1 := rfl

variable {D D'} in
@[simp] lemma prod_neg_snd [Preadditive D] [Preadditive D'] {X Y : D × D'} (f : X ⟶ Y) :
    (-f).2 = -f.2 := rfl

variable {D D'} in
lemma prod_isZero_iff [Preadditive D] [Preadditive D'] (X : D × D') :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂

instance prodHasZeroObject [Preadditive D] [Preadditive D'] [HasZeroObject D]
    [HasZeroObject D'] : HasZeroObject (D × D') :=
  ⟨⟨((0 : D), (0 : D')), (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩⟩⟩

variable [HasShift D ℤ] [HasShift D' ℤ]

/-- The componentwise shift on `D × D'`. -/
noncomputable def prodShiftCore : ShiftMkCore (D × D') ℤ where
  F n := (shiftFunctor D n).prod (shiftFunctor D' n)
  zero := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorZero D ℤ).app X.1) ((shiftFunctorZero D' ℤ).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  add a b := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorAdd D a b).app X.1) ((shiftFunctorAdd D' a b).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  assoc_hom_app m₁ m₂ m₃ X := Prod.ext
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.1)
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.2)
  zero_add_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.1)
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.2)
  add_zero_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.1)
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.2)

noncomputable instance prodHasShift : HasShift (D × D') ℤ :=
  hasShiftMk (D × D') ℤ (prodShiftCore D D')

variable {D D'}

@[simp] lemma prod_shift_obj (n : ℤ) (X : D × D') :
    (shiftFunctor (D × D') n).obj X = (X.1⟦n⟧, X.2⟦n⟧) := rfl

@[simp] lemma prod_shift_map_fst (n : ℤ) {X Y : D × D'} (f : X ⟶ Y) :
    ((shiftFunctor (D × D') n).map f).1 = f.1⟦n⟧' := rfl

@[simp] lemma prod_shift_map_snd (n : ℤ) {X Y : D × D'} (f : X ⟶ Y) :
    ((shiftFunctor (D × D') n).map f).2 = f.2⟦n⟧' := rfl

variable [Preadditive D] [Preadditive D'] [HasZeroObject D] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]

instance prodShiftAdditive (n : ℤ) : (shiftFunctor (D × D') n).Additive where
  map_add := Prod.ext (Functor.map_add _) (Functor.map_add _)

/-- The first component of a triangle in `D × D'`. -/
noncomputable def triFst (T : Triangle (D × D')) : Triangle D :=
  Triangle.mk T.mor₁.1 T.mor₂.1 T.mor₃.1

/-- The second component of a triangle in `D × D'`. -/
noncomputable def triSnd (T : Triangle (D × D')) : Triangle D' :=
  Triangle.mk T.mor₁.2 T.mor₂.2 T.mor₃.2

/-- An isomorphism of triangles of `D × D'` gives one of first components. -/
noncomputable def triFstIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triFst T₁ ≅ triFst T₂ :=
  Triangle.isoMk _ _ ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₁.mapIso e))
    ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₂.mapIso e))
    ((_root_.CategoryTheory.Prod.fst D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.fst e.hom.comm₁) (by exact congrArg Prod.fst e.hom.comm₂)
    (by exact congrArg Prod.fst e.hom.comm₃)

/-- An isomorphism of triangles of `D × D'` gives one of second components. -/
noncomputable def triSndIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triSnd T₁ ≅ triSnd T₂ :=
  Triangle.isoMk _ _ ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₁.mapIso e))
    ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₂.mapIso e))
    ((_root_.CategoryTheory.Prod.snd D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.snd e.hom.comm₁) (by exact congrArg Prod.snd e.hom.comm₂)
    (by exact congrArg Prod.snd e.hom.comm₃)

variable [Pretriangulated D] [Pretriangulated D']

/-- `D × D'` is pretriangulated, a triangle being distinguished when both of its components are.
-/
noncomputable instance prodPretriangulated : Pretriangulated (D × D') where
  distinguishedTriangles := {T | triFst T ∈ distTriang D ∧ triSnd T ∈ distTriang D'}
  isomorphic_distinguished T₁ h T₂ e :=
    ⟨isomorphic_distinguished _ h.1 _ (triFstIso e), isomorphic_distinguished _ h.2 _ (triSndIso e)⟩
  contractible_distinguished X := by
    have h₀ := (prod_isZero_iff _).1 (isZero_zero (D × D'))
    refine ⟨isomorphic_distinguished _ (contractible_distinguished X.1) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.1.iso (isZero_zero D)) ?_ ?_ ?_),
      isomorphic_distinguished _ (contractible_distinguished X.2) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.2.iso (isZero_zero D')) ?_ ?_ ?_)⟩
    all_goals first
      | exact (isZero_zero _).eq_of_tgt _ _
      | exact h₀.1.eq_of_src _ _
      | exact h₀.2.eq_of_src _ _
      | rfl
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z₁, g₁, h₁, H₁⟩ := distinguished_cocone_triangle f.1
    obtain ⟨Z₂, g₂, h₂, H₂⟩ := distinguished_cocone_triangle f.2
    exact ⟨(Z₁, Z₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩
  rotate_distinguished_triangle T :=
    and_congr (rotate_distinguished_triangle (triFst T))
      (rotate_distinguished_triangle (triSnd T))
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c₁, hc₁, hc₁'⟩ := complete_distinguished_triangle_morphism _ _ h₁.1 h₂.1 a.1 b.1
      (congrArg Prod.fst comm)
    obtain ⟨c₂, hc₂, hc₂'⟩ := complete_distinguished_triangle_morphism _ _ h₁.2 h₂.2 a.2 b.2
      (congrArg Prod.snd comm)
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂, Prod.ext hc₁' hc₂'⟩

/-- The product t-structure on `D × D'`: `X ≤ n` iff both components are. -/
def prodTStructure (t : TStructure D) (t' : TStructure D') : TStructure (D × D') where
  le n X := t.le n X.1 ∧ t'.le n X.2
  ge n X := t.ge n X.1 ∧ t'.ge n X.2
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ ⟨(t.le n).prop_of_iso ((_root_.CategoryTheory.Prod.fst D D').mapIso e) h.1,
      (t'.le n).prop_of_iso ((_root_.CategoryTheory.Prod.snd D D').mapIso e) h.2⟩⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ ⟨(t.ge n).prop_of_iso ((_root_.CategoryTheory.Prod.fst D D').mapIso e) h.1,
      (t'.ge n).prop_of_iso ((_root_.CategoryTheory.Prod.snd D D').mapIso e) h.2⟩⟩
  le_shift n a n' h X hX := ⟨t.le_shift n a n' h _ hX.1, t'.le_shift n a n' h _ hX.2⟩
  ge_shift n a n' h X hX := ⟨t.ge_shift n a n' h _ hX.1, t'.ge_shift n a n' h _ hX.2⟩
  zero' _ _ f hX hY := Prod.ext (t.zero' f.1 hX.1 hY.1) (t'.zero' f.2 hX.2 hY.2)
  le_zero_le X hX := ⟨t.le_zero_le _ hX.1, t'.le_zero_le _ hX.2⟩
  ge_one_le X hX := ⟨t.ge_one_le _ hX.1, t'.ge_one_le _ hX.2⟩
  exists_triangle_zero_one A := by
    obtain ⟨X₁, Y₁, hX₁, hY₁, f₁, g₁, h₁, H₁⟩ := t.exists_triangle_zero_one A.1
    obtain ⟨X₂, Y₂, hX₂, hY₂, f₂, g₂, h₂, H₂⟩ := t'.exists_triangle_zero_one A.2
    exact ⟨(X₁, X₂), (Y₁, Y₂), ⟨hX₁, hX₂⟩, ⟨hY₁, hY₂⟩, (f₁, f₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩

open ZeroObject

/-- A triangle all of whose objects are zero is distinguished. -/
lemma distinguished_of_isZero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (h₁ : IsZero T.obj₁) (h₂ : IsZero T.obj₂) (h₃ : IsZero T.obj₃) : T ∈ distTriang C :=
  isomorphic_distinguished _ (contractible_distinguished T.obj₁) _
    (Triangle.isoMk _ _ (Iso.refl _) (h₂.iso h₁) (h₃.iso (isZero_zero C))
      (h₁.eq_of_src _ _) (h₂.eq_of_src _ _) (h₃.eq_of_src _ _))

variable (D D')

/-- `j^* : D × D' ⥤ D`, the first projection. -/
abbrev pr₁ : D × D' ⥤ D := _root_.CategoryTheory.Prod.fst D D'

/-- `i^* = i^! : D × D' ⥤ D'`, the second projection. -/
abbrev pr₂ : D × D' ⥤ D' := _root_.CategoryTheory.Prod.snd D D'

/-- `j_! = j_* : D ⥤ D × D'`, `Y ↦ (Y, 0)`. -/
noncomputable def inl : D ⥤ D × D' := Prod.sectL D (0 : D')

/-- `i_* : D' ⥤ D × D'`, `A ↦ (0, A)`. -/
noncomputable def inr : D' ⥤ D × D' := Prod.sectR (0 : D) D'

variable {D D'}

/-- `f ≫ 𝟙 = 𝟙 ≫ f`, used to close squares whose two sides agree definitionally. -/
lemma comp_id_eq_id_comp {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) :
    f ≫ 𝟙 Y = 𝟙 X ≫ f :=
  (Category.comp_id f).trans (Category.id_comp f).symm

/-- `f ≫ (𝟙)⟦1⟧' = 𝟙 ≫ f`, the third square of an isomorphism of triangles with identity
components. -/
lemma comp_id_comp_shift_map_id_eq {C : Type*} [Category* C] [HasShift C ℤ] {X Y : C}
    (f : X ⟶ Y⟦(1 : ℤ)⟧) : (f ≫ 𝟙 _) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 Y) = 𝟙 X ≫ f := by
  simp

noncomputable instance fstCommShift : (pr₁ D D').CommShift ℤ where
  commShiftIso n := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ comp_id_eq_id_comp _)
  commShiftIso_zero := by
    ext X
    rw [Functor.CommShift.isoZero_hom_app]
    exact (Iso.hom_inv_id_app (shiftFunctorZero D ℤ) X.1).symm
  commShiftIso_add a b := by
    ext X
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd D a b).hom.app X.1 ≫ 𝟙 _ ≫ (shiftFunctor D b).map (𝟙 _) ≫
      (shiftFunctorAdd D a b).inv.app X.1
    simp

noncomputable instance sndCommShift : (pr₂ D D').CommShift ℤ where
  commShiftIso n := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ comp_id_eq_id_comp _)
  commShiftIso_zero := by
    ext X
    rw [Functor.CommShift.isoZero_hom_app]
    exact (Iso.hom_inv_id_app (shiftFunctorZero D' ℤ) X.2).symm
  commShiftIso_add a b := by
    ext X
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd D' a b).hom.app X.2 ≫ 𝟙 _ ≫ (shiftFunctor D' b).map (𝟙 _) ≫
      (shiftFunctorAdd D' a b).inv.app X.2
    simp

noncomputable instance inlCommShift : (inl D D').CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun _ ↦ Iso.prod (Iso.refl _) ((isZero_zero D').iso ((shiftFunctor D' n).map_isZero
      (isZero_zero D'))))
    (fun _ ↦ Prod.ext (comp_id_eq_id_comp _) ((isZero_zero D').eq_of_src _ _))
  commShiftIso_zero := by
    ext X
    swap; · exact (isZero_zero D').eq_of_src _ _
    rw [Functor.CommShift.isoZero_hom_app]
    exact (Iso.hom_inv_id_app (shiftFunctorZero D ℤ) X).symm
  commShiftIso_add a b := by
    ext X
    swap; · exact (isZero_zero D').eq_of_src _ _
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd D a b).hom.app X ≫ 𝟙 _ ≫ (shiftFunctor D b).map (𝟙 _) ≫
      (shiftFunctorAdd D a b).inv.app X
    simp

noncomputable instance inrCommShift : (inr D D').CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun _ ↦ Iso.prod ((isZero_zero D).iso ((shiftFunctor D n).map_isZero (isZero_zero D)))
      (Iso.refl _))
    (fun _ ↦ Prod.ext ((isZero_zero D).eq_of_src _ _) (comp_id_eq_id_comp _))
  commShiftIso_zero := by
    ext X
    · exact (isZero_zero D).eq_of_src _ _
    rw [Functor.CommShift.isoZero_hom_app]
    exact (Iso.hom_inv_id_app (shiftFunctorZero D' ℤ) X).symm
  commShiftIso_add a b := by
    ext X
    · exact (isZero_zero D).eq_of_src _ _
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 _ = (shiftFunctorAdd D' a b).hom.app X ≫ 𝟙 _ ≫ (shiftFunctor D' b).map (𝟙 _) ≫
      (shiftFunctorAdd D' a b).inv.app X
    simp

instance fstIsTriangulated : (pr₁ D D').IsTriangulated where
  map_distinguished _ hT := isomorphic_distinguished _ hT.1 _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
      (comp_id_eq_id_comp _) (comp_id_comp_shift_map_id_eq _))

instance sndIsTriangulated : (pr₂ D D').IsTriangulated where
  map_distinguished _ hT := isomorphic_distinguished _ hT.2 _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
      (comp_id_eq_id_comp _) (comp_id_comp_shift_map_id_eq _))

instance inlIsTriangulated : (inl D D').IsTriangulated where
  map_distinguished _ hT :=
    ⟨isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
        (comp_id_eq_id_comp _) (comp_id_comp_shift_map_id_eq _)),
     distinguished_of_isZero _ (isZero_zero D') (isZero_zero D') (isZero_zero D')⟩

instance inrIsTriangulated : (inr D D').IsTriangulated where
  map_distinguished _ hT :=
    ⟨distinguished_of_isZero _ (isZero_zero D) (isZero_zero D) (isZero_zero D),
     isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
        (comp_id_eq_id_comp _) (comp_id_comp_shift_map_id_eq _))⟩

/-- `j_! ⊣ j^*`: unit the identity, counit `(Y₁, 0) ⟶ (Y₁, Y₂)`. -/
noncomputable def adjInlFst : inl D D' ⊣ pr₁ D D' where
  unit := { app := fun Y ↦ 𝟙 Y, naturality := fun _ _ _ ↦ comp_id_eq_id_comp _ }
  counit := { app := fun X ↦ (𝟙 X.1, 0)
              naturality := fun _ _ _ ↦ Prod.ext (comp_id_eq_id_comp _)
                ((isZero_zero D').eq_of_src _ _) }
  left_triangle_components _ := Prod.ext (Category.id_comp _) ((isZero_zero D').eq_of_src _ _)
  right_triangle_components _ := Category.id_comp _

/-- `j^* ⊣ j_*`: unit `(Y₁, Y₂) ⟶ (Y₁, 0)`, counit the identity. -/
noncomputable def adjFstInl : pr₁ D D' ⊣ inl D D' where
  unit := { app := fun X ↦ (𝟙 X.1, 0)
            naturality := fun _ _ _ ↦ Prod.ext (comp_id_eq_id_comp _)
              ((isZero_zero D').eq_of_tgt _ _) }
  counit := { app := fun Y ↦ 𝟙 Y, naturality := fun _ _ _ ↦ comp_id_eq_id_comp _ }
  left_triangle_components _ := Category.id_comp _
  right_triangle_components _ := Prod.ext (Category.id_comp _) ((isZero_zero D').eq_of_tgt _ _)

/-- `i^* ⊣ i_*`: unit `(Y₁, Y₂) ⟶ (0, Y₂)`, counit the identity. -/
noncomputable def adjSndInr : pr₂ D D' ⊣ inr D D' where
  unit := { app := fun X ↦ (0, 𝟙 X.2)
            naturality := fun _ _ _ ↦ Prod.ext ((isZero_zero D).eq_of_tgt _ _)
              (comp_id_eq_id_comp _) }
  counit := { app := fun A ↦ 𝟙 A, naturality := fun _ _ _ ↦ comp_id_eq_id_comp _ }
  left_triangle_components _ := Category.id_comp _
  right_triangle_components _ := Prod.ext ((isZero_zero D).eq_of_tgt _ _) (Category.id_comp _)

/-- `i_* ⊣ i^!`: unit the identity, counit `(0, Y₂) ⟶ (Y₁, Y₂)`. -/
noncomputable def adjInrSnd : inr D D' ⊣ pr₂ D D' where
  unit := { app := fun A ↦ 𝟙 A, naturality := fun _ _ _ ↦ comp_id_eq_id_comp _ }
  counit := { app := fun X ↦ (0, 𝟙 X.2)
              naturality := fun _ _ _ ↦ Prod.ext ((isZero_zero D).eq_of_src _ _)
                (comp_id_eq_id_comp _) }
  left_triangle_components _ := Prod.ext ((isZero_zero D).eq_of_src _ _) (Category.id_comp _)
  right_triangle_components _ := Category.id_comp _

instance : IsIso (adjInlFst (D := D) (D' := D')).unit :=
  have (X : D) : IsIso ((adjInlFst (D := D) (D' := D')).unit.app X) :=
    inferInstanceAs (IsIso (𝟙 X))
  NatIso.isIso_of_isIso_app _

instance : IsIso (adjFstInl (D := D) (D' := D')).counit :=
  have (X : D) : IsIso ((adjFstInl (D := D) (D' := D')).counit.app X) :=
    inferInstanceAs (IsIso (𝟙 X))
  NatIso.isIso_of_isIso_app _

instance : IsIso (adjSndInr (D := D) (D' := D')).counit :=
  have (A : D') : IsIso ((adjSndInr (D := D) (D' := D')).counit.app A) :=
    inferInstanceAs (IsIso (𝟙 A))
  NatIso.isIso_of_isIso_app _

instance : IsIso (adjInrSnd (D := D) (D' := D')).unit :=
  have (A : D') : IsIso ((adjInrSnd (D := D) (D' := D')).unit.app A) :=
    inferInstanceAs (IsIso (𝟙 A))
  NatIso.isIso_of_isIso_app _

variable (D D')

/-- The split recollement of `D × D'` by `D_U = D` and `D_F = D'`: `j^*`, `i^* = i^!` the
projections, `j_! = j_*`, `i_*` the inclusions; it is the recollement of `X = U ⊔ F` with `U`
and `F` both open and closed, `D(X) = D(U) × D(F)`. -/
noncomputable def splitRecollement : Recollement D' (D × D') D where
  iUpperStar := pr₂ D D'
  iLowerStar := inr D D'
  iUpperShriek := pr₂ D D'
  jLowerShriek := inl D D'
  jUpperStar := pr₁ D D'
  jLowerStar := inl D D'
  adjI := adjSndInr
  adjIShriek := adjInrSnd
  adjJShriek := adjInlFst
  adjJ := adjFstInl
  isZero_jUpperStar_iLowerStar _ := isZero_zero D
  exists_triangleJ K := ⟨0,
    isomorphic_distinguished _ (contractible_distinguished K.1) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
        (comp_id_eq_id_comp _) ((isZero_zero D).eq_of_src _ _)),
    isomorphic_distinguished _ (contractible_distinguished₁ K.2) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ((isZero_zero D').eq_of_src _ _)
        (comp_id_eq_id_comp _)
        (((shiftFunctor D' (1 : ℤ)).map_isZero (isZero_zero D')).eq_of_tgt _ _))⟩
  exists_triangleI K := ⟨0,
    isomorphic_distinguished _ (contractible_distinguished₁ K.1) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ((isZero_zero D).eq_of_src _ _)
        (comp_id_eq_id_comp _)
        (((shiftFunctor D (1 : ℤ)).map_isZero (isZero_zero D)).eq_of_tgt _ _)),
    isomorphic_distinguished _ (contractible_distinguished K.2) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
        (comp_id_eq_id_comp _) ((isZero_zero D').eq_of_src _ _))⟩

variable {D D'}

/-- On the split recollement the canonical map `j_!Y ⟶ j_*Y` is the identity of `(Y, 0)`. -/
lemma splitRecollement_canonicalMap_app (Y : D) :
    (splitRecollement D D').canonicalMap.app Y = 𝟙 (Y, (0 : D')) := by
  refine Prod.ext ?_ ((isZero_zero D').eq_of_src _ _)
  simp only [Recollement.canonicalMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatIso.isIso_inv_app, prod_comp_fst]
  change 𝟙 Y ≫ ((inl D D').map (inv (𝟙 Y))).1 = 𝟙 Y
  rw [IsIso.inv_id]
  exact Category.id_comp _

/-- The boundary functor `j_*/j_!` of the split recollement: zero, as `j_! = j_*`. -/
noncomputable def splitBoundaryFunctor : (splitRecollement D D').BoundaryFunctor where
  functor := (Functor.const D).obj 0
  β := 0
  δ := 0
  distinguished Y := by
    rw [splitRecollement_canonicalMap_app]
    exact ⟨isomorphic_distinguished _ (contractible_distinguished Y) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (comp_id_eq_id_comp _)
          (comp_id_eq_id_comp _) ((isZero_zero D).eq_of_src _ _)),
      distinguished_of_isZero _ (isZero_zero D') (isZero_zero D') (isZero_zero D')⟩

/-- On the split recollement the glued t-structure of `tU` and `tF` is `tU × tF`. -/
def splitGluedTStructure (tU : TStructure D) (tF : TStructure D') :
    (splitRecollement D D').GluedTStructure tU tF where
  t := prodTStructure tU tF
  le_iff _ _ := Iff.rfl
  ge_iff _ _ := Iff.rfl

end Product

attribute [local instance] HasDerivedCategory.standard

open ZeroObject

/-- `D(ℤ-Mod)`, the derived category of `ℤ`-modules, used here as the example attached to a
point. -/
noncomputable abbrev DZ : Type 1 := DerivedCategory (ModuleCat.{0} ℤ)

/-- The canonical t-structure on `D(ℤ-Mod)` (BBD 1.3.2). -/
noncomputable abbrev tZ : TStructure DZ := DerivedCategory.TStructure.t

/-- `ℤ` placed in degree `0`, an object of `D(ℤ-Mod)`. -/
noncomputable abbrev zZero : DZ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj
  (ModuleCat.of ℤ ℤ)

/-- `ℤ[0]` is not a zero object of `D(ℤ-Mod)`. -/
theorem not_isZero_zZero : ¬ IsZero zZero := by
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

/-- The recollement of `X = U ⊔ F` (`U`, `F` points, both open and closed) with coefficients in
`ℤ`: `D(X) = D(ℤ-Mod) × D(ℤ-Mod)` glued from `D_U = D(ℤ-Mod)` and `D_F = D(ℤ-Mod)`, both non-zero
(`not_isZero_zZero`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.4.3 (the recollement of 1.4.1 for
`X = U ⊔ F`). -/
noncomputable def recollementDZ : Recollement DZ (DZ × DZ) DZ := splitRecollement DZ DZ

/-- The extension `(ℤ[0], ℤ[0])` of `ℤ[0]` along `j`: its restriction `j^*` is `ℤ[0]`, while
its closed part `i^*` is `ℤ[0] ≠ 0`, so it is neither `j_!ℤ[0]` nor `j_*ℤ[0]` (`= (ℤ[0], 0)`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13 (prolongements). -/
noncomputable def extensionDZ : recollementDZ.Extension zZero where
  obj := (zZero, zZero)
  iso := Iso.refl _

/-- The closed part of `extensionDZ` is not zero. -/
theorem extensionDZ_iUpperStar_not_isZero :
    ¬ IsZero (recollementDZ.iUpperStar.obj extensionDZ.obj) :=
  not_isZero_zZero

/-- The boundary functor `j_*/j_!` of `recollementDZ` (1.4.6.3): zero, the recollement being
split (`j_! = j_*`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.6 c), eq. (1.4.6.3). -/
noncomputable def boundaryFunctorDZ : recollementDZ.BoundaryFunctor :=
  splitBoundaryFunctor

/-- The t-structure on `D(ℤ-Mod) × D(ℤ-Mod)` glued (BBD 1.4.10) from the canonical t-structures
on `D_U` and `D_F`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.4.10, §1.4.13. -/
noncomputable def gluedTStructureDZ : recollementDZ.GluedTStructure tZ tZ :=
  splitGluedTStructure tZ tZ

end RT.Witnesses.CategoryTheory.Triangulated.Recollement
