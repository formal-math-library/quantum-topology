import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.AlgebraicGeometry.Perverse.Basic.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Abelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Basic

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

end Product

attribute [local instance] HasDerivedCategory.standard

open ZeroObject

/-- `D(ℤ-Mod)`, the derived category of `ℤ`-modules, used here as the example attached to a
point. -/
noncomputable abbrev DZ : Type 1 := DerivedCategory (ModuleCat.{0} ℤ)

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

/-- The recollement of `X = {0, 1}` (`Y = {0}`, `U = {1}`, both open and closed) with
coefficients in `ℤ`: `D(X) = D(ℤ-Mod) × D(ℤ-Mod)`, glued from `D_U = D_Y = D(ℤ-Mod)`. -/
noncomputable def twoPointRecollement : Recollement DZ (DZ × DZ) DZ := splitRecollement DZ DZ

/-- The nearby-cycle datum of `f : X = {0, 1} ↪ ℂ`, `Y = f⁻¹(0) = {0}`, `U = {1}`: the split
recollement `D(X) = D(U) × D(Y)`, `Ψ_f = 0` (no point of `U` near `Y`), `T = 𝟙`, and the zero
map `i^*j_*K = 0 ⟶ Ψ_f(K)[1] = 0`. It is degenerate in the nearby-cycle data: every datum on a
split recollement has `Ψ = 0`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.7.2, unnumbered (p. 99), for the regular function `f` on `X = {0, 1}`.
Catalogue: rt-con-beilinson-s-maximal-extension. -/
noncomputable def twoPointNearbyCycleDatum : NearbyCycleDatum DZ (DZ × DZ) DZ where
  toRecollement := twoPointRecollement
  nearbyCycles := (Functor.const DZ).obj 0
  monodromy := Iso.refl _
  isNilpotent_monodromy_sub_one K := by
    have h : ((Iso.refl ((Functor.const DZ).obj (0 : DZ))).hom.app K - 𝟙 _ :
        End (((Functor.const DZ).obj (0 : DZ)).obj K)) = 0 :=
      (isZero_zero DZ).eq_of_src _ _
    rw [h]
    exact IsNilpotent.zero
  toNearbyCycles := { app := fun _ => 0, naturality := fun _ _ _ => by simp }
  exists_triangle K := ⟨0, distinguished_of_isZero _ (isZero_zero DZ)
    ((shiftFunctor DZ (1 : ℤ)).map_isZero (isZero_zero DZ))
    ((shiftFunctor DZ (1 : ℤ)).map_isZero (isZero_zero DZ))⟩

/-- The open part `D_U` of `twoPointNearbyCycleDatum` is not zero. -/
theorem twoPointNearbyCycleDatum_jLowerStar_not_isZero :
    ¬ IsZero (twoPointNearbyCycleDatum.jLowerStar.obj zZero) := fun h =>
  not_isZero_zZero ((prod_isZero_iff _).1 h).1

/-- The closed part `D_Y` of `twoPointNearbyCycleDatum` is not zero. -/
theorem twoPointNearbyCycleDatum_iLowerStar_not_isZero :
    ¬ IsZero (twoPointNearbyCycleDatum.iLowerStar.obj zZero) := fun h =>
  not_isZero_zZero ((prod_isZero_iff _).1 h).2

/-- `twoPointNearbyCycleDatum` under a shorter name: the
DEGENERATE nearby-cycle datum of `{0, 1} ↪ ℂ` (split recollement, `Ψ = 0`). -/
noncomputable def twoPointNcd : NearbyCycleDatum DZ (DZ × DZ) DZ := twoPointNearbyCycleDatum

end RT.Witnesses.AlgebraicGeometry.Perverse.Basic
