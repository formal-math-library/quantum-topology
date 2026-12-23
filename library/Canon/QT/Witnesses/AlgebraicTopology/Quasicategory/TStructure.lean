import Canon.AlgebraicTopology.Quasicategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

universe v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.TStructure

section Product

variable (D : Type u) [Category.{v} D] (D' : Type u') [Category.{v'} D']

instance prodPreadditive [Preadditive D] [Preadditive D'] : Preadditive (D × D') where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {D D'} in
/-- A pair is a zero object iff both components are. -/
theorem prod_isZero_iff [Preadditive D] [Preadditive D'] (X : D × D') :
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
  Triangle.isoMk _ _ ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.fst e.hom.comm₁) (by exact congrArg Prod.fst e.hom.comm₂)
    (by exact congrArg Prod.fst e.hom.comm₃)

/-- An isomorphism of triangles of `D × D'` gives one of second components. -/
noncomputable def triSndIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triSnd T₁ ≅ triSnd T₂ :=
  Triangle.isoMk _ _ ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg Prod.snd e.hom.comm₁) (by exact congrArg Prod.snd e.hom.comm₂)
    (by exact congrArg Prod.snd e.hom.comm₃)

variable [Pretriangulated D] [Pretriangulated D']

/-- `D × D'` is pretriangulated, a triangle being distinguished when both of its components
are. -/
noncomputable instance prodPretriangulated : Pretriangulated (D × D') where
  distinguishedTriangles := {T | triFst T ∈ distTriang D ∧ triSnd T ∈ distTriang D'}
  isomorphic_distinguished T₁ h T₂ e :=
    ⟨isomorphic_distinguished _ h.1 _ (triFstIso e),
      isomorphic_distinguished _ h.2 _ (triSndIso e)⟩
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

variable (D D')

/-- The closed part `D × 0` of the split recollement of `D × D'`. -/
def closedPart : ObjectProperty (D × D') := fun X => IsZero X.2

/-- The open part `0 × D'` of the split recollement of `D × D'`. -/
def openPart : ObjectProperty (D × D') := fun X => IsZero X.1

/-- The projection `X ↦ (X.1, 0)` onto the closed part. -/
noncomputable def projClosed : D × D' ⥤ (closedPart D D').FullSubcategory :=
  (closedPart D D').lift ((CategoryTheory.Prod.fst D D').prod' ((Functor.const _).obj 0))
    (fun _ => isZero_zero D')

/-- The projection `X ↦ (0, X.2)` onto the open part. -/
noncomputable def projOpen : D × D' ⥤ (openPart D D').FullSubcategory :=
  (openPart D D').lift (((Functor.const _).obj 0).prod' (CategoryTheory.Prod.snd D D'))
    (fun _ => isZero_zero D)

/-- The projection onto the closed part is left adjoint to its inclusion. -/
noncomputable def projClosedAdj : projClosed D D' ⊣ (closedPart D D').ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun f => (f.hom.1, 0)
          invFun := fun g => ObjectProperty.homMk (g.1, 0)
          left_inv := fun f => ObjectProperty.hom_ext _
            (Prod.ext rfl ((isZero_zero D').eq_of_src _ _))
          right_inv := fun g => Prod.ext rfl (Y.property.eq_of_tgt _ _) } }

/-- The projection onto the closed part is right adjoint to its inclusion. -/
noncomputable def closedAdjProj : (closedPart D D').ι ⊣ projClosed D D' :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun f => ObjectProperty.homMk (f.1, 0)
          invFun := fun g => (g.hom.1, 0)
          left_inv := fun f => Prod.ext rfl (X.property.eq_of_src _ _)
          right_inv := fun g => ObjectProperty.hom_ext _
            (Prod.ext rfl ((isZero_zero D').eq_of_tgt _ _)) } }

/-- The projection onto the open part is left adjoint to its inclusion. -/
noncomputable def projOpenAdj : projOpen D D' ⊣ (openPart D D').ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun f => (0, f.hom.2)
          invFun := fun g => ObjectProperty.homMk (0, g.2)
          left_inv := fun f => ObjectProperty.hom_ext _
            (Prod.ext ((isZero_zero D).eq_of_src _ _) rfl)
          right_inv := fun g => Prod.ext (Y.property.eq_of_tgt _ _) rfl } }

/-- The projection onto the open part is right adjoint to its inclusion. -/
noncomputable def openAdjProj : (openPart D D').ι ⊣ projOpen D D' :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun f => ObjectProperty.homMk (0, f.2)
          invFun := fun g => (0, g.hom.2)
          left_inv := fun f => Prod.ext (X.property.eq_of_src _ _) rfl
          right_inv := fun g => ObjectProperty.hom_ext _
            (Prod.ext ((isZero_zero D).eq_of_tgt _ _) rfl) } }

/-- The split stable recollement of `D × D'`: closed part `D × 0`, open part `0 × D'`,
`i^* = i^!` the projection onto the first factor and `j^* = j_!` onto the second. -/
noncomputable def splitRecollement : StableRecollement (C := D × D') where
  C₀ := closedPart D D'
  C₁ := openPart D D'
  isClosedUnderIsomorphisms₀ :=
    ⟨fun e h => h.of_iso ((CategoryTheory.Prod.snd D D').mapIso e).symm⟩
  isClosedUnderIsomorphisms₁ :=
    ⟨fun e h => h.of_iso ((CategoryTheory.Prod.fst D D').mapIso e).symm⟩
  isTriangulated₀ :=
    { exists_zero := ⟨((0 : D), (0 : D')),
        (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩, isZero_zero D'⟩
      isStableUnderShiftBy := fun a => ⟨fun _ hX => (shiftFunctor D' a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ (triSnd T) hT.2 h₁ h₃, ⟨Iso.refl _⟩⟩ }
  isTriangulated₁ :=
    { exists_zero := ⟨((0 : D), (0 : D')),
        (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩, isZero_zero D⟩
      isStableUnderShiftBy := fun a => ⟨fun _ hX => (shiftFunctor D a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ (triFst T) hT.1 h₁ h₃, ⟨Iso.refl _⟩⟩ }
  iUpperStar := projClosed D D'
  adjI := projClosedAdj D D'
  iUpperShriek := projClosed D D'
  adjIShriek := closedAdjProj D D'
  jUpperStar := projOpen D D'
  adjJ := projOpenAdj D D'
  jLowerShriek := (openPart D D').ι
  adjJShriek := openAdjProj D D'
  isZero_jUpperStar X := IsZero.of_full_of_faithful_of_isZero (openPart D D').ι _
    ((prod_isZero_iff _).2 ⟨isZero_zero D, X.property⟩)
  isIso_of_isIso {X Y} f h₀ h₁ := by
    have i₁ : IsIso f.1 := Functor.map_isIso
      ((closedPart D D').ι ⋙ CategoryTheory.Prod.fst D D') ((projClosed D D').map f)
    have i₂ : IsIso f.2 := Functor.map_isIso
      ((openPart D D').ι ⋙ CategoryTheory.Prod.snd D D') ((projOpen D D').map f)
    exact ⟨⟨(inv f.1, inv f.2), Prod.ext (IsIso.hom_inv_id f.1) (IsIso.hom_inv_id f.2),
      Prod.ext (IsIso.inv_hom_id f.1) (IsIso.inv_hom_id f.2)⟩⟩

end Product

attribute [local instance] HasDerivedCategory.standard

/-- `D(ℤ)`, the derived category of abelian groups (`ℤ`-modules). -/
abbrev DZ : Type 1 := DerivedCategory (ModuleCat.{0} ℤ)

/-- The split stable recollement of `D(ℤ) × D(ℤ)` (the derived category of `ℤ × ℤ`-modules):
closed part `D(ℤ) × 0`, open part `0 × D(ℤ)`, the six functors the projections and inclusions
of the factors. -/
noncomputable def dZ_splitRecollement : StableRecollement (C := DZ × DZ) :=
  splitRecollement DZ DZ

/-- `ℤ[0]`, the group `ℤ` placed in degree `0`, as an object of `D(ℤ)`. -/
noncomputable abbrev intZero : DZ :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `ℤ[0]` is a nonzero object of `D(ℤ)`. -/
theorem not_isZero_single_int : ¬ IsZero intZero := by
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

/-- Non-degeneracy of `dZ_splitRecollement`: its closed part contains the nonzero object
`(ℤ[0], 0)` and its open part the nonzero object `(0, ℤ[0])`. -/
theorem dZ_splitRecollement_nontrivial :
    (∃ X : DZ × DZ, dZ_splitRecollement.C₀ X ∧ ¬ IsZero X) ∧
      ∃ X : DZ × DZ, dZ_splitRecollement.C₁ X ∧ ¬ IsZero X :=
  ⟨⟨(intZero, 0), (isZero_zero DZ :), fun h => not_isZero_single_int ((prod_isZero_iff _).1 h).1⟩,
    ⟨(0, intZero), (isZero_zero DZ :), fun h => not_isZero_single_int ((prod_isZero_iff _).1 h).2⟩⟩

/-- The functor `D(ℚ) ⥤ D(ℤ)` induced by the exact functor restriction of scalars along
`ℤ → ℚ` is right t-exact for the canonical t-structures: it carries a complex concentrated in
degrees `≤ 0` to one. -/
theorem restrictScalars_mapDerivedCategory_isRightTExact :
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).mapDerivedCategory.IsRightTExact
      DerivedCategory.TStructure.t DerivedCategory.TStructure.t where
  le_zero X := by
    rintro ⟨K, e, hK⟩
    let F := ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)
    exact ⟨(F.mapHomologicalComplex _).obj K,
      F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K,
      (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff (K := K) F 0).2 hK⟩

end QT.Witnesses.AlgebraicTopology.Quasicategory.TStructure
