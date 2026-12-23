import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Localization
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts

universe v u

open CategoryTheory Limits ZeroObject Pretriangulated

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Localization

/-- `K(ℚ)`: the homotopy category of cochain complexes of `ℚ`-vector spaces. -/
abbrev KQ : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

section Product

variable (C : Type u) [Category.{v} C] (D : Type u) [Category.{v} D]

/-- The componentwise preadditive structure on `C × D`. -/
instance prodPreadditive [Preadditive C] [Preadditive D] : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {C D} [Preadditive C] [Preadditive D]

omit [Preadditive C] [Preadditive D] in
theorem isZero_prod {X : C × D} (h₁ : IsZero X.1) (h₂ : IsZero X.2) : IsZero X where
  unique_to Y := ⟨⟨⟨(h₁.to_ Y.1, h₂.to_ Y.2)⟩,
    fun _ => Prod.ext (h₁.eq_of_src _ _) (h₂.eq_of_src _ _)⟩⟩
  unique_from Y := ⟨⟨⟨(h₁.from_ Y.1, h₂.from_ Y.2)⟩,
    fun _ => Prod.ext (h₁.eq_of_tgt _ _) (h₂.eq_of_tgt _ _)⟩⟩

theorem isZero_fst {X : C × D} (h : IsZero X) : IsZero X.1 :=
  (IsZero.iff_id_eq_zero _).2 (congrArg Prod.fst ((IsZero.iff_id_eq_zero _).1 h))

theorem isZero_snd {X : C × D} (h : IsZero X) : IsZero X.2 :=
  (IsZero.iff_id_eq_zero _).2 (congrArg Prod.snd ((IsZero.iff_id_eq_zero _).1 h))

instance prodHasZeroObject [HasZeroObject C] [HasZeroObject D] : HasZeroObject (C × D) :=
  ⟨⟨(0, 0), isZero_prod (isZero_zero C) (isZero_zero D)⟩⟩

variable [HasShift C ℤ] [HasShift D ℤ]

/-- The componentwise shift on `C × D`. -/
noncomputable instance prodHasShift : HasShift (C × D) ℤ :=
  hasShiftMk (C × D) ℤ
    { F := fun n => (shiftFunctor C n).prod (shiftFunctor D n)
      zero := NatIso.ofComponents (fun X => Iso.prod ((shiftFunctorZero C ℤ).app X.1)
        ((shiftFunctorZero D ℤ).app X.2)) (fun f => Prod.ext (by simp) (by simp))
      add := fun n m => NatIso.ofComponents (fun X => Iso.prod ((shiftFunctorAdd C n m).app X.1)
        ((shiftFunctorAdd D n m).app X.2)) (fun f => Prod.ext (by simp) (by simp))
      assoc_hom_app := fun m₁ m₂ m₃ X => Prod.ext
        (by simp [shiftFunctorAdd_assoc_hom_app, shiftFunctorAdd', eqToHom_app])
        (by simp [shiftFunctorAdd_assoc_hom_app, shiftFunctorAdd', eqToHom_app])
      zero_add_hom_app := fun n X => Prod.ext
        (by simp [shiftFunctorAdd_zero_add_hom_app])
        (by simp [shiftFunctorAdd_zero_add_hom_app])
      add_zero_hom_app := fun n X => Prod.ext
        (by simp [shiftFunctorAdd_add_zero_hom_app])
        (by simp [shiftFunctorAdd_add_zero_hom_app]) }

omit [Preadditive C] [Preadditive D] in
theorem prod_shift_map_fst (n : ℤ) {X Y : C × D} (f : X ⟶ Y) : (f⟦n⟧').1 = f.1⟦n⟧' := rfl

omit [Preadditive C] [Preadditive D] in
theorem prod_shift_map_snd (n : ℤ) {X Y : C × D} (f : X ⟶ Y) : (f⟦n⟧').2 = f.2⟦n⟧' := rfl

instance prod_shiftFunctor_additive [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] (n : ℤ) : (shiftFunctor (C × D) n).Additive where
  map_add {_ _ f g} := Prod.ext ((shiftFunctor C n).map_add (f := f.1) (g := g.1))
    ((shiftFunctor D n).map_add (f := f.2) (g := g.2))

/-- The first component of a triangle in `C × D`. -/
@[simps!]
def triangleFst (T : Triangle (C × D)) : Triangle C := Triangle.mk T.mor₁.1 T.mor₂.1 T.mor₃.1

/-- The second component of a triangle in `C × D`. -/
@[simps!]
def triangleSnd (T : Triangle (C × D)) : Triangle D := Triangle.mk T.mor₁.2 T.mor₂.2 T.mor₃.2

/-- The first component of an isomorphism of triangles in `C × D`. -/
noncomputable def triangleFstIso {T T' : Triangle (C × D)} (e : T ≅ T') :
    triangleFst T ≅ triangleFst T' :=
  Triangle.isoMk _ _ ((CategoryTheory.Prod.fst C D).mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.fst C D).mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.fst C D).mapIso (Triangle.π₃.mapIso e))
    (congrArg Prod.fst e.hom.comm₁) (congrArg Prod.fst e.hom.comm₂)
    (congrArg Prod.fst e.hom.comm₃)

/-- The second component of an isomorphism of triangles in `C × D`. -/
noncomputable def triangleSndIso {T T' : Triangle (C × D)} (e : T ≅ T') :
    triangleSnd T ≅ triangleSnd T' :=
  Triangle.isoMk _ _ ((CategoryTheory.Prod.snd C D).mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.snd C D).mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.snd C D).mapIso (Triangle.π₃.mapIso e))
    (congrArg Prod.snd e.hom.comm₁) (congrArg Prod.snd e.hom.comm₂)
    (congrArg Prod.snd e.hom.comm₃)

variable [HasZeroObject C] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]

/-- `C × D` is pretriangulated: a triangle is distinguished when both components are. -/
noncomputable instance prodPretriangulated : Pretriangulated (C × D) where
  distinguishedTriangles := fun T => triangleFst T ∈ distTriang C ∧ triangleSnd T ∈ distTriang D
  isomorphic_distinguished T₁ h T₂ e :=
    ⟨isomorphic_distinguished _ h.1 _ (triangleFstIso e),
      isomorphic_distinguished _ h.2 _ (triangleSndIso e)⟩
  contractible_distinguished X := by
    have h0 : IsZero (contractibleTriangle X).obj₃ := isZero_zero _
    refine ⟨isomorphic_distinguished _ (contractible_distinguished X.1) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
          ((isZero_fst h0).iso (isZero_zero C))
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero C).eq_of_tgt _ _) ((isZero_fst h0).eq_of_src _ _)),
      isomorphic_distinguished _ (contractible_distinguished X.2) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
          ((isZero_snd h0).iso (isZero_zero D))
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((isZero_zero D).eq_of_tgt _ _) ((isZero_snd h0).eq_of_src _ _))⟩
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z₁, g₁, h₁, H₁⟩ := distinguished_cocone_triangle f.1
    obtain ⟨Z₂, g₂, h₂, H₂⟩ := distinguished_cocone_triangle f.2
    exact ⟨(Z₁, Z₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩
  rotate_distinguished_triangle T :=
    and_congr (rotate_distinguished_triangle (triangleFst T))
      (rotate_distinguished_triangle (triangleSnd T))
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c₁, hc₁, hc₁'⟩ := complete_distinguished_triangle_morphism _ _ h₁.1 h₂.1 a.1 b.1
      (congrArg Prod.fst comm)
    obtain ⟨c₂, hc₂, hc₂'⟩ := complete_distinguished_triangle_morphism _ _ h₁.2 h₂.2 a.2 b.2
      (congrArg Prod.snd comm)
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂, Prod.ext hc₁' hc₂'⟩

/-- The full subcategory `C × 0 ⊂ C × D`: the objects with zero second component. -/
def firstFactor : ObjectProperty (C × D) := fun X => IsZero X.2

/-- `C × 0` is a thick subcategory of `C × D`. -/
instance firstFactor_isThick : (firstFactor (C := C) (D := D)).IsThick where
  exists_zero := ⟨(0, 0), isZero_prod (isZero_zero C) (isZero_zero D), isZero_zero D⟩
  isStableUnderShiftBy n := ⟨fun X hX => (shiftFunctor D n).map_isZero hX⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (Triangle.isZero₂_of_isZero₁₃ (triangleSnd T) hT.2 h₁ h₃)
  of_iso e hX := (show IsZero _ from hX).of_iso ((CategoryTheory.Prod.snd C D).mapIso e).symm
  of_retract {X Y} r hY := (IsZero.iff_id_eq_zero X.2).2 (by
    have hr : r.i.2 ≫ r.r.2 = 𝟙 X.2 := congrArg Prod.snd r.retract
    rw [← hr, (show IsZero Y.2 from hY).eq_of_src r.r.2 0, comp_zero])

/-- The hom bijection `Hom((X.1, 0), Y) ≃ Hom(X, Y)` for `Y ∈ C × 0`. -/
noncomputable def firstFactorHomEquiv (X : C × D)
    (Y : (firstFactor (C := C) (D := D)).FullSubcategory) :
    ((⟨(X.1, 0), isZero_zero D⟩ : (firstFactor (C := C) (D := D)).FullSubcategory) ⟶ Y) ≃
      (X ⟶ (firstFactor (C := C) (D := D)).ι.obj Y) where
  toFun g := ((firstFactor.ι.map g).1, 0)
  invFun f := firstFactor.fullyFaithfulι.preimage (f.1, 0)
  left_inv g := firstFactor.fullyFaithfulι.map_injective (by
    rw [Functor.FullyFaithful.map_preimage]
    exact Prod.ext rfl ((isZero_zero D).eq_of_src _ _))
  right_inv f := by
    change ((firstFactor.ι.map (firstFactor.fullyFaithfulι.preimage
      (X := ⟨(X.1, 0), isZero_zero D⟩) (Y := Y) (f.1, 0))).1, 0) = f
    rw [Functor.FullyFaithful.map_preimage]
    exact Prod.ext rfl ((show IsZero Y.obj.2 from Y.property).eq_of_tgt _ _)

/-- The inclusion `C × 0 ⊂ C × D` has the left adjoint `X ↦ (X.1, 0)`. -/
noncomputable def firstFactorAdjunction :
    Adjunction.leftAdjointOfEquiv firstFactorHomEquiv (fun X Y Y' g h => Prod.ext
      (by simp [firstFactorHomEquiv]) (by simp [firstFactorHomEquiv])) ⊣
      (firstFactor (C := C) (D := D)).ι :=
  Adjunction.adjunctionOfEquivLeft _ _

omit [Preadditive C] [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] in
/-- `C × 0` is closed under all colimits that exist in `C × D`. -/
theorem firstFactor_isClosedUnderColimitsOfShape (J : Type*) [Category J] :
    (firstFactor (C := C) (D := D)).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    have e : ((𝟙 X.1, 𝟙 X.2) : X ⟶ X) = (𝟙 X.1, 0) :=
      h.isColimit.hom_ext fun j => Prod.ext rfl ((h.prop_diag_obj j).eq_of_src _ _)
    exact (IsZero.iff_id_eq_zero X.2).2 (congrArg Prod.snd e)

/-- `⊥(C × 0) ⇄ C × D ⇄ C × 0` is a short exact sequence of triangulated categories. -/
theorem firstFactor_isLeftAdmissibleShortExact :
    (firstFactor (C := C) (D := D)).IsLeftAdmissibleShortExact where
  isThick := firstFactor_isThick
  isRightAdjoint := ⟨_, ⟨firstFactorAdjunction⟩⟩
  isClosedUnderCoproducts _ := firstFactor_isClosedUnderColimitsOfShape _

end Product

/-- `K(ℚ) × 0 ⊂ K(ℚ) × K(ℚ)` is left admissible: the inclusion has the left adjoint
`(X, Y) ↦ (X, 0)`, and the decomposition `K(ℚ) × K(ℚ) = ⟨0 × K(ℚ), K(ℚ) × 0⟩` is semiorthogonal.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem firstFactor_KQ_isLeftAdmissible :
    (firstFactor (C := KQ) (D := KQ)).IsLeftAdmissible :=
  firstFactor_isLeftAdmissibleShortExact.toIsLeftAdmissible

/-- `0 × K(ℚ) ⇄ K(ℚ) × K(ℚ) ⇄ K(ℚ) × 0` is a short exact sequence of triangulated categories:
`K(ℚ) × 0` is left admissible and closed under direct sums.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
theorem firstFactor_KQ_isLeftAdmissibleShortExact :
    (firstFactor (C := KQ) (D := KQ)).IsLeftAdmissibleShortExact :=
  firstFactor_isLeftAdmissibleShortExact

end RT.Witnesses.AlgebraicGeometry.IndCoh.SingularSupport.Localization
