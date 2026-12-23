import Canon.RepresentationTheory.Soergel.Rouquier
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Subcategory

open CategoryTheory MonoidalCategory Limits

namespace HomotopyCategory.Bounded.InducedMonoidal

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C] (S : InducedMonoidal C)

/-- The product `[f] ⊗ [g]` of the class of a null-homotopic chain map `f` with the class of any
chain map `g` is zero.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
theorem tensorHom_hom_eq_zero_of_homotopy {K K' L L' : HomotopyCategory.Bounded C}
    [HomologicalComplex.HasTensor K.obj.as L.obj.as]
    [HomologicalComplex.HasTensor K'.obj.as L'.obj.as]
    {f : K.obj.as ⟶ K'.obj.as} (hf : Homotopy f 0) (g : L.obj.as ⟶ L'.obj.as) :
    letI := S.monoidal
    (ObjectProperty.homMk (X := K) (Y := K')
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) ⊗ₘ
      ObjectProperty.homMk (X := L) (Y := L')
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g)).hom = 0 := by
  let _ := S.monoidal
  have h0 : HomologicalComplex.mapBifunctorMap (0 : K.obj.as ⟶ K'.obj.as) g (curriedTensor C)
      (ComplexShape.up ℤ) = 0 := by
    ext n i j hij
    simp [HomologicalComplex.ι_mapBifunctorMap]
  have h := S.tensorObjIso_natural f g
  rw [HomotopyCategory.eq_of_homotopy _ _
      (HomologicalComplex.mapBifunctorMapHomotopy₁ hf g _ _), h0, Functor.map_zero,
    Limits.comp_zero] at h
  simpa using (cancel_mono (S.tensorObjIso K' L').hom).1 (h.trans Limits.zero_comp.symm)

/-- The product `FG` of two complexes concentrated in degree `0` is the class of `F⁰ ⊗ G⁰` placed
in degree `0`.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
theorem tensorObj_iso_single_zero (K L : HomotopyCategory.Bounded C)
    [HomologicalComplex.HasTensor K.obj.as L.obj.as]
    [CochainComplex.IsStrictlyGE K.obj.as 0] [CochainComplex.IsStrictlyLE K.obj.as 0]
    [CochainComplex.IsStrictlyGE L.obj.as 0] [CochainComplex.IsStrictlyLE L.obj.as 0] :
    letI := S.monoidal
    Nonempty ((K ⊗ L).obj ≅ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj
        (K.obj.as.X 0 ⊗ L.obj.as.X 0))) := by
  let _ := S.monoidal
  set T := HomologicalComplex.tensorObj K.obj.as L.obj.as
  have hK (i : ℤ) (hi : i ≠ 0) : IsZero (K.obj.as.X i) := by
    rcases lt_or_gt_of_ne hi with h | h
    exacts [CochainComplex.isZero_of_isStrictlyGE K.obj.as 0 i h,
      CochainComplex.isZero_of_isStrictlyLE K.obj.as 0 i h]
  have hL (j : ℤ) (hj : j ≠ 0) : IsZero (L.obj.as.X j) := by
    rcases lt_or_gt_of_ne hj with h | h
    exacts [CochainComplex.isZero_of_isStrictlyGE L.obj.as 0 j h,
      CochainComplex.isZero_of_isStrictlyLE L.obj.as 0 j h]
  have hKL (i j : ℤ) (h : i ≠ 0 ∨ j ≠ 0) :
      IsZero (((curriedTensor C).obj (K.obj.as.X i)).obj (L.obj.as.X j)) := by
    change IsZero (K.obj.as.X i ⊗ L.obj.as.X j)
    rcases h with hi | hj
    · rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (hK i hi).eq_zero_of_src (𝟙 _),
        MonoidalPreadditive.zero_whiskerRight]
    · rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (hL j hj).eq_zero_of_src (𝟙 _),
        MonoidalPreadditive.whiskerLeft_zero]
  have hT (n : ℤ) (hn : n ≠ 0) : IsZero (T.X n) := by
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij ↦ ?_
    have hij' : i + j = n := hij
    exact (hKL i j (by omega)).eq_of_src _ _
  have : CochainComplex.IsStrictlyGE T 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦ hT n (by omega)
  have : CochainComplex.IsStrictlyLE T 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn ↦ hT n (by omega)
  obtain ⟨M, ⟨e⟩⟩ := CochainComplex.exists_iso_single T 0
  have e₀ : K.obj.as.X 0 ⊗ L.obj.as.X 0 ≅ T.X 0 :=
    { hom := HomologicalComplex.ιTensorObj K.obj.as L.obj.as 0 0 0 (add_zero 0)
      inv := HomologicalComplex.mapBifunctorDesc fun i j hij ↦
        if hi : i = 0 then
          (K.obj.as.XIsoOfEq hi).hom ⊗ₘ
            (L.obj.as.XIsoOfEq (show j = 0 by have : i + j = 0 := hij; omega)).hom
        else 0
      hom_inv_id := by
        rw [HomologicalComplex.ι_mapBifunctorDesc, dif_pos rfl]
        simp
      inv_hom_id := by
        refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij ↦ ?_
        have hij' : i + j = 0 := hij
        by_cases hi : i = 0
        · obtain rfl := hi
          obtain rfl : j = 0 := by omega
          rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, dif_pos rfl]
          simp only [Iso.refl_hom, HomologicalComplex.XIsoOfEq_rfl, id_tensorHom_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact (hKL i j (Or.inl hi)).eq_of_src _ _ }
  exact ⟨S.tensorObjIso K L ≪≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso
    (e ≪≫ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).mapIso
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm ≪≫
        (HomologicalComplex.eval C (ComplexShape.up ℤ) 0).mapIso e.symm ≪≫ e₀.symm))⟩

/-- Whiskering `F ◁ [g]` by the class of a chain map is the class of `𝟙_F ⊗ g` on total complexes.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
theorem whiskerLeft_quotient_map (K L L' : HomotopyCategory.Bounded C)
    [HomologicalComplex.HasTensor K.obj.as L.obj.as]
    [HomologicalComplex.HasTensor K.obj.as L'.obj.as] (g : L.obj.as ⟶ L'.obj.as) :
    letI := S.monoidal
    (K ◁ ObjectProperty.homMk (X := L) (Y := L')
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g)).hom ≫
        (S.tensorObjIso K L').hom =
      (S.tensorObjIso K L).hom ≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (HomologicalComplex.tensorHom (𝟙 K.obj.as) g) := by
  have e : ObjectProperty.homMk (X := K) (Y := K)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (𝟙 K.obj.as)) = 𝟙 K := by
    ext
    exact (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_id K.obj.as
  simpa only [e, @id_tensorHom _ _ S.monoidal] using S.tensorObjIso_natural (𝟙 K.obj.as) g

/-- The inverse left unitor `F ≅ 𝟙F` is the class of the inverse chain-level left unitor,
transported along any chain-level lift `v` of the inverse of `tensorUnitIso` and `tensorObjIso`.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
theorem leftUnitor_inv_hom
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    (K : HomotopyCategory.Bounded C)
    [HomologicalComplex.HasTensor
      (@MonoidalCategoryStruct.tensorUnit _ _ S.monoidal.toMonoidalCategoryStruct).obj.as
      K.obj.as]
    (v : HomologicalComplex.tensorUnit C (ComplexShape.up ℤ) ⟶
      (@MonoidalCategoryStruct.tensorUnit _ _ S.monoidal.toMonoidalCategoryStruct).obj.as)
    (hv : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map v = S.tensorUnitIso.inv) :
    letI := S.monoidal
    (λ_ K).inv.hom = (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((HomologicalComplex.leftUnitor K.obj.as).inv ≫
          HomologicalComplex.tensorHom v (𝟙 K.obj.as)) ≫ (S.tensorObjIso _ K).inv := by
  let _ := S.monoidal
  let u : (𝟙_ (HomotopyCategory.Bounded C)).obj.as ⟶
      HomologicalComplex.tensorUnit C (ComplexShape.up ℤ) := Quot.out S.tensorUnitIso.hom
  have hu : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u = S.tensorUnitIso.hom :=
    HomotopyCategory.quotient_map_out _
  have huv : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (u ≫ v) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (𝟙 _) := by
    rw [Functor.map_comp, hu, hv, (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_id]
    exact S.tensorUnitIso.hom_inv_id
  have hcomp : HomologicalComplex.tensorHom u (𝟙 K.obj.as) ≫
      HomologicalComplex.tensorHom v (𝟙 K.obj.as) =
        HomologicalComplex.mapBifunctorMap (u ≫ v) (𝟙 K.obj.as) (curriedTensor C)
          (ComplexShape.up ℤ) := by
    ext n i j hij
    simp [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap]
  have hid : HomologicalComplex.mapBifunctorMap (𝟙 _) (𝟙 K.obj.as) (curriedTensor C)
      (ComplexShape.up ℤ) =
      𝟙 (HomologicalComplex.tensorObj (𝟙_ (HomotopyCategory.Bounded C)).obj.as K.obj.as) := by
    ext n i j hij
    simp [HomologicalComplex.ι_mapBifunctorMap]
  have hh : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (HomologicalComplex.mapBifunctorMap (u ≫ v) (𝟙 K.obj.as) (curriedTensor C)
        (ComplexShape.up ℤ)) = 𝟙 _ := by
    rw [HomotopyCategory.eq_of_homotopy _ _ (HomologicalComplex.mapBifunctorMapHomotopy₁
      (HomotopyCategory.homotopyOfEq _ _ huv) _ _ _), hid,
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_id]
  refine ((ObjectProperty.ι _).mapIso (λ_ K)).inv_ext ?_
  change (λ_ K).hom.hom ≫ _ = _
  have key : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (HomologicalComplex.tensorHom u (𝟙 K.obj.as) ≫
        (HomologicalComplex.leftUnitor K.obj.as).hom) ≫
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((HomologicalComplex.leftUnitor K.obj.as).inv ≫
          HomologicalComplex.tensorHom v (𝟙 K.obj.as)) = 𝟙 _ := by
    rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, hcomp, hh]
  rw [S.leftUnitor_hom_hom K u hu]
  exact (Category.assoc _ _ _).trans ((congrArg ((S.tensorObjIso _ K).hom ≫ ·)
    ((reassoc_of% key) _)).trans (S.tensorObjIso _ K).hom_inv_id)

end HomotopyCategory.Bounded.InducedMonoidal

namespace HomotopyCategory.Bounded.InducedMonoidal.ModuleCatModel

variable (R : Type) [CommRing R]

/-- Tensoring on the right with a fixed `R`-module, as the flip of `curriedTensor`, is isomorphic
(by the braiding) to tensoring on the left. -/
noncomputable def flipTensorIso (X : ModuleCat.{0} R) :
    (curriedTensor (ModuleCat.{0} R)).flip.obj X ≅ (curriedTensor (ModuleCat.{0} R)).obj X :=
  NatIso.ofComponents (fun Y ↦ β_ Y X)
    (fun f ↦ by simp [BraidedCategory.braiding_naturality_left])

/-- Tensoring on the right with a fixed `R`-module preserves colimits. -/
scoped instance preservesColimitsOfSize_flipTensor (X : ModuleCat.{0} R) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).flip.obj X) :=
  preservesColimits_of_natIso (flipTensorIso R X).symm

/-- The quotient functor from cochain complexes of `R`-modules to their homotopy category. -/
noncomputable abbrev Q : CochainComplex (ModuleCat.{0} R) ℤ ⥤
    HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)

variable {R}

/-- The tensor product of chain maps respects homotopy in each variable. -/
theorem quotient_map_tensorHom_eq {K K' L L' : CochainComplex (ModuleCat.{0} R) ℤ}
    {f f' : K ⟶ K'} {g g' : L ⟶ L'} (hf : (Q R).map f = (Q R).map f')
    (hg : (Q R).map g = (Q R).map g') : (Q R).map (f ⊗ₘ g) = (Q R).map (f' ⊗ₘ g') :=
  HomotopyCategory.eq_of_homotopy _ _
    ((HomologicalComplex.mapBifunctorMapHomotopy₁
        (HomotopyCategory.homotopyOfEq _ _ hf) g _ _).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ f'
        (HomotopyCategory.homotopyOfEq _ _ hg) _ _))

variable (R) in
/-- The tensor product on the homotopy category of complexes of `R`-modules, on representatives:
`[K] ⊗ [L] = [Tot(K ⊗ L)]`, `[f] ⊗ [g] = [f ⊗ g]`. -/
noncomputable scoped instance homotopyMonoidalStruct :
    MonoidalCategoryStruct (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) where
  tensorObj X Y := (Q R).obj (X.as ⊗ Y.as)
  tensorHom f g := (Q R).map (Quot.out f ⊗ₘ Quot.out g)
  whiskerLeft X _ _ g := (Q R).map (𝟙 X.as ⊗ₘ Quot.out g)
  whiskerRight f Y := (Q R).map (Quot.out f ⊗ₘ 𝟙 Y.as)
  tensorUnit := (Q R).obj (𝟙_ _)
  associator X Y Z := (Q R).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (Q R).mapIso (λ_ X.as)
  rightUnitor X := (Q R).mapIso (ρ_ X.as)

/-- The tensor product of classes of chain maps is the class of their tensor product. -/
theorem tensorHom_quotient_map
    {X X' Y Y' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X.as ⟶ X'.as) (g : Y.as ⟶ Y'.as) :
    ((Q R).map f : X ⟶ X') ⊗ₘ ((Q R).map g : Y ⟶ Y') = (Q R).map (f ⊗ₘ g) :=
  quotient_map_tensorHom_eq (HomotopyCategory.quotient_map_out _)
    (HomotopyCategory.quotient_map_out _)

/-- Left whiskering of the class of a chain map is the class of the whiskered chain map. -/
theorem whiskerLeft_quotient_map (X : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ))
    {Y Y' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)} (g : Y.as ⟶ Y'.as) :
    X ◁ ((Q R).map g : Y ⟶ Y') = (Q R).map (X.as ◁ g) :=
  quotient_map_tensorHom_eq rfl (HomotopyCategory.quotient_map_out _)

/-- Right whiskering of the class of a chain map is the class of the whiskered chain map. -/
theorem whiskerRight_quotient_map
    {X X' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X.as ⟶ X'.as) (Y : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    ((Q R).map f : X ⟶ X') ▷ Y = (Q R).map (f ▷ Y.as) :=
  quotient_map_tensorHom_eq (HomotopyCategory.quotient_map_out _) rfl

/-- The identity of a class is the class of the identity chain map. -/
theorem id_eq_quotient_map (X : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    𝟙 X = (Q R).map (𝟙 X.as) :=
  ((Q R).map_id X.as).symm

/-- Every morphism of the homotopy category is the class of a chain map. -/
theorem exists_quotient_map {X Y : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X ⟶ Y) : ∃ a : X.as ⟶ Y.as, ((Q R).map a : X ⟶ Y) = f :=
  ⟨Quot.out f, HomotopyCategory.quotient_map_out f⟩

variable (R) in
/-- The homotopy category of complexes of `R`-modules is monoidal, every law being the class of
the corresponding law for complexes. -/
noncomputable scoped instance homotopyMonoidal :
    MonoidalCategory (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) where
  tensorHom_def f g := by
    obtain ⟨f, rfl⟩ := exists_quotient_map f
    obtain ⟨g, rfl⟩ := exists_quotient_map g
    erw [tensorHom_quotient_map, whiskerRight_quotient_map, whiskerLeft_quotient_map,
      ← Functor.map_comp, tensorHom_def]
  id_tensorHom_id X Y := by
    erw [id_eq_quotient_map X, id_eq_quotient_map Y, tensorHom_quotient_map, id_tensorHom_id]
    rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    obtain ⟨f₁, rfl⟩ := exists_quotient_map f₁
    obtain ⟨f₂, rfl⟩ := exists_quotient_map f₂
    obtain ⟨g₁, rfl⟩ := exists_quotient_map g₁
    obtain ⟨g₂, rfl⟩ := exists_quotient_map g₂
    erw [tensorHom_quotient_map, tensorHom_quotient_map, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, tensorHom_quotient_map, tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := by
    erw [id_eq_quotient_map Y, whiskerLeft_quotient_map, whiskerLeft_id]
    rfl
  id_whiskerRight X Y := by
    erw [id_eq_quotient_map X, whiskerRight_quotient_map, id_whiskerRight]
    rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    obtain ⟨f₁, rfl⟩ := exists_quotient_map f₁
    obtain ⟨f₂, rfl⟩ := exists_quotient_map f₂
    obtain ⟨f₃, rfl⟩ := exists_quotient_map f₃
    erw [tensorHom_quotient_map f₁ f₂, tensorHom_quotient_map f₂ f₃,
      tensorHom_quotient_map (X := X₁ ⊗ X₂) (X' := Y₁ ⊗ Y₂) (f₁ ⊗ₘ f₂) f₃,
      tensorHom_quotient_map (Y := X₂ ⊗ X₃) (Y' := Y₂ ⊗ Y₃) f₁ (f₂ ⊗ₘ f₃)]
    exact ((Q R).map_comp _ _).symm.trans
      (((Q R).congr_map (associator_naturality f₁ f₂ f₃)).trans ((Q R).map_comp _ _))
  leftUnitor_naturality f := by
    obtain ⟨f, rfl⟩ := exists_quotient_map f
    erw [whiskerLeft_quotient_map]
    exact ((Q R).map_comp _ _).symm.trans
      (((Q R).congr_map (leftUnitor_naturality f)).trans ((Q R).map_comp _ _))
  rightUnitor_naturality f := by
    obtain ⟨f, rfl⟩ := exists_quotient_map f
    erw [whiskerRight_quotient_map]
    exact ((Q R).map_comp _ _).symm.trans
      (((Q R).congr_map (rightUnitor_naturality f)).trans ((Q R).map_comp _ _))
  pentagon W X Y Z := by
    change (Q R).map _ ▷ _ ≫ (Q R).map _ ≫ _ ◁ (Q R).map _ = (Q R).map _ ≫ (Q R).map _
    erw [whiskerRight_quotient_map, whiskerLeft_quotient_map, ← Functor.map_comp]
    exact (Q R).congr_map (pentagon W.as X.as Y.as Z.as)
  triangle X Y := by
    change (Q R).map _ ≫ _ ◁ (Q R).map _ = (Q R).map _ ▷ _
    erw [whiskerRight_quotient_map, whiskerLeft_quotient_map, ← Functor.map_comp]
    exact (Q R).congr_map (triangle X.as Y.as)

/-- A tensor product of `R`-modules with a zero left factor is zero. -/
theorem isZero_tensor_left {X : ModuleCat.{0} R} (hX : IsZero X) (Y : ModuleCat.{0} R) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_zero_of_src (𝟙 X),
    MonoidalPreadditive.zero_whiskerRight]

/-- A tensor product of `R`-modules with a zero right factor is zero. -/
theorem isZero_tensor_right (X : ModuleCat.{0} R) {Y : ModuleCat.{0} R} (hY : IsZero Y) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hY.eq_zero_of_src (𝟙 Y),
    MonoidalPreadditive.whiskerLeft_zero]

/-- The total tensor complex vanishes in degree `n` when every summand `K^i ⊗ L^j`,
`i + j = n`, has a vanishing factor. -/
theorem isZero_tensorObj_X (K L : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ)
    (h : ∀ i j, i + j = n → IsZero (K.X i) ∨ IsZero (L.X j)) : IsZero ((K ⊗ L).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij ↦ ?_
  apply IsZero.eq_of_src
  rcases h i j hij with hK | hL
  · exact isZero_tensor_left hK _
  · exact isZero_tensor_right _ hL

/-- The total tensor complex of two bounded complexes is bounded. -/
theorem bounded_tensorObj {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : CochainComplex.bounded _ K) (hL : CochainComplex.bounded _ L) :
    CochainComplex.bounded _ (K ⊗ L) := by
  obtain ⟨a, b, hKa, hKb⟩ := hK
  obtain ⟨a', b', hLa, hLb⟩ := hL
  refine ⟨a + a', b + b', (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦ ?_,
    (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn ↦ ?_⟩
  · refine isZero_tensorObj_X K L n fun i j hij ↦ ?_
    by_cases hi : i < a
    · exact Or.inl (K.isZero_of_isStrictlyGE a i hi)
    · exact Or.inr (L.isZero_of_isStrictlyGE a' j (by omega))
  · refine isZero_tensorObj_X K L n fun i j hij ↦ ?_
    by_cases hi : b < i
    · exact Or.inl (K.isZero_of_isStrictlyLE b i hi)
    · exact Or.inr (L.isZero_of_isStrictlyLE b' j (by omega))

/-- Bounded complexes of `R`-modules are closed under the total tensor product and contain the
unit, so `K^b(R-Mod)` inherits the monoidal structure. -/
scoped instance bounded_isMonoidal : (HomotopyCategory.bounded (ModuleCat.{0} R)).IsMonoidal where
  prop_unit := ⟨0, 0,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
  prop_tensor _ _ hK hL := bounded_tensorObj hK hL

end HomotopyCategory.Bounded.InducedMonoidal.ModuleCatModel

namespace HomotopyCategory.Bounded.InducedMonoidal

open ModuleCatModel

variable (R : Type) [CommRing R]

/-- The monoidal structure on `K^b(R-Mod)` induced from the tensor product of `R`-modules: the
product of two bounded complexes is the class of their total tensor complex, the unit is `R` in
degree `0`, and associator and unitors are the classes of those of complexes.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
noncomputable def inducedMonoidalModuleCat_prepWitness :
    HomotopyCategory.Bounded.InducedMonoidal (ModuleCat.{0} R) where
  monoidal := inferInstance
  tensorObjIso _ _ := Iso.refl _
  tensorObjIso_natural f g := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact tensorHom_quotient_map f g
  tensorUnitIso := Iso.refl _
  leftUnitor_hom_hom K _ u hu := by
    have hu' : (Q R).map u = (Q R).map (𝟙 _) := hu.trans ((Q R).map_id _).symm
    rw [Iso.refl_hom, Category.id_comp, Functor.map_comp]
    erw [quotient_map_tensorHom_eq (g := 𝟙 K.obj.as) (g' := 𝟙 K.obj.as) hu' rfl,
      id_tensorHom_id, (Q R).map_id, Category.id_comp]
    rfl
  rightUnitor_hom_hom K _ u hu := by
    have hu' : (Q R).map u = (Q R).map (𝟙 _) := hu.trans ((Q R).map_id _).symm
    rw [Iso.refl_hom, Category.id_comp, Functor.map_comp]
    erw [quotient_map_tensorHom_eq (f := 𝟙 K.obj.as) (f' := 𝟙 K.obj.as) rfl hu',
      id_tensorHom_id, (Q R).map_id, Category.id_comp]
    rfl
  associator_hom_hom K L M _ _ _ _ _ _ _ _ a ha b hb := by
    have ha' : (Q R).map a = (Q R).map (𝟙 _) := ha.trans ((Q R).map_id _).symm
    have hb' : (Q R).map b = (Q R).map (𝟙 _) := hb.trans ((Q R).map_id _).symm
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp, Functor.map_comp]
    erw [quotient_map_tensorHom_eq (f := 𝟙 K.obj.as) (f' := 𝟙 K.obj.as) rfl hb',
      quotient_map_tensorHom_eq (g := 𝟙 M.obj.as) (g' := 𝟙 M.obj.as) ha' rfl,
      id_tensorHom_id, id_tensorHom_id, (Q R).map_id, (Q R).map_id, Category.id_comp,
      Category.comp_id]
    rfl

end HomotopyCategory.Bounded.InducedMonoidal

namespace HomotopyCategory.Bounded

/-- **Model.** The induced monoidal structure on the bounded homotopy category `K^b(ℚ-Mod)` of
complexes of `ℚ`-vector spaces: `FG = [Tot(F ⊗ G)]`, unit `ℚ` in degree `0`. A copy of the
model `kbQ`.
Catalogue: rt-con-monoidal-structure-k-b-induced-b. -/
noncomputable def kbQ_prepWitness : InducedMonoidal (ModuleCat.{0} ℚ) :=
  InducedMonoidal.inducedMonoidalModuleCat_prepWitness ℚ

end HomotopyCategory.Bounded
