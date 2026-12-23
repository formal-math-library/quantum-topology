import Canon.RepresentationTheory.Soergel.Rouquier
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.CategoryTheory.Monoidal.Subcategory

open CategoryTheory MonoidalCategory Limits

namespace RT.Witnesses.RepresentationTheory.Soergel.Rouquier

variable (R : Type) [CommRing R]

/-- Tensoring on the right with a fixed `R`-module, as the flip of `curriedTensor`, is isomorphic
(by the braiding) to tensoring on the left. -/
noncomputable def flipTensorIso (X : ModuleCat.{0} R) :
    (curriedTensor (ModuleCat.{0} R)).flip.obj X ≅ (curriedTensor (ModuleCat.{0} R)).obj X :=
  NatIso.ofComponents (fun Y ↦ β_ Y X)
    (fun f ↦ by simp [BraidedCategory.braiding_naturality_left])

instance (X : ModuleCat.{0} R) :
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
noncomputable instance homotopyMonoidalStruct :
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
theorem tensorHom_quotient_map {X X' Y Y' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X.as ⟶ X'.as) (g : Y.as ⟶ Y'.as) :
    ((Q R).map f : X ⟶ X') ⊗ₘ ((Q R).map g : Y ⟶ Y') = (Q R).map (f ⊗ₘ g) :=
  quotient_map_tensorHom_eq (HomotopyCategory.quotient_map_out _)
    (HomotopyCategory.quotient_map_out _)

theorem whiskerLeft_quotient_map (X : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ))
    {Y Y' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)} (g : Y.as ⟶ Y'.as) :
    X ◁ ((Q R).map g : Y ⟶ Y') = (Q R).map (X.as ◁ g) :=
  quotient_map_tensorHom_eq rfl (HomotopyCategory.quotient_map_out _)

theorem whiskerRight_quotient_map {X X' : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X.as ⟶ X'.as) (Y : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    ((Q R).map f : X ⟶ X') ▷ Y = (Q R).map (f ▷ Y.as) :=
  quotient_map_tensorHom_eq (HomotopyCategory.quotient_map_out _) rfl

theorem id_eq_quotient_map (X : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    𝟙 X = (Q R).map (𝟙 X.as) :=
  ((Q R).map_id X.as).symm

theorem exists_quotient_map {X Y : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (f : X ⟶ Y) : ∃ a : X.as ⟶ Y.as, ((Q R).map a : X ⟶ Y) = f :=
  ⟨Quot.out f, HomotopyCategory.quotient_map_out f⟩

variable (R) in
/-- The homotopy category of complexes of `R`-modules is monoidal, every law being the class of
the corresponding law for complexes. -/
noncomputable instance homotopyMonoidal :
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

theorem isZero_tensor_left {X : ModuleCat.{0} R} (hX : IsZero X) (Y : ModuleCat.{0} R) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_zero_of_src (𝟙 X),
    MonoidalPreadditive.zero_whiskerRight]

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

instance : (HomotopyCategory.bounded (ModuleCat.{0} R)).IsMonoidal where
  prop_unit := ⟨0, 0,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
  prop_tensor _ _ hK hL := bounded_tensorObj hK hL

variable (R) in
/-- The monoidal structure on `K^b(R-Mod)` induced from the tensor product of `R`-modules: the
product of two bounded complexes is the class of their total tensor complex, the unit is `R` in
degree `0`, and associator and unitors are the classes of those of complexes. -/
noncomputable def inducedMonoidalModuleCat :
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

/-- The monoidal structure on the bounded homotopy category of `ℚ`-modules induced from the
monoidal structure on `ModuleCat ℚ`. -/
noncomputable def kbQ :
    HomotopyCategory.Bounded.InducedMonoidal (ModuleCat.{0} ℚ) :=
  inducedMonoidalModuleCat ℚ

end RT.Witnesses.RepresentationTheory.Soergel.Rouquier
