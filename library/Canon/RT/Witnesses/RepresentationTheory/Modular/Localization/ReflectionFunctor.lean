import Canon.RepresentationTheory.Modular.Localization.ReflectionFunctor
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Limits.FintypeCat

noncomputable section

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.Modular.Localization.ReflectionFunctor

section Enlarged

abbrev Dist : Type := ZMod 3 → ZMod 3

def tilde (μ : ℤ) : Dist →ₐ[ZMod 3] Dist where
  toFun f i := f (i + μ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def aug : Dist →ₐ[ZMod 3] ZMod 3 := Pi.evalAlgHom (ZMod 3) (fun _ => ZMod 3) 0

def uGrading (ν : ℤ) : Submodule (ZMod 3) Dist := if ν = 0 then ⊤ else ⊥

abbrev Carrier : Type := Fin 2 → Polynomial (ZMod 3)

def weightEval : Dist →+* (Fin 2 → ZMod 3) :=
  RingHom.pi fun i => Pi.evalRingHom (fun _ => ZMod 3) (((i : ℕ) : ℤ) : ZMod 3)

def weightSpace (μ : ℤ) : Submodule (ZMod 3) Carrier where
  carrier := {m | ∀ i : Fin 2, ((i : ℕ) : ℤ) ≠ μ → m i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i h := by simp [ha i h, hb i h]
  smul_mem' c _ hm i h := by simp [hm i h]

theorem weightSpace_eq_bot {μ : ℤ} (h : ∀ i : Fin 2, ((i : ℕ) : ℤ) ≠ μ) : weightSpace μ = ⊥ :=
  eq_bot_iff.2 fun _ hm => (Submodule.mem_bot _).2 (funext fun i => hm i (h i))

def polyTwo : EnlargedWeightModuleCat.{0} uGrading (AlgHom.id (ZMod 3) Dist) tilde aug where
  carrier := Carrier
  isModule := Module.compHom Carrier weightEval
  smulCommClass := @SMulCommClass.mk Dist (ZMod 3) Carrier
    ⟨fun b m => weightEval b • m⟩ ⟨fun a m => a • m⟩
    fun b a m => funext fun i => smul_comm (weightEval b i) a (m i)
  algebraMap_smul _ _ := rfl
  grading := weightSpace
  iSupIndep_grading := by
    refine iSupIndep_def.2 fun μ => ?_
    have hle : (⨆ (ν : ℤ) (_ : ν ≠ μ), weightSpace ν) ≤
        ⨅ (i : Fin 2) (_ : ((i : ℕ) : ℤ) = μ), LinearMap.ker (LinearMap.proj i) := by
      refine iSup₂_le fun ν hν => fun m hm => ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj,
        Function.eval]
      intro i hi
      exact hm i (hi ▸ fun h => hν h.symm)
    refine Disjoint.mono_right hle (Submodule.disjoint_def.2 fun m hm hm' => funext fun i => ?_)
    by_cases hi : ((i : ℕ) : ℤ) = μ
    · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hm' i) hi
      simpa using this
    · exact hm i hi
  iSup_grading_eq_top := by
    refine eq_top_iff.2 fun m _ => ?_
    rw [← Finset.univ_sum_single m]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem ((i : ℕ) : ℤ) ?_
    intro i' hi'
    exact Pi.single_eq_of_ne (fun h => hi' (by rw [h])) _
  finite_support := by
    refine (Set.finite_range fun i : Fin 2 => ((i : ℕ) : ℤ)).subset fun μ hμ => ?_
    by_contra h
    exact hμ (weightSpace_eq_bot fun i hi => h ⟨i, hi⟩)
  smul_mem μ ν u hu m hm := by
    show weightEval u • m ∈ weightSpace (μ + ν)
    by_cases hν : ν = 0
    · rw [hν, add_zero]
      exact fun i hi => by simp [hm i hi]
    · rw [show u = 0 by simpa only [uGrading, hν, ↓reduceIte, Submodule.mem_bot] using hu,
        map_zero, zero_smul]
      exact zero_mem _
  weight_smul μ m hm s := funext fun i => by
    show s (((i : ℕ) : ℤ) : ZMod 3) • m i = s (0 + ((μ : ℤ) : ZMod 3)) • m i
    by_cases hi : ((i : ℕ) : ℤ) = μ
    · rw [zero_add, hi]
    · rw [hm i hi, smul_zero, smul_zero]

theorem polyTwo_not_finite : ¬ Module.Finite (ZMod 3) polyTwo.carrier := fun h =>
  have : Module.Finite (ZMod 3) Carrier := h
  Polynomial.not_finite (R := ZMod 3) <|
    Module.Finite.of_surjective (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 =>
      Polynomial (ZMod 3)) 0) fun p => ⟨fun _ => p, rfl⟩

def mulT : EnlargedWeightModuleCat.Hom polyTwo polyTwo where
  hom :=
    { toFun := fun m i => Polynomial.X * m i
      map_add' := fun m m' => funext fun i => mul_add _ (m i) (m' i)
      map_smul' := fun b m => funext fun i => mul_smul_comm (weightEval b i) _ (m i) }
  map_smul_A a m := funext fun i => mul_smul_comm a _ (m i)
  map_grading μ m hm i hi := by
    show Polynomial.X * m i = 0
    rw [hm i hi, mul_zero]

theorem mulT_apply : mulT.hom (show polyTwo.carrier from Pi.single 0 1) =
    (show polyTwo.carrier from Pi.single 0 Polynomial.X) := by
  funext i
  fin_cases i <;> exact show Polynomial.X * _ = _ by simp

end Enlarged

section PiPretriangulated

open Limits Pretriangulated ZeroObject

variable (J : Type) (C : Type*) [Category C]

instance piPreadditive [Preadditive C] : Preadditive (J → C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ j, X j ⟶ Y j))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

variable {J C}

lemma pi_isZero_iff [Preadditive C] (X : J → C) : IsZero X ↔ ∀ j, IsZero (X j) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

instance piHasZeroObject [Preadditive C] [HasZeroObject C] : HasZeroObject (J → C) :=
  ⟨⟨fun _ => 0, (pi_isZero_iff _).2 fun _ => isZero_zero C⟩⟩

def piIso {X Y : J → C} (e : ∀ j, X j ≅ Y j) : X ≅ Y where
  hom j := (e j).hom
  inv j := (e j).inv
  hom_inv_id := funext fun j => (e j).hom_inv_id
  inv_hom_id := funext fun j => (e j).inv_hom_id

lemma pi_comp_apply {X Y Z : J → C} (f : X ⟶ Y) (g : Y ⟶ Z) (j : J) :
    (f ≫ g) j = f j ≫ g j := rfl

lemma pi_eqToHom_apply {X X' : J → C} (h : X = X') (j : J) :
    (eqToHom h : X ⟶ X') j = eqToHom (congrFun h j) := by
  subst h
  rfl

lemma pi_eqToHom_comp_apply {X X' Y : J → C} (h : X = X') (g : X' ⟶ Y) (j : J) :
    (eqToHom h ≫ g) j = eqToHom (congrFun h j) ≫ g j := by
  subst h
  rfl

variable (J C) in
noncomputable def piShiftCore [HasShift C ℤ] : ShiftMkCore (J → C) ℤ where
  F n := Functor.pi fun _ => shiftFunctor C n
  zero := NatIso.ofComponents (fun X => piIso fun j => (shiftFunctorZero C ℤ).app (X j))
    (fun f => funext fun j => (shiftFunctorZero C ℤ).hom.naturality (f j))
  add a b := NatIso.ofComponents (fun X => piIso fun j => (shiftFunctorAdd C a b).app (X j))
    (fun f => funext fun j => (shiftFunctorAdd C a b).hom.naturality (f j))
  assoc_hom_app m₁ m₂ m₃ X := funext fun j => by
    have h := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ (X j)
    simp only [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      Category.assoc] at h
    refine h.trans ?_
    symm
    exact pi_eqToHom_comp_apply _ _ j
  zero_add_hom_app n X := funext fun j => by
    have h := shiftFunctorAdd_zero_add_hom_app n (X j)
    refine h.trans ?_
    symm
    exact pi_eqToHom_comp_apply _ _ j
  add_zero_hom_app n X := funext fun j => by
    have h := shiftFunctorAdd_add_zero_hom_app n (X j)
    refine h.trans ?_
    symm
    exact pi_eqToHom_comp_apply _ _ j

noncomputable instance piHasShift [HasShift C ℤ] : HasShift (J → C) ℤ :=
  hasShiftMk (J → C) ℤ (piShiftCore J C)

@[simp] lemma pi_shift_obj [HasShift C ℤ] (n : ℤ) (X : J → C) (j : J) :
    (shiftFunctor (J → C) n).obj X j = (X j)⟦n⟧ := rfl

@[simp] lemma pi_shift_map [HasShift C ℤ] (n : ℤ) {X Y : J → C} (f : X ⟶ Y) (j : J) :
    (shiftFunctor (J → C) n).map f j = (f j)⟦n⟧' := rfl

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

instance piShiftAdditive (n : ℤ) : (shiftFunctor (J → C) n).Additive where
  map_add := funext fun _ => Functor.map_add _

noncomputable def triAt (T : Triangle (J → C)) (j : J) : Triangle C :=
  Triangle.mk (T.mor₁ j) (T.mor₂ j) (T.mor₃ j)

noncomputable def triAtIso {T₁ T₂ : Triangle (J → C)} (e : T₁ ≅ T₂) (j : J) :
    triAt T₁ j ≅ triAt T₂ j :=
  Triangle.isoMk _ _ (Pi.isoApp (Triangle.π₁.mapIso e) j) (Pi.isoApp (Triangle.π₂.mapIso e) j)
    (Pi.isoApp (Triangle.π₃.mapIso e) j)
    (by exact congrFun e.hom.comm₁ j) (by exact congrFun e.hom.comm₂ j)
    (by exact congrFun e.hom.comm₃ j)

variable [Pretriangulated C]

noncomputable instance piPretriangulated : Pretriangulated (J → C) where
  distinguishedTriangles := {T | ∀ j, triAt T j ∈ distTriang C}
  isomorphic_distinguished T₁ h T₂ e j :=
    isomorphic_distinguished _ (h j) _ (triAtIso e j)
  contractible_distinguished X j := by
    have h₀ := (pi_isZero_iff _).1 (isZero_zero (J → C)) j
    refine isomorphic_distinguished _ (contractible_distinguished (X j)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.iso (isZero_zero C)) ?_ ?_ ?_)
    all_goals first
      | exact (isZero_zero _).eq_of_tgt _ _
      | exact h₀.eq_of_src _ _
      | rfl
  distinguished_cocone_triangle {X Y} f := by
    choose Z g h H using fun j => distinguished_cocone_triangle (f j)
    exact ⟨Z, g, h, H⟩
  rotate_distinguished_triangle T :=
    forall_congr' fun j => rotate_distinguished_triangle (triAt T j)
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    choose c hc hc' using fun j => complete_distinguished_triangle_morphism _ _ (h₁ j) (h₂ j)
      (a j) (b j) (congrFun comm j)
    exact ⟨c, funext hc, funext hc'⟩

end PiPretriangulated

section HomotopyTensor

open MonoidalCategory Limits

variable (R : Type) [CommRing R]

noncomputable def flipTensorIso (X : ModuleCat.{0} R) :
    (curriedTensor (ModuleCat.{0} R)).flip.obj X ≅ (curriedTensor (ModuleCat.{0} R)).obj X :=
  NatIso.ofComponents (fun Y ↦ β_ Y X)
    (fun f ↦ by simp [BraidedCategory.braiding_naturality_left])

instance (X : ModuleCat.{0} R) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).flip.obj X) :=
  preservesColimits_of_natIso (flipTensorIso R X).symm

noncomputable abbrev Q : CochainComplex (ModuleCat.{0} R) ℤ ⥤
    HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)

variable {R}

theorem quotient_map_tensorHom_eq {K K' L L' : CochainComplex (ModuleCat.{0} R) ℤ}
    {f f' : K ⟶ K'} {g g' : L ⟶ L'} (hf : (Q R).map f = (Q R).map f')
    (hg : (Q R).map g = (Q R).map g') : (Q R).map (f ⊗ₘ g) = (Q R).map (f' ⊗ₘ g') :=
  HomotopyCategory.eq_of_homotopy _ _
    ((HomologicalComplex.mapBifunctorMapHomotopy₁
        (HomotopyCategory.homotopyOfEq _ _ hf) g _ _).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ f'
        (HomotopyCategory.homotopyOfEq _ _ hg) _ _))

variable (R) in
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

theorem zero_tensorHom {K K' L L' : CochainComplex (ModuleCat.{0} R) ℤ} (g : L ⟶ L') :
    (0 : K ⟶ K') ⊗ₘ g = 0 := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij => ?_
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp

theorem isZero_tensor_of_isZero {X : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (hX : IsZero X) (Y : HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight,
    hX.eq_of_src (𝟙 X) ((Q R).map (0 : X.as ⟶ X.as))]
  erw [whiskerRight_quotient_map]
  rw [show (0 : X.as ⟶ X.as) ▷ Y.as = 0 from zero_tensorHom (𝟙 Y.as), Functor.map_zero]

end HomotopyTensor

section Kernel

open MonoidalCategory Limits Pretriangulated

abbrev KQ : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

abbrev Fib {Z W : FintypeCat.{0}} (f : Z ⟶ W) (w : W) : Type := {z : Z // f z = w}

noncomputable def pushFin {Z W : FintypeCat.{0}} (f : Z ⟶ W) : (Z → KQ) ⥤ (W → KQ) where
  obj G w := ∏ᶜ fun z : Fib f w => G z.1
  map φ w := Limits.Pi.map fun z => φ z.1
  map_id G := funext fun w => Limits.Pi.hom_ext _ _ fun z => by simp
  map_comp φ ψ := funext fun w => Limits.Pi.hom_ext _ _ fun z => by simp

abbrev pullFin {Z W : FintypeCat.{0}} (f : Z ⟶ W) : (W → KQ) ⥤ (Z → KQ) :=
  Pi.comap (fun _ => KQ) f

noncomputable def adjFin {Z W : FintypeCat.{0}} (f : Z ⟶ W) : pullFin f ⊣ pushFin f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A G =>
        { toFun := fun φ w => Limits.Pi.lift fun z => eqToHom (congrArg A z.2.symm) ≫ φ z.1
          invFun := fun ψ z => ψ (f z) ≫ Limits.Pi.π (fun z' : Fib f (f z) => G z'.1) ⟨z, rfl⟩
          left_inv := fun φ => funext fun z => by simp [pushFin]
          right_inv := fun ψ => funext fun w => Limits.Pi.hom_ext _ _ fun ⟨z, hz⟩ => by
            subst hz
            simp [pushFin] }
      homEquiv_naturality_left_symm := fun x y => funext fun z => by
        change (x ≫ y) (f z) ≫ Limits.Pi.π _ _ = x (f z) ≫ y (f z) ≫ Limits.Pi.π _ _
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {A G G'} x y => funext fun w =>
        Limits.Pi.hom_ext _ _ fun z => by
          change Limits.Pi.lift (fun z => eqToHom _ ≫ x z.1 ≫ y z.1) ≫ Limits.Pi.π _ z =
            (Limits.Pi.lift (fun z => eqToHom _ ≫ x z.1) ≫ Limits.Pi.map (fun z => y z.1)) ≫
              Limits.Pi.π _ z
          simp }

noncomputable def tensorFin (Z : Type) : (Z → KQ) ⥤ (Z → KQ) ⥤ (Z → KQ) where
  obj A :=
    { obj B z := A z ⊗ B z
      map g z := A z ◁ g z
      map_id B := funext fun z => MonoidalCategory.whiskerLeft_id _ _
      map_comp g g' := funext fun z => MonoidalCategory.whiskerLeft_comp _ _ _ }
  map f :=
    { app B z := f z ▷ B z
      naturality B B' g := funext fun z => whisker_exchange (f z) (g z) }
  map_id A := by ext B z; exact id_whiskerRight _ _
  map_comp f f' := by ext B z; exact comp_whiskerRight _ _ _

noncomputable instance monoidalFin (Z : Type) : MonoidalCategory (Z → KQ) where
  tensorObj A B z := A z ⊗ B z
  whiskerLeft A _ _ g z := A z ◁ g z
  whiskerRight f B z := f z ▷ B z
  tensorHom f g z := f z ⊗ₘ g z
  tensorUnit _ := 𝟙_ KQ
  associator A B C :=
    { hom z := (α_ (A z) (B z) (C z)).hom
      inv z := (α_ (A z) (B z) (C z)).inv
      hom_inv_id := funext fun z => (α_ (A z) (B z) (C z)).hom_inv_id
      inv_hom_id := funext fun z => (α_ (A z) (B z) (C z)).inv_hom_id }
  leftUnitor A :=
    { hom z := (λ_ (A z)).hom
      inv z := (λ_ (A z)).inv
      hom_inv_id := funext fun z => (λ_ (A z)).hom_inv_id
      inv_hom_id := funext fun z => (λ_ (A z)).inv_hom_id }
  rightUnitor A :=
    { hom z := (ρ_ (A z)).hom
      inv z := (ρ_ (A z)).inv
      hom_inv_id := funext fun z => (ρ_ (A z)).hom_inv_id
      inv_hom_id := funext fun z => (ρ_ (A z)).inv_hom_id }
  tensorHom_def := by intros; exact funext fun _ => MonoidalCategory.tensorHom_def ..
  id_tensorHom_id := by intros; exact funext fun _ => MonoidalCategory.id_tensorHom_id ..
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := funext fun z =>
    MonoidalCategory.tensorHom_comp_tensorHom (f₁ z) (f₂ z) (g₁ z) (g₂ z)
  whiskerLeft_id := by intros; exact funext fun _ => MonoidalCategory.whiskerLeft_id ..
  id_whiskerRight := by intros; exact funext fun _ => MonoidalCategory.id_whiskerRight ..
  associator_naturality f₁ f₂ f₃ := funext fun z =>
    MonoidalCategory.associator_naturality (f₁ z) (f₂ z) (f₃ z)
  leftUnitor_naturality f := funext fun z => MonoidalCategory.leftUnitor_naturality (f z)
  rightUnitor_naturality f := funext fun z => MonoidalCategory.rightUnitor_naturality (f z)
  pentagon A B C D := funext fun z => MonoidalCategory.pentagon (A z) (B z) (C z) (D z)
  triangle A B := funext fun z => MonoidalCategory.triangle (A z) (B z)

lemma whiskerLeft_zsmul_rat (A : ModuleCat.{0} ℚ) {B C : ModuleCat.{0} ℚ} (n : ℤ) (f : B ⟶ C) :
    A ◁ (n • f) = n • (A ◁ f) :=
  map_zsmul (MonoidalCategory.tensorLeft A).mapAddHom n f

lemma zsmul_whiskerRight_rat (A : ModuleCat.{0} ℚ) {B C : ModuleCat.{0} ℚ} (n : ℤ) (f : B ⟶ C) :
    (n • f) ▷ A = n • (f ▷ A) :=
  map_zsmul (MonoidalCategory.tensorRight A).mapAddHom n f

/-- The exchange of the factors of a tensor product of graded spaces, with the Koszul sign. -/
noncomputable def signedSwap (X Y : GradedObject ℤ (ModuleCat.{0} ℚ)) (k : ℤ) :
    GradedObject.Monoidal.tensorObj X Y k ⟶ GradedObject.Monoidal.tensorObj Y X k :=
  GradedObject.Monoidal.tensorObjDesc fun i j h =>
    (((i * j).negOnePow : ℤˣ) : ℤ) • ((BraidedCategory.braiding (X i) (Y j)).hom ≫
      GradedObject.Monoidal.ιTensorObj Y X j i k ((add_comm j i).trans h))

@[reassoc]
lemma ι_signedSwap (X Y : GradedObject ℤ (ModuleCat.{0} ℚ)) (i j k : ℤ) (h : i + j = k) :
    GradedObject.Monoidal.ιTensorObj X Y i j k h ≫ signedSwap X Y k =
      (((i * j).negOnePow : ℤˣ) : ℤ) • ((BraidedCategory.braiding (X i) (Y j)).hom ≫
        GradedObject.Monoidal.ιTensorObj Y X j i k ((add_comm j i).trans h)) := by
  simp only [signedSwap, GradedObject.Monoidal.ι_tensorObjDesc]

@[reassoc]
lemma ι_gradedWhiskerRight {X X' : GradedObject ℤ (ModuleCat.{0} ℚ)} (f : X ⟶ X')
    (Z : GradedObject ℤ (ModuleCat.{0} ℚ)) (i j k : ℤ) (h : i + j = k) :
    GradedObject.Monoidal.ιTensorObj X Z i j k h ≫ GradedObject.Monoidal.whiskerRight f Z k =
      f i ▷ Z j ≫ GradedObject.Monoidal.ιTensorObj X' Z i j k h :=
  (GradedObject.Monoidal.ι_tensorHom ..).trans
    (congrArg (fun t => t ≫ GradedObject.Monoidal.ιTensorObj X' Z i j k h)
      (MonoidalCategory.tensorHom_id (f i) (Z j)))

@[reassoc]
lemma ι_gradedWhiskerLeft (Z : GradedObject ℤ (ModuleCat.{0} ℚ))
    {X X' : GradedObject ℤ (ModuleCat.{0} ℚ)} (f : X ⟶ X') (i j k : ℤ) (h : i + j = k) :
    GradedObject.Monoidal.ιTensorObj Z X i j k h ≫ GradedObject.Monoidal.whiskerLeft Z f k =
      Z i ◁ f j ≫ GradedObject.Monoidal.ιTensorObj Z X' i j k h :=
  (GradedObject.Monoidal.ι_tensorHom ..).trans
    (congrArg (fun t => t ≫ GradedObject.Monoidal.ιTensorObj Z X' i j k h)
      (MonoidalCategory.id_tensorHom (Z i) (f j)))

lemma signedSwap_symm (X Y : GradedObject ℤ (ModuleCat.{0} ℚ)) (k : ℤ) :
    signedSwap X Y k ≫ signedSwap Y X k = 𝟙 _ := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  rw [ι_signedSwap_assoc, Preadditive.zsmul_comp, Category.assoc, ι_signedSwap,
    Preadditive.comp_zsmul, SymmetricCategory.symmetry_assoc, smul_smul, mul_comm j i,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  exact (Category.comp_id _).symm

lemma signedSwap_naturality_right (X : GradedObject ℤ (ModuleCat.{0} ℚ))
    {Y Z : GradedObject ℤ (ModuleCat.{0} ℚ)} (f : Y ⟶ Z) (k : ℤ) :
    GradedObject.Monoidal.whiskerLeft X f k ≫ signedSwap X Z k =
      signedSwap X Y k ≫ GradedObject.Monoidal.whiskerRight f X k := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  rw [ι_gradedWhiskerLeft_assoc, ι_signedSwap, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_right_assoc, ι_signedSwap_assoc,
    Preadditive.zsmul_comp, Category.assoc, ι_gradedWhiskerRight]

lemma signedSwap_naturality_left {X Y : GradedObject ℤ (ModuleCat.{0} ℚ)} (f : X ⟶ Y)
    (Z : GradedObject ℤ (ModuleCat.{0} ℚ)) (k : ℤ) :
    GradedObject.Monoidal.whiskerRight f Z k ≫ signedSwap Y Z k =
      signedSwap X Z k ≫ GradedObject.Monoidal.whiskerLeft Z f k := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  rw [ι_gradedWhiskerRight_assoc, ι_signedSwap, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_left_assoc, ι_signedSwap_assoc,
    Preadditive.zsmul_comp, Category.assoc, ι_gradedWhiskerLeft]

lemma signedSwap_hexagon (X Y Z : GradedObject ℤ (ModuleCat.{0} ℚ)) (k : ℤ) :
    (GradedObject.Monoidal.associator X Y Z).hom k ≫
        signedSwap X (GradedObject.Monoidal.tensorObj Y Z) k ≫
          (GradedObject.Monoidal.associator Y Z X).hom k =
      GradedObject.Monoidal.whiskerRight (signedSwap X Y) Z k ≫
        (GradedObject.Monoidal.associator Y X Z).hom k ≫
          GradedObject.Monoidal.whiskerLeft Y (signedSwap X Z) k := by
  apply GradedObject.Monoidal.tensorObj₃'_ext
  intro i₁ i₂ i₃ h
  have h' : i₂ + i₃ + i₁ = k := by omega
  have h'' : i₂ + i₁ + i₃ = k := by omega
  have hex := congrArg (fun t => t ≫ GradedObject.Monoidal.ιTensorObj₃ Y Z X i₂ i₃ i₁ k h')
    (BraidedCategory.hexagon_forward (X i₁) (Y i₂) (Z i₃))
  simp only [Category.assoc] at hex
  rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
    GradedObject.Monoidal.ιTensorObj₃_eq X Y Z i₁ i₂ i₃ k h _ rfl, Category.assoc,
    ι_signedSwap_assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← GradedObject.Monoidal.ιTensorObj₃'_eq_assoc Y Z X i₂ i₃ i₁ k h' _ rfl,
    GradedObject.Monoidal.ιTensorObj₃'_associator_hom, hex]
  symm
  rw [GradedObject.Monoidal.ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ k h _ rfl, Category.assoc,
    ι_gradedWhiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, ι_signedSwap,
    zsmul_whiskerRight_rat, MonoidalCategory.comp_whiskerRight, Preadditive.zsmul_comp,
    Category.assoc,
    ← GradedObject.Monoidal.ιTensorObj₃'_eq_assoc Y X Z i₂ i₁ i₃ k h'' _ (add_comm i₂ i₁),
    GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
    GradedObject.Monoidal.ιTensorObj₃_eq Y X Z i₂ i₁ i₃ k h'' _ rfl, Category.assoc,
    ι_gradedWhiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc, ι_signedSwap,
    whiskerLeft_zsmul_rat, MonoidalCategory.whiskerLeft_comp, Preadditive.zsmul_comp,
    Category.assoc,
    ← GradedObject.Monoidal.ιTensorObj₃_eq Y Z X i₂ i₃ i₁ k h' _ (add_comm i₃ i₁),
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, smul_smul, mul_add, Int.negOnePow_add,
    Units.val_mul]

/-- The differential of a tensor product of complexes, on the underlying graded space. -/
noncomputable def tensorD (X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    (k : ℤ) : GradedObject.Monoidal.tensorObj X.X Y.X k ⟶
      GradedObject.Monoidal.tensorObj X.X Y.X (k + 1) :=
  (X ⊗ Y).d k (k + 1)

@[reassoc]
lemma ι_tensorD (X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    (i j k : ℤ) (h : i + j = k) :
    GradedObject.Monoidal.ιTensorObj X.X Y.X i j k h ≫ tensorD X Y k =
      X.d i (i + 1) ▷ Y.X j ≫
          GradedObject.Monoidal.ιTensorObj X.X Y.X (i + 1) j (k + 1) (by omega) +
        ((i.negOnePow : ℤˣ) : ℤ) • (X.X i ◁ Y.d j (j + 1) ≫
          GradedObject.Monoidal.ιTensorObj X.X Y.X i (j + 1) (k + 1) (by omega)) := by
  have hd : tensorD X Y k =
      HomologicalComplex.mapBifunctor.D₁ X Y (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ))
          (ComplexShape.up ℤ) k (k + 1) +
        HomologicalComplex.mapBifunctor.D₂ X Y
          (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ) k (k + 1) := rfl
  rw [hd]
  refine (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (HomologicalComplex.mapBifunctor.ι_D₁ X Y
      (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ)
      k (k + 1) i j h).trans ?_
    refine (HomologicalComplex.mapBifunctor.d₁_eq X Y
      (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ)
      (i₁ := i) (i₁' := i + 1) rfl j (k + 1)
      (show (i + 1) + j = k + 1 by omega)).trans ?_
    exact one_smul ℤˣ _
  · refine (HomologicalComplex.mapBifunctor.ι_D₂ X Y
      (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ)
      k (k + 1) i j h).trans ?_
    refine (HomologicalComplex.mapBifunctor.d₂_eq X Y
      (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ)
      i (i₂ := j) (i₂' := j + 1) rfl (k + 1)
      (show i + (j + 1) = k + 1 by omega)).trans ?_
    first
      | exact Units.smul_def _ _
      | rfl

lemma signedSwap_tensorD (X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    (k : ℤ) :
    signedSwap X.X Y.X k ≫ tensorD Y X k = tensorD X Y k ≫ signedSwap X.X Y.X (k + 1) := by
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  have e₁ : ((((i + 1) * j).negOnePow : ℤˣ) : ℤ) =
      (((i * j).negOnePow : ℤˣ) : ℤ) * ((j.negOnePow : ℤˣ) : ℤ) := by
    rw [add_mul, one_mul, Int.negOnePow_add, Units.val_mul]
  have e₂ : ((i.negOnePow : ℤˣ) : ℤ) * (((i * (j + 1)).negOnePow : ℤˣ) : ℤ) =
      (((i * j).negOnePow : ℤˣ) : ℤ) := by
    rw [mul_add, mul_one, Int.negOnePow_add, Units.val_mul, mul_left_comm, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, mul_one]
  simp only [ι_signedSwap_assoc, ι_signedSwap, ι_tensorD_assoc, ι_tensorD,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, smul_add, smul_smul]
  rw [e₁, e₂]
  exact add_comm _ _

/-- The symmetry of the tensor product of complexes. -/
noncomputable def swapHom (X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    X ⊗ Y ⟶ Y ⊗ X where
  f k := signedSwap X.X Y.X k
  comm' k l hkl := by
    obtain rfl : k + 1 = l := hkl
    exact signedSwap_tensorD X Y k

noncomputable def swapIso (X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    X ⊗ Y ≅ Y ⊗ X where
  hom := swapHom X Y
  inv := swapHom Y X
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun k => signedSwap_symm X.X Y.X k
  inv_hom_id := HomologicalComplex.hom_ext _ _ fun k => signedSwap_symm Y.X X.X k

lemma swapHom_naturality_right (X : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))
    {Y Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)} (f : Y ⟶ Z) :
    X ◁ f ≫ swapHom X Z = swapHom X Y ≫ f ▷ X :=
  HomologicalComplex.hom_ext _ _ fun k =>
    signedSwap_naturality_right X.X (Y := Y.X) (Z := Z.X) (fun i => f.f i) k

lemma swapHom_naturality_left {X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)}
    (f : X ⟶ Y) (Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    f ▷ Z ≫ swapHom Y Z = swapHom X Z ≫ Z ◁ f :=
  HomologicalComplex.hom_ext _ _ fun k =>
    signedSwap_naturality_left (X := X.X) (Y := Y.X) (fun i => f.f i) Z.X k

lemma swapHom_hexagon (X Y Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    (α_ X Y Z).hom ≫ swapHom X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      swapHom X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ swapHom X Z :=
  HomologicalComplex.hom_ext _ _ fun k => signedSwap_hexagon X.X Y.X Z.X k

lemma swapHom_hexagon_reverse
    (X Y Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    (α_ X Y Z).inv ≫ swapHom (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ swapHom Y Z ≫ (α_ X Z Y).inv ≫ swapHom X Z ▷ Y := by
  have h : α_ Z X Y ≪≫ swapIso Z (X ⊗ Y) ≪≫ α_ X Y Z =
      MonoidalCategory.whiskerRightIso (swapIso Z X) Y ≪≫ α_ X Z Y ≪≫
        MonoidalCategory.whiskerLeftIso X (swapIso Z Y) := Iso.ext (swapHom_hexagon Z X Y)
  exact (Category.assoc _ _ _).symm.trans ((congrArg Iso.inv h).trans (Category.assoc _ _ _))

lemma quotient_swapIso_hexagon
    (X Y Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (α_ X Y Z).hom ≫
        (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
            (swapIso X (Y ⊗ Z)).hom ≫
          (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (α_ Y Z X).hom =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
          ((swapIso X Y).hom ▷ Z) ≫
        (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (α_ Y X Z).hom ≫
          (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
            (Y ◁ (swapIso X Z).hom) := by
  have h := congrArg
    (fun t => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map t)
    (swapHom_hexagon X Y Z)
  simp only [Functor.map_comp] at h
  exact h

/-- The symmetry of the tensor product in the homotopy category. -/
noncomputable def braidingKQ (A B : KQ) : A ⊗ B ≅ B ⊗ A :=
  (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).mapIso
    (swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B))

lemma braidingKQ_inv (A B : KQ) : (braidingKQ A B).inv = (braidingKQ B A).hom := rfl

lemma braidingKQ_symm (A B : KQ) :
    (braidingKQ A B).hom ≫ (braidingKQ B A).hom = 𝟙 (A ⊗ B) := by
  rw [← braidingKQ_inv A B, Iso.hom_inv_id]

lemma quotient_whiskerRight_eq
    {X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)} {f g : X ⟶ Y}
    (h : Homotopy f g) (Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (f ▷ Z) =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (g ▷ Z) :=
  HomotopyCategory.eq_of_homotopy (f ▷ Z) (g ▷ Z)
    (HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 Z)
      (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)) (ComplexShape.up ℤ))

lemma quotient_whiskerLeft_eq
    {X Y : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)} {f g : X ⟶ Y}
    (h : Homotopy f g) (Z : HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :
    (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (Z ◁ f) =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (Z ◁ g) := by
  have e (t : X ⟶ Y) :
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (Z ◁ t) =
        ((HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (swapHom Z X) ≫
          (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map (t ▷ Z)) ≫
          (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
            (swapIso Z Y).inv := by
    have h' := congrArg
      (fun s => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map s)
      ((Iso.eq_comp_inv (swapIso Z Y)).2 (swapHom_naturality_right Z t))
    simp only [Functor.map_comp] at h'
    exact h'
  rw [e f, e g, quotient_whiskerRight_eq h Z]

set_option maxHeartbeats 1000000 in
-- The tensor product of the homotopy category is unfolded to that of complexes.
lemma braidingKQ_whiskerRight (A B C : KQ) :
    (braidingKQ A B).hom ▷ C =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
        ((swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B)).hom ▷
          CategoryTheory.Quotient.as C) := by
  have h := (congrArg
    (fun s => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map s)
    (MonoidalCategory.tensorHom_id _ _)).trans
      (quotient_whiskerRight_eq (HomotopyCategory.homotopyOutMap
        (swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B)).hom)
        (CategoryTheory.Quotient.as C))
  exact h

set_option maxHeartbeats 1000000 in
-- The tensor product of the homotopy category is unfolded to that of complexes.
lemma whiskerLeft_braidingKQ (A B C : KQ) :
    C ◁ (braidingKQ A B).hom =
      (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map
        (CategoryTheory.Quotient.as C ◁
          (swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B)).hom) := by
  have h := (congrArg
    (fun s => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map s)
    (MonoidalCategory.id_tensorHom _ _)).trans
      (quotient_whiskerLeft_eq (HomotopyCategory.homotopyOutMap
        (swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B)).hom)
        (CategoryTheory.Quotient.as C))
  exact h

set_option maxHeartbeats 1000000 in
-- The tensor product of the homotopy category is unfolded to that of complexes.
lemma braidingKQ_hexagon (A B C : KQ) :
    (α_ A B C).hom ≫ (braidingKQ A (B ⊗ C)).hom ≫ (α_ B C A).hom =
      (braidingKQ A B).hom ▷ C ≫ (α_ B A C).hom ≫ B ◁ (braidingKQ A C).hom := by
  rw [braidingKQ_whiskerRight A B C, whiskerLeft_braidingKQ A C B]
  exact quotient_swapIso_hexagon (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B)
    (CategoryTheory.Quotient.as C)

lemma braidingKQ_hexagon_reverse (A B C : KQ) :
    (α_ A B C).inv ≫ (braidingKQ (A ⊗ B) C).hom ≫ (α_ C A B).inv =
      A ◁ (braidingKQ B C).hom ≫ (α_ A C B).inv ≫ (braidingKQ A C).hom ▷ B := by
  have h : α_ C A B ≪≫ braidingKQ C (A ⊗ B) ≪≫ α_ A B C =
      MonoidalCategory.whiskerRightIso (braidingKQ C A) B ≪≫ α_ A C B ≪≫
        MonoidalCategory.whiskerLeftIso A (braidingKQ C B) :=
    Iso.ext (by
      simpa only [Iso.trans_hom, MonoidalCategory.whiskerRightIso_hom,
        MonoidalCategory.whiskerLeftIso_hom] using braidingKQ_hexagon C A B)
  have h' := congrArg Iso.inv h
  simp only [Iso.trans_inv, MonoidalCategory.whiskerRightIso_inv,
    MonoidalCategory.whiskerLeftIso_inv, braidingKQ_inv, Category.assoc] at h'
  exact h'

noncomputable instance symmetricKQ : SymmetricCategory KQ where
  braiding A B := (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).mapIso
    (swapIso (CategoryTheory.Quotient.as A) (CategoryTheory.Quotient.as B))
  braiding_naturality_right A B C f := by
    exact congrArg
      (fun t => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map t)
      (swapHom_naturality_right (CategoryTheory.Quotient.as A)
        (Y := CategoryTheory.Quotient.as B) (Z := CategoryTheory.Quotient.as C) (Quot.out f))
  braiding_naturality_left {A B} f C := by
    exact congrArg
      (fun t => (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map t)
      (swapHom_naturality_left (X := CategoryTheory.Quotient.as A)
        (Y := CategoryTheory.Quotient.as B) (Quot.out f) (CategoryTheory.Quotient.as C))
  hexagon_forward A B C := braidingKQ_hexagon A B C
  hexagon_reverse A B C := braidingKQ_hexagon_reverse A B C
  symmetry A B := braidingKQ_symm A B

noncomputable instance symmetricFin (Z : Type) : SymmetricCategory (Z → KQ) where
  braiding A B :=
    { hom z := (BraidedCategory.braiding (A z) (B z)).hom
      inv z := (BraidedCategory.braiding (A z) (B z)).inv
      hom_inv_id := funext fun z => (BraidedCategory.braiding (A z) (B z)).hom_inv_id
      inv_hom_id := funext fun z => (BraidedCategory.braiding (A z) (B z)).inv_hom_id }
  braiding_naturality_right A _ _ f := funext fun z =>
    BraidedCategory.braiding_naturality_right (A z) (f z)
  braiding_naturality_left f B := funext fun z =>
    BraidedCategory.braiding_naturality_left (f z) (B z)
  hexagon_forward A B C := funext fun z =>
    BraidedCategory.hexagon_forward (A z) (B z) (C z)
  hexagon_reverse A B C := funext fun z =>
    BraidedCategory.hexagon_reverse (A z) (B z) (C z)
  symmetry A B := funext fun z => SymmetricCategory.symmetry (A z) (B z)

noncomputable instance pullFinMonoidal {Z W : FintypeCat.{0}} (f : Z ⟶ W) :
    (pullFin f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by
        intros; exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := by
        intros; exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun A B C => funext fun z => by
        change 𝟙 (A (f z) ⊗ B (f z)) ▷ C (f z) ≫ 𝟙 _ ≫ (α_ (A (f z)) (B (f z)) (C (f z))).hom =
          (α_ (A (f z)) (B (f z)) (C (f z))).hom ≫ A (f z) ◁ 𝟙 (B (f z) ⊗ C (f z)) ≫ 𝟙 _
        simp
      left_unitality := fun A => funext fun z => by
        change (λ_ (A (f z))).hom = 𝟙 (𝟙_ KQ) ▷ A (f z) ≫ 𝟙 _ ≫ (λ_ (A (f z))).hom
        simp
      right_unitality := fun A => funext fun z => by
        change (ρ_ (A (f z))).hom = A (f z) ◁ 𝟙 (𝟙_ KQ) ≫ 𝟙 _ ≫ (ρ_ (A (f z))).hom
        simp }

noncomputable instance pullFinBraided {Z W : FintypeCat.{0}} (f : Z ⟶ W) :
    (pullFin f).Braided where
  braided A B := funext fun z => by
    change 𝟙 (A (f z) ⊗ B (f z)) ≫ (BraidedCategory.braiding (A (f z)) (B (f z))).hom =
      (BraidedCategory.braiding (A (f z)) (B (f z))).hom ≫ 𝟙 (B (f z) ⊗ A (f z))
    rw [Category.id_comp, Category.comp_id]

noncomputable abbrev finFormalism : AlgebraicGeometry.SheafFormalism.{0, 1, 0, 1} FintypeCat.{0}
    where
  D Z := Z → KQ
  pull f := pullFin f
  push f := pushFin f
  adj f := adjFin f
  pullId _ := eqToIso (by rfl)
  pullComp w := eqToIso (by subst w; rfl)
  isMonoidal_pullId := by
    intros
    exact
      { unit := funext fun z => by
          change 𝟙 (𝟙_ KQ) ≫ 𝟙 _ = 𝟙 _
          simp
        tensor := fun A B => funext fun z => by
          change 𝟙 (A z ⊗ B z) ≫ 𝟙 _ = (𝟙 (A z) ⊗ₘ 𝟙 (B z)) ≫ 𝟙 _
          simp }
  isMonoidal_pullComp := by
    intros
    subst_vars
    exact
      { unit := funext fun z => by
          change (𝟙 (𝟙_ KQ) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
          simp
        tensor := fun A B => funext fun z => by
          change (𝟙 (A _ ⊗ B _) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 (A _) ⊗ₘ 𝟙 (B _)) ≫ 𝟙 _
          simp }
  pullComp_id_comp := by
    intros
    exact Category.comp_id (𝟙 _)
  pullComp_comp_id := by
    intros
    exact Category.comp_id (𝟙 _)
  pullComp_assoc := by
    intros
    subst_vars
    rfl

noncomputable def piIsoOfIsZero {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    (X : ι → C) [HasProduct X] (j₀ : ι) (h : ∀ j, j ≠ j₀ → IsZero (X j)) : ∏ᶜ X ≅ X j₀ := by
  classical
  exact
  { hom := Limits.Pi.π X j₀
    inv := Limits.Pi.lift fun j => if hj : j = j₀ then eqToHom (by rw [hj]) else 0
    hom_inv_id := Limits.Pi.hom_ext _ _ fun j => by
      by_cases hj : j = j₀
      · subst hj; simp
      · exact (h j hj).eq_of_tgt _ _
    inv_hom_id := by simp }

lemma piIsoOfIsZero_hom {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    (X : ι → C) [HasProduct X] (j₀ : ι) (h : ∀ j, j ≠ j₀ → IsZero (X j)) :
    (piIsoOfIsZero X j₀ h).hom = Limits.Pi.π X j₀ := rfl

lemma diag_fst_apply (Y : FintypeCat.{0}) (y : Y) : (prod.fst : Y ⨯ Y ⟶ Y) (diag Y y) = y :=
  ConcreteCategory.congr_hom (prod.lift_fst (𝟙 Y) (𝟙 Y)) y

lemma diag_snd_apply (Y : FintypeCat.{0}) (y : Y) : (prod.snd : Y ⨯ Y ⟶ Y) (diag Y y) = y :=
  ConcreteCategory.congr_hom (prod.lift_snd (𝟙 Y) (𝟙 Y)) y

lemma comp_eqToHom_family {Z : Type} {G G' : Z → KQ} (φ : ∀ z, G z ⟶ G' z) {a b : Z}
    (h : a = b) : φ a ≫ eqToHom (congrArg G' h) = eqToHom (congrArg G h) ≫ φ b := by
  subst h
  simp

variable (Y : FintypeCat.{0})

noncomputable def diagStalkIso (y : Y) :
    finFormalism.diagonalSheafProd Y (diag Y y) ≅ 𝟙_ KQ :=
  piIsoOfIsZero (fun _ : Fib (diag Y) (diag Y y) => 𝟙_ KQ) ⟨y, rfl⟩ fun j hj =>
    absurd (Subtype.ext (by
      rw [← diag_fst_apply Y j.1, j.2, diag_fst_apply])) hj

lemma isZero_diag_off {y : Y} (p : Fib (prod.fst : Y ⨯ Y ⟶ Y) y) (hp : p ≠ ⟨diag Y y,
    diag_fst_apply Y y⟩) : IsZero (finFormalism.diagonalSheafProd Y p.1) := by
  rw [IsZero.iff_id_eq_zero]
  refine Limits.Pi.hom_ext _ _ fun y' => absurd (Subtype.ext ?_) hp
  have h₁ : y'.1 = y := by rw [← diag_fst_apply Y y'.1, y'.2, p.2]
  rw [← y'.2, h₁]

noncomputable abbrev integrand (G : Y → KQ) (y : Y) (p : Fib (prod.fst : Y ⨯ Y ⟶ Y) y) : KQ :=
  finFormalism.diagonalSheafProd Y p.1 ⊗ G ((prod.snd : Y ⨯ Y ⟶ Y) p.1)

noncomputable abbrev diagPt (y : Y) : Fib (prod.fst : Y ⨯ Y ⟶ Y) y :=
  ⟨diag Y y, diag_fst_apply Y y⟩

noncomputable def integrandIso (G : Y → KQ) (y : Y) :
    ∏ᶜ integrand Y G y ≅ integrand Y G y (diagPt Y y) :=
  piIsoOfIsZero (integrand Y G y) (diagPt Y y)
    (fun p hp => isZero_tensor_of_isZero (isZero_diag_off Y p hp) _)

noncomputable def integrandPtIso (G : Y → KQ) (y : Y) :
    integrand Y G y (diagPt Y y) ≅ G y :=
  whiskerRightIso (diagStalkIso Y y) (G ((prod.snd : Y ⨯ Y ⟶ Y) (diag Y y))) ≪≫
    λ_ (G ((prod.snd : Y ⨯ Y ⟶ Y) (diag Y y))) ≪≫ eqToIso (congrArg G (diag_snd_apply Y y))

noncomputable def diagIsoApp (G : Y → KQ) (y : Y) : ∏ᶜ integrand Y G y ≅ G y :=
  integrandIso Y G y ≪≫ integrandPtIso Y G y

lemma diagIsoApp_natural {G G' : Y → KQ} (φ : G ⟶ G') (y : Y) :
    Limits.Pi.map (f := integrand Y G y) (g := integrand Y G' y)
        (fun p => finFormalism.diagonalSheafProd Y p.1 ◁ φ ((prod.snd : Y ⨯ Y ⟶ Y) p.1)) ≫
          (diagIsoApp Y G' y).hom =
      (diagIsoApp Y G y).hom ≫ φ y := by
  simp only [diagIsoApp, integrandIso, integrandPtIso, Iso.trans_hom, piIsoOfIsZero_hom,
    whiskerRightIso_hom, eqToIso.hom, Category.assoc, Limits.Pi.map_π_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc,
    comp_eqToHom_family φ (diag_snd_apply Y y)]

noncomputable def finDiagIso :
    (finFormalism.integralTransform Y).obj (finFormalism.diagonalSheafProd Y) ≅
      𝟭 (finFormalism.D Y) :=
  NatIso.ofComponents (fun G => piIso fun y => diagIsoApp Y G y) fun φ =>
    funext fun y => diagIsoApp_natural Y φ y

abbrev twoPts : FintypeCat.{0} := FintypeCat.of (Fin 2)

def hyperplaneIncl : FintypeCat.of (Fin 1) ⟶ twoPts := FintypeCat.homMk fun _ => 0

noncomputable def restrictedDiagSheaf : finFormalism.D (twoPts ⨯ twoPts) :=
  (finFormalism.push (hyperplaneIncl ≫ diag twoPts)).obj (finFormalism.unit _)

noncomputable def restrictDiag :
    finFormalism.diagonalSheafProd twoPts ⟶ restrictedDiagSheaf :=
  fun p => Limits.Pi.lift fun s =>
    Limits.Pi.π (fun _ : Fib (diag twoPts) p => 𝟙_ KQ) ⟨hyperplaneIncl s.1, s.2⟩

theorem unit_not_isZero : ¬ IsZero (𝟙_ KQ) := fun h => by
  have h₁ : IsZero (((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
      (𝟙_ (ModuleCat.{0} ℚ))).homology 0) :=
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map_isZero
      h).of_iso
      ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).app
        _).symm
  have h₂ : IsZero (𝟙_ (ModuleCat.{0} ℚ)) := h₁.of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm
  have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 h₂
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

theorem restrictedDiagSheaf_not_isZero : ¬ IsZero restrictedDiagSheaf := fun h =>
  unit_not_isZero <| ((pi_isZero_iff _).1 h (diag twoPts 0)).of_iso
    (piIsoOfIsZero (fun _ : Fib (hyperplaneIncl ≫ diag twoPts) (diag twoPts 0) => 𝟙_ KQ)
      ⟨0, rfl⟩ fun _ hj => absurd (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)) hj).symm

end Kernel

end RT.Witnesses.RepresentationTheory.Modular.Localization.ReflectionFunctor
