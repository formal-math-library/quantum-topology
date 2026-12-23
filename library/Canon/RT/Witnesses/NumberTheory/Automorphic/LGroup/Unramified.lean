import Canon.NumberTheory.Automorphic.LGroup.Unramified
import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.DirectSum.Finsupp

noncomputable section

open CategoryTheory MonoidalCategory Limits MonoidalCategory.DayFunctor

namespace RT.Witnesses.NumberTheory.Automorphic.LGroup.Unramified

variable (E : Type) [CommRing E]

/-- Tensoring on the right preserves colimits in `ModuleCat E` (symmetry). -/
instance preservesColimits_tensorRight (v : ModuleCat.{0} E) :
    PreservesColimitsOfSize.{0, 0} (tensorRight v) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight v)

/-- The cocharacter lattice `X_*(𝔾_m) = ℤ`, the (reduced) affine Grassmannian of `𝔾_m`, as a
discrete monoidal category. -/
abbrev Lat := Discrete (Multiplicative ℤ)

/-- Sheaves on `Gr_{𝔾_m} = ℤ` with the convolution product (Day convolution along `+`). -/
abbrev Sh := Lat ⊛⥤ ModuleCat.{0} E

variable {E}

/-- Global sections: the sum of the stalks, `colim`. -/
abbrev total : Sh E ⥤ ModuleCat.{0} E where
  obj F := colimit F.functor
  map f := colim.map f.natTrans
  map_id F := colim.map_id F.functor
  map_comp f g := colim.map_comp f.natTrans g.natTrans

/-- The external tensor of the colimit cocones is a colimit cocone. -/
def isColimitTensor₂ (F G : Sh E) :
    IsColimit ((colimit.cocone F.functor).tensor₂ (colimit.cocone G.functor)) :=
  IsColimit.tensor₂ (colimit.isColimit _) (colimit.isColimit _)

/-- `μ : colim F ⊗ colim G ≅ colim (F ⊛ G)`. -/
def μIso (F G : Sh E) : total.obj F ⊗ total.obj G ≅ total.obj (F ⊗ G) :=
  (isColimitTensor₂ F G).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    (Functor.colimitIsoOfIsLeftKanExtension (F ⊗ G).functor (η F G)).symm

/-- `μ` on `ι_a ⊗ ι_b` is the convolution unit followed by `ι_{a + b}`. -/
lemma ι_μIso_hom (F G : Sh E) (a b : Lat) :
    (colimit.ι F.functor a ⊗ₘ colimit.ι G.functor b) ≫ (μIso F G).hom =
      (η F G).app (a, b) ≫ colimit.ι (F ⊗ G).functor (a ⊗ b) := by
  have h1 : (colimit.ι F.functor a ⊗ₘ colimit.ι G.functor b) =
      ((colimit.cocone F.functor).tensor₂ (colimit.cocone G.functor)).ι.app (a, b) := by
    simp [tensorHom_def]
  have h2 := (isColimitTensor₂ F G).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (a, b)
  have h3 := (Functor.ι_colimitIsoOfIsLeftKanExtension_hom (F ⊗ G).functor (η F G) (a, b))
  have h4 := h2 =≫ ((F ⊗ G).functor.colimitIsoOfIsLeftKanExtension (η F G)).inv
  simp only [Category.assoc, colimit.cocone_ι] at h4
  rw [← h3] at h4
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h4
  exact (congrArg (· ≫ (μIso F G).hom) h1).trans h4

/-- Maps out of `colim F ⊗ colim G` are determined on the `ι_a ⊗ ι_b`. -/
lemma hom_ext₂ {F G : Sh E} {T : ModuleCat.{0} E} {f g : total.obj F ⊗ total.obj G ⟶ T}
    (h : ∀ a b, (colimit.ι F.functor a ⊗ₘ colimit.ι G.functor b) ≫ f =
      (colimit.ι F.functor a ⊗ₘ colimit.ι G.functor b) ≫ g) : f = g :=
  (isColimitTensor₂ F G).hom_ext fun ⟨a, b⟩ => by
    have h1 : ((colimit.cocone F.functor).tensor₂ (colimit.cocone G.functor)).ι.app (a, b) =
        (colimit.ι F.functor a ⊗ₘ colimit.ι G.functor b) := by
      simp [tensorHom_def]
      rfl
    exact (congrArg (· ≫ f) h1).trans ((h a b).trans (congrArg (· ≫ g) h1).symm)

/-- Maps out of `(colim F ⊗ colim G) ⊗ colim H` are determined on the
`(ι_a ⊗ ι_b) ⊗ ι_c`, written with whiskerings. -/
lemma hom_ext₃ {F G H : Sh E} {T : ModuleCat.{0} E}
    {f g : (total.obj F ⊗ total.obj G) ⊗ total.obj H ⟶ T}
    (h : ∀ a b c, ((colimit.ι F.functor a ▷ G.functor.obj b ≫ _ ◁ colimit.ι G.functor b) ▷
        H.functor.obj c ≫ _ ◁ colimit.ι H.functor c) ≫ f =
      ((colimit.ι F.functor a ▷ G.functor.obj b ≫ _ ◁ colimit.ι G.functor b) ▷
        H.functor.obj c ≫ _ ◁ colimit.ι H.functor c) ≫ g) :
    f = g :=
  (IsColimit.tensor₂ (isColimitTensor₂ F G) (colimit.isColimit H.functor)).hom_ext
    fun ⟨⟨a, b⟩, c⟩ => h a b c

/-- Maps out of `𝟙 ⊗ colim F` are determined on the `𝟙 ◁ ι_a`. -/
lemma hom_ext_left {F : Sh E} {T : ModuleCat.{0} E} {f g : 𝟙_ (ModuleCat.{0} E) ⊗ total.obj F ⟶ T}
    (h : ∀ a, (𝟙_ _ ◁ colimit.ι F.functor a) ≫ f = (𝟙_ _ ◁ colimit.ι F.functor a) ≫ g) :
    f = g :=
  (isColimitOfPreserves (tensorLeft (𝟙_ (ModuleCat.{0} E))) (colimit.isColimit F.functor)).hom_ext
    fun a => by simpa using h a

/-- Maps out of `colim F ⊗ 𝟙` are determined on the `ι_a ▷ 𝟙`. -/
lemma hom_ext_right {F : Sh E} {T : ModuleCat.{0} E} {f g : total.obj F ⊗ 𝟙_ (ModuleCat.{0} E) ⟶ T}
    (h : ∀ a, (colimit.ι F.functor a ▷ 𝟙_ _) ≫ f = (colimit.ι F.functor a ▷ 𝟙_ _) ≫ g) :
    f = g :=
  (isColimitOfPreserves (tensorRight (𝟙_ (ModuleCat.{0} E))) (colimit.isColimit F.functor)).hom_ext
    fun a => by simpa using h a

variable (E) in
/-- The identity of `𝟙`, as a transformation of functors out of `PUnit`. -/
def εOne : Functor.fromPUnit.{0} (𝟙_ (ModuleCat.{0} E)) ⟶
    Functor.fromPUnit.{0} (𝟙_ Lat) ⋙ (Functor.const Lat).obj (𝟙_ (ModuleCat.{0} E)) where
  app _ := 𝟙 _
  naturality _ _ _ := by simp

variable (E) in
/-- The inverse of the unit map, from the Kan extension property of the unit. -/
def εInvNat : (𝟙_ (Sh E)).functor ⟶ (Functor.const Lat).obj (𝟙_ (ModuleCat.{0} E)) :=
  Functor.descOfIsLeftKanExtension (𝟙_ (Sh E)).functor (νNatTrans Lat (ModuleCat.{0} E)) _
    (εOne E)

/-- The unit map followed by its inverse. -/
@[reassoc]
lemma ν_εInvNat : ν Lat (ModuleCat.{0} E) ≫ (εInvNat E).app (𝟙_ Lat) = 𝟙 _ := by
  exact Functor.descOfIsLeftKanExtension_fac_app (𝟙_ (Sh E)).functor
    (νNatTrans Lat (ModuleCat.{0} E)) _ (εOne E) default

variable (E) in
/-- `ε : 𝟙 ≅ colim 𝟙_{Sh}`. -/
def εIso : 𝟙_ (ModuleCat.{0} E) ≅ total.obj (𝟙_ (Sh E)) where
  hom := ν Lat (ModuleCat.{0} E) ≫ colimit.ι _ (𝟙_ Lat)
  inv := colimit.desc _ ⟨_, εInvNat E⟩
  hom_inv_id := by
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (colimit.ι_desc _ _)).trans ν_εInvNat
  inv_hom_id := by
    have : εInvNat E ≫ (Functor.const Lat).map (ν Lat (ModuleCat.{0} E) ≫ colimit.ι _ (𝟙_ Lat))
        = (colimit.cocone (𝟙_ (Sh E)).functor).ι := by
      apply Functor.hom_ext_of_isLeftKanExtension (𝟙_ (Sh E)).functor
        (νNatTrans Lat (ModuleCat.{0} E))
      ext
      simp [ν_εInvNat_assoc]
    refine colimit.hom_ext fun c => ?_
    have := congrArg (fun t => t.app c) this
    simp only [NatTrans.comp_app, Functor.const_map_app, colimit.cocone_ι] at this
    simpa using this

open LawfulDayConvolutionMonoidalCategoryStruct in
/-- The convolution unit is natural in the left factor. -/
@[reassoc]
lemma η_whiskerRight {X Y : Sh E} (f : X ⟶ Y) (Z : Sh E) (a b : Lat) :
    (η X Z).app (a, b) ≫ (f ▷ Z).natTrans.app (a ⊗ b) =
      f.natTrans.app a ▷ Z.functor.obj b ≫ (η Y Z).app (a, b) :=
  convolutionExtensionUnit_comp_ι_map_whiskerRight_app Lat (ModuleCat.{0} E) f Z a b

open LawfulDayConvolutionMonoidalCategoryStruct in
/-- The convolution unit is natural in the right factor. -/
@[reassoc]
lemma η_whiskerLeft (Z : Sh E) {X Y : Sh E} (f : X ⟶ Y) (a b : Lat) :
    (η Z X).app (a, b) ≫ (Z ◁ f).natTrans.app (a ⊗ b) =
      Z.functor.obj a ◁ f.natTrans.app b ≫ (η Z Y).app (a, b) :=
  convolutionExtensionUnit_comp_ι_map_whiskerLeft_app (ModuleCat.{0} E) Z f a b

open LawfulDayConvolutionMonoidalCategoryStruct in
/-- The convolution associator on the convolution units. -/
@[reassoc]
lemma η_associator (F G H : Sh E) (a b c : Lat) :
    (η F G).app (a, b) ▷ H.functor.obj c ≫ (η (F ⊗ G) H).app (a ⊗ b, c) ≫
      (α_ F G H).hom.natTrans.app ((a ⊗ b) ⊗ c) =
    (α_ _ _ _).hom ≫ F.functor.obj a ◁ (η G H).app (b, c) ≫ (η F (G ⊗ H)).app (a, b ⊗ c) ≫
      (F ⊗ G ⊗ H).functor.map (α_ a b c).inv :=
  associator_hom_unit_unit (ModuleCat.{0} E) F G H a b c

open LawfulDayConvolutionMonoidalCategoryStruct in
/-- The convolution left unitor on the convolution units. -/
@[reassoc]
lemma η_leftUnitor (F : Sh E) (a : Lat) :
    ν Lat (ModuleCat.{0} E) ▷ F.functor.obj a ≫ (η (𝟙_ (Sh E)) F).app (𝟙_ Lat, a) ≫
      (λ_ F).hom.natTrans.app (𝟙_ Lat ⊗ a) = (λ_ _).hom ≫ F.functor.map (λ_ a).inv :=
  leftUnitor_hom_unit_app (ModuleCat.{0} E) F a

open LawfulDayConvolutionMonoidalCategoryStruct in
/-- The convolution right unitor on the convolution units. -/
@[reassoc]
lemma η_rightUnitor (F : Sh E) (a : Lat) :
    F.functor.obj a ◁ ν Lat (ModuleCat.{0} E) ≫ (η F (𝟙_ (Sh E))).app (a, 𝟙_ Lat) ≫
      (ρ_ F).hom.natTrans.app (a ⊗ 𝟙_ Lat) = (ρ_ _).hom ≫ F.functor.map (ρ_ a).inv :=
  rightUnitor_hom_unit_app (ModuleCat.{0} E) F a

/-- `ι_μIso_hom` with whiskerings. -/
@[reassoc]
lemma ι_μ (F G : Sh E) (a b : Lat) :
    colimit.ι F.functor a ▷ G.functor.obj b ≫ colimit F.functor ◁ colimit.ι G.functor b ≫
      (μIso F G).hom = (η F G).app (a, b) ≫ colimit.ι (F ⊗ G).functor (a ⊗ b) := by
  rw [← Category.assoc, ← tensorHom_def]
  exact ι_μIso_hom F G a b

/-- Global sections `colim : Sh(Gr_{𝔾_m}) ⥤ ModuleCat E` is monoidal for convolution. -/
def totalCoreMonoidal : (total (E := E)).CoreMonoidal where
  εIso := εIso E
  μIso := μIso
  μIso_hom_natural_left {X Y} f X' := by
    apply hom_ext₂
    intro a b
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, colimit.ι_map, comp_whiskerRight_assoc,
      ι_μ, ι_μ_assoc, colimit.ι_map, η_whiskerRight_assoc]
  μIso_hom_natural_right {X Y} X' f := by
    apply hom_ext₂
    intro a b
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, colimit.ι_map, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ι_μ, ι_μ_assoc, colimit.ι_map, η_whiskerLeft_assoc]
  associativity X Y Z := by
    apply hom_ext₃
    intro a b c
    simp only [Category.assoc, comp_whiskerRight]
    rw [whisker_exchange_assoc]
    simp only [← comp_whiskerRight_assoc]
    rw [ι_μ, comp_whiskerRight_assoc, ι_μ_assoc, colimit.ι_map, η_associator_assoc, colimit.w,
      associator_naturality_right_assoc, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc]
    simp only [← whiskerLeft_comp_assoc]
    rw [ι_μ, whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    exact congrArg (_ ≫ _ ≫ ·) (ι_μ X (Y ⊗ Z) a (b ⊗ c)).symm
  left_unitality X := by
    apply hom_ext_left
    intro a
    rw [leftUnitor_naturality, whisker_exchange_assoc]
    simp only [εIso, comp_whiskerRight, Category.assoc]
    rw [ι_μ_assoc, colimit.ι_map, η_leftUnitor_assoc, colimit.w]
  right_unitality X := by
    apply hom_ext_right
    intro a
    rw [rightUnitor_naturality, ← whisker_exchange_assoc]
    simp only [εIso, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, ι_μ_assoc, colimit.ι_map, η_rightUnitor_assoc, colimit.w]

/-- Global sections `H = colim` of sheaves on `Gr_{𝔾_m}` is a monoidal functor. -/
instance : (total (E := E)).Monoidal := totalCoreMonoidal.toMonoidal

/-- Geometric Satake for the torus `G = 𝔾_m` (`Ǧ = 𝔾_m`) with coefficients `ℚ`: `Rep(𝔾_m)` and
`Perv_{G_O}(Gr_{𝔾_m}) = Perv_{G_O⋊𝔾_m}(Gr_{𝔾_m})` are `ℤ`-graded `ℚ`-vector spaces with the
convolution (Day) product, `S̃ = S = 𝟭`, and `H = ω` the sum of the graded pieces (`colim`),
monoidal by `totalCoreMonoidal`. -/
def satakeFunctorsGm :
    SatakeFunctors ℚ (Sh ℚ) (total (E := ℚ)) (Sh ℚ) (total (E := ℚ)) (Sh ℚ) (𝟭 _) where
  satakeTilde := 𝟭 _
  cohomologyIso := Functor.leftUnitor _
  satake := 𝟭 _
  forgetIso := Functor.leftUnitor _

open scoped TensorProduct

section GmRep

variable {X Y Z : Type} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y]
  [AddCommGroup Z] [Module E Z]

variable (E X Y) in
/-- The product of `E[t, t⁻¹]` on coefficients,
`(ℤ →₀ X) ⊗ (ℤ →₀ Y) → ℤ →₀ X ⊗ Y`, `x t^a ⊗ y t^b ↦ (x ⊗ y) t^{a+b}`. -/
def conv : (ℤ →₀ X) ⊗[E] (ℤ →₀ Y) →ₗ[E] (ℤ →₀ X ⊗[E] Y) :=
  Finsupp.lmapDomain (X ⊗[E] Y) E (fun p : ℤ × ℤ => p.1 + p.2) ∘ₗ
    (finsuppTensorFinsupp E E X Y ℤ ℤ).toLinearMap

@[simp]
lemma conv_single (a b : ℤ) (x : X) (y : Y) :
    conv E X Y (Finsupp.single a x ⊗ₜ Finsupp.single b y) = Finsupp.single (a + b) (x ⊗ₜ y) := by
  simp [conv, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Maps out of `(ℤ →₀ X) ⊗ (ℤ →₀ Y)` are determined on `x t^a ⊗ y t^b`. -/
lemma conv_ext {T : Type} [AddCommGroup T] [Module E T] {f g : (ℤ →₀ X) ⊗[E] (ℤ →₀ Y) →ₗ[E] T}
    (h : ∀ a b (x : X) (y : Y), f (Finsupp.single a x ⊗ₜ Finsupp.single b y) =
      g (Finsupp.single a x ⊗ₜ Finsupp.single b y)) : f = g := by
  apply TensorProduct.ext'
  intro p q
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp [TensorProduct.add_tmul, hp, hp']
  | single a x =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp [TensorProduct.tmul_add, hq, hq']
    | single b y => exact h a b x y

variable (E X) in
/-- The counit `ε t^n = 1` on coefficients, `Σ_n v_n t^n ↦ Σ_n v_n`. -/
def sumL : (ℤ →₀ X) →ₗ[E] X := Finsupp.lsum E fun _ => LinearMap.id

@[simp]
lemma sumL_single (a : ℤ) (x : X) : sumL E X (Finsupp.single a x) = x := by
  simp [sumL]

lemma sumL_conv : sumL E (X ⊗[E] Y) ∘ₗ conv E X Y = TensorProduct.map (sumL E X) (sumL E Y) :=
  conv_ext fun a b x y => by simp

lemma conv_mapRange {X' Y' : Type} [AddCommGroup X'] [Module E X'] [AddCommGroup Y']
    [Module E Y'] (f : X →ₗ[E] X') (g : Y →ₗ[E] Y') :
    conv E X' Y' ∘ₗ TensorProduct.map (Finsupp.mapRange.linearMap f)
      (Finsupp.mapRange.linearMap g) =
    Finsupp.mapRange.linearMap (TensorProduct.map f g) ∘ₗ conv E X Y :=
  conv_ext fun a b x y => by simp

lemma conv_assoc (p : ℤ →₀ X) (q : ℤ →₀ Y) (r : ℤ →₀ Z) :
    Finsupp.mapRange.linearMap (TensorProduct.assoc E X Y Z).toLinearMap
      (conv E (X ⊗[E] Y) Z (conv E X Y (p ⊗ₜ q) ⊗ₜ r)) =
    conv E X (Y ⊗[E] Z) (p ⊗ₜ conv E Y Z (q ⊗ₜ r)) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
  | single a x =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hq, hq']
    | single b y =>
      induction r using Finsupp.induction_linear with
      | zero => simp
      | add r r' hr hr' => simp only [TensorProduct.tmul_add, map_add, hr, hr']
      | single c z => simp [add_assoc]

lemma lid_conv (c : E) (p : ℤ →₀ X) :
    Finsupp.mapRange.linearMap (TensorProduct.lid E X).toLinearMap
      (conv E E X (Finsupp.single 0 c ⊗ₜ p)) = c • p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [TensorProduct.tmul_add, map_add, hp, hp', smul_add]
  | single a x => simp

lemma rid_conv (c : E) (p : ℤ →₀ X) :
    Finsupp.mapRange.linearMap (TensorProduct.rid E X).toLinearMap
      (conv E X E (p ⊗ₜ Finsupp.single 0 c)) = c • p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp', smul_add]
  | single a x => simp

/-- A vector of weight `m` satisfies the coassociativity identity at every `n`. -/
lemma coassoc_of_weight (c : X →ₗ[E] ℤ →₀ X) {m : ℤ} {w : X} (hw : c w = Finsupp.single m w)
    (n : ℤ) : c (c w n) = Finsupp.single n (c w n) := by
  rw [hw]
  by_cases h : m = n
  · subst h; simp [hw]
  · simp [h]

end GmRep

variable (E) in
/-- `Rep(𝔾_m)` over `E`: a comodule over the coordinate ring `E[t, t⁻¹]` of `𝔾_m`, written in
coordinates `V ⊗ E[t, t⁻¹] = ℤ →₀ V`, `coact v = Σ_n v_n t^n`. Coassociativity
`(coact ⊗ 1) ∘ coact = (1 ⊗ Δ) ∘ coact` (`Δ t^n = t^n ⊗ t^n`) says that every `v_n` has coaction
`v_n t^n`; counitality (`ε t^n = 1`) says `Σ_n v_n = v`. -/
structure GmRep where
  /-- The underlying space. -/
  V : ModuleCat.{0} E
  /-- The coaction `V → V ⊗ E[t, t⁻¹]`. -/
  coact : V →ₗ[E] (ℤ →₀ V)
  /-- Coassociativity. -/
  coassoc : ∀ n, coact ∘ₗ Finsupp.lapply n ∘ₗ coact = Finsupp.lsingle n ∘ₗ Finsupp.lapply n ∘ₗ coact
  /-- Counitality. -/
  counit : sumL E V ∘ₗ coact = LinearMap.id

namespace GmRep

/-- Comodule maps. -/
@[ext]
structure Hom (X Y : GmRep E) where
  /-- The underlying linear map. -/
  hom : X.V ⟶ Y.V
  /-- It commutes with the coactions. -/
  comm : Y.coact ∘ₗ hom.hom = Finsupp.mapRange.linearMap hom.hom ∘ₗ X.coact

instance : Category (GmRep E) where
  Hom := Hom
  id X := ⟨𝟙 _, by ext; simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [ModuleCat.hom_comp, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm,
      ← LinearMap.comp_assoc, ← Finsupp.mapRange.linearMap_comp]⟩

@[ext]
lemma hom_ext {X Y : GmRep E} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] lemma id_hom' (X : GmRep E) : Hom.hom (𝟙 X) = 𝟙 X.V := rfl

@[simp] lemma comp_hom' {X Y Z : GmRep E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

lemma coassoc_apply (X : GmRep E) (v : X.V) (n : ℤ) :
    X.coact (X.coact v n) = Finsupp.single n (X.coact v n) :=
  LinearMap.congr_fun (X.coassoc n) v

lemma sum_coact (X : GmRep E) (v : X.V) : (X.coact v).sum (fun _ x => x) = v :=
  LinearMap.congr_fun X.counit v

lemma comm_apply {X Y : GmRep E} (f : X ⟶ Y) (v : X.V) :
    Y.coact (f.hom v) = Finsupp.mapRange f.hom (map_zero _) (X.coact v) :=
  LinearMap.congr_fun f.comm v

variable (E) in
/-- The forgetful functor `ω : Rep(𝔾_m) ⥤ ModuleCat E`. -/
def forget : GmRep E ⥤ ModuleCat.{0} E where
  obj X := X.V
  map f := f.hom

instance : (forget E).Faithful := ⟨fun h => Hom.ext h⟩

/-- An isomorphism of comodules from a linear isomorphism commuting with the coactions. -/
def isoMk {X Y : GmRep E} (e : X.V ≅ Y.V)
    (h : Y.coact ∘ₗ e.hom.hom = Finsupp.mapRange.linearMap e.hom.hom ∘ₗ X.coact) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ : ∃ v, e.hom.hom v = w := ⟨e.inv.hom w, e.inv_hom_id_apply w⟩
    have h1 := LinearMap.congr_fun h v
    have h2 : ∀ x : X.V, e.inv.hom (e.hom.hom x) = x := fun x => e.hom_inv_id_apply x
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.mapRange.linearMap_apply]
      at h1 ⊢
    rw [h1, h2]
    ext n
    simp [h2]⟩
  hom_inv_id := by ext1; exact e.hom_inv_id
  inv_hom_id := by ext1; exact e.inv_hom_id

/-- The coaction of `X ⊗ Y`, `x ⊗ y ↦ Σ_{a, b} (x_a ⊗ y_b) t^{a+b}`. -/
def tensorCoact (X Y : GmRep E) : X.V ⊗[E] Y.V →ₗ[E] (ℤ →₀ X.V ⊗[E] Y.V) :=
  conv E X.V Y.V ∘ₗ TensorProduct.map X.coact Y.coact

lemma tensorCoact_tmul (X Y : GmRep E) (x : X.V) (y : Y.V) :
    tensorCoact X Y (x ⊗ₜ y) = conv E X.V Y.V (X.coact x ⊗ₜ Y.coact y) := rfl

lemma tensorCoact_coassoc (X Y : GmRep E) (n : ℤ) :
    tensorCoact X Y ∘ₗ Finsupp.lapply n ∘ₗ tensorCoact X Y =
      Finsupp.lsingle n ∘ₗ Finsupp.lapply n ∘ₗ tensorCoact X Y := by
  have key : ∀ (x : X.V) (y : Y.V), x ⊗ₜ y ∈ LinearMap.eqLocus
      (tensorCoact X Y ∘ₗ Finsupp.lapply n ∘ₗ tensorCoact X Y)
      (Finsupp.lsingle n ∘ₗ Finsupp.lapply n ∘ₗ tensorCoact X Y) := by
    intro x y
    rw [← X.sum_coact x, ← Y.sum_coact y, Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hw : tensorCoact X Y (X.coact x a ⊗ₜ Y.coact y b) =
        Finsupp.single (a + b) (X.coact x a ⊗ₜ Y.coact y b) := by
      rw [tensorCoact_tmul, coassoc_apply, coassoc_apply, conv_single]
    simpa using coassoc_of_weight (tensorCoact X Y) hw n
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact key x y
  | add s t hs ht => simp only [map_add, hs, ht]

lemma tensorCoact_counit (X Y : GmRep E) :
    sumL E (X.V ⊗[E] Y.V) ∘ₗ tensorCoact X Y = LinearMap.id := by
  rw [tensorCoact, ← LinearMap.comp_assoc, sumL_conv, ← TensorProduct.map_comp, X.counit,
    Y.counit, TensorProduct.map_id]

/-- Tensor products of comodule maps are comodule maps. -/
lemma tensorCoact_map {X Y X' Y' : GmRep E} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorCoact X' Y' ∘ₗ TensorProduct.map f.hom.hom g.hom.hom =
      Finsupp.mapRange.linearMap (TensorProduct.map f.hom.hom g.hom.hom) ∘ₗ tensorCoact X Y := by
  rw [tensorCoact, tensorCoact, LinearMap.comp_assoc, ← TensorProduct.map_comp, f.comm, g.comm,
    TensorProduct.map_comp, ← LinearMap.comp_assoc, conv_mapRange, LinearMap.comp_assoc]

/-- The tensor product of comodules. -/
def tensorObj (X Y : GmRep E) : GmRep E where
  V := X.V ⊗ Y.V
  coact := tensorCoact X Y
  coassoc := tensorCoact_coassoc X Y
  counit := tensorCoact_counit X Y

variable (E) in
/-- The unit comodule `E`, with coaction `c ↦ c t^0`. -/
def unitObj : GmRep E where
  V := 𝟙_ (ModuleCat.{0} E)
  coact := Finsupp.lsingle 0
  coassoc n := by
    refine LinearMap.ext fun c => ?_
    by_cases h : n = 0
    · subst h; simp
    · simp [Ne.symm h]
  counit := by ext; simp

@[simp] lemma tensorObj_coact (X Y : GmRep E) : (tensorObj X Y).coact = tensorCoact X Y := rfl

lemma associator_comm (X Y Z : GmRep E) :
    (tensorObj X (tensorObj Y Z)).coact ∘ₗ (α_ X.V Y.V Z.V).hom.hom =
      Finsupp.mapRange.linearMap (α_ X.V Y.V Z.V).hom.hom ∘ₗ
        (tensorObj (tensorObj X Y) Z).coact := by
  apply TensorProduct.ext_threefold
  intro x y z
  exact (conv_assoc _ _ _).symm

lemma leftUnitor_comm (X : GmRep E) :
    X.coact ∘ₗ (λ_ X.V).hom.hom =
      Finsupp.mapRange.linearMap (λ_ X.V).hom.hom ∘ₗ (tensorObj (unitObj E) X).coact := by
  apply TensorProduct.ext'
  intro c x
  simp only [LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_hom_leftUnitor,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]
  exact (lid_conv c (X.coact x)).symm

lemma rightUnitor_comm (X : GmRep E) :
    X.coact ∘ₗ (ρ_ X.V).hom.hom =
      Finsupp.mapRange.linearMap (ρ_ X.V).hom.hom ∘ₗ (tensorObj X (unitObj E)).coact := by
  apply TensorProduct.ext'
  intro x c
  simp only [LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_hom_rightUnitor,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  exact (rid_conv c (X.coact x)).symm

/-- `f ⊗ g` as a comodule map. -/
def tensorHom' {X Y X' Y' : GmRep E} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨f.hom ⊗ₘ g.hom, tensorCoact_map f g⟩

instance : MonoidalCategoryStruct (GmRep E) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := ⟨X.V ◁ f.hom, by
    rw [← MonoidalCategory.id_tensorHom]; exact (tensorHom' (𝟙 X) f).comm⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.V, by
    rw [← MonoidalCategory.tensorHom_id]; exact (tensorHom' f (𝟙 Y)).comm⟩
  tensorHom := tensorHom'
  tensorUnit := unitObj E
  associator X Y Z := isoMk (α_ X.V Y.V Z.V) (associator_comm X Y Z)
  leftUnitor X := isoMk (λ_ X.V) (leftUnitor_comm X)
  rightUnitor X := isoMk (ρ_ X.V) (rightUnitor_comm X)

variable (E) in
/-- The monoidal structure of `Rep(𝔾_m)` is that of the underlying spaces. -/
def inducingData : Monoidal.InducingFunctorData (forget E) where
  μIso _ _ := .refl _
  whiskerLeft_eq _ _ _ _ := by ext1; exact TensorProduct.ext rfl
  whiskerRight_eq _ _ := by ext1; exact TensorProduct.ext rfl
  tensorHom_eq _ _ := by ext1; exact TensorProduct.ext rfl
  εIso := .refl _
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

instance : MonoidalCategory (GmRep E) := Monoidal.induced (forget E) (inducingData E)

instance : (forget E).Monoidal := Monoidal.fromInducedMonoidal (forget E) (inducingData E)

end GmRep

section Weight

open GmRep

/-- The point `a ∈ X_*(𝔾_m) = ℤ` of `Gr_{𝔾_m}` as a weight of `Ǧ = 𝔾_m`. -/
abbrev wt (a : Lat) : ℤ := Multiplicative.toAdd a.as

@[simp] lemma wt_tensor (a b : Lat) : wt (a ⊗ b) = wt a + wt b := rfl

@[simp] lemma wt_unit : wt (𝟙_ Lat) = 0 := rfl

lemma wt_injective : Function.Injective wt :=
  fun _ _ h => Discrete.ext (Multiplicative.toAdd.injective h)

/-- Linear maps out of `colim F` are determined on the stalks. -/
lemma colim_ext {F : Sh E} {T : Type} [AddCommGroup T] [Module E T]
    {f g : total.obj F →ₗ[E] T}
    (h : ∀ a y, f ((colimit.ι F.functor a).hom y) = g ((colimit.ι F.functor a).hom y)) :
    f = g := by
  have := colimit.hom_ext (F := F.functor) (f := ModuleCat.ofHom (Y := ModuleCat.of E T) f)
    (f' := ModuleCat.ofHom g) fun a => by ext y; exact h a y
  exact congrArg ModuleCat.Hom.hom this

/-- Linear maps out of `colim F ⊗ colim G` are determined on `ι_a x ⊗ ι_b y`. -/
lemma tensor_colim_ext {F G : Sh E} {T : Type} [AddCommGroup T] [Module E T]
    {f g : total.obj F ⊗[E] total.obj G →ₗ[E] T}
    (h : ∀ a b x y, f ((colimit.ι F.functor a).hom x ⊗ₜ (colimit.ι G.functor b).hom y) =
      g ((colimit.ι F.functor a).hom x ⊗ₜ (colimit.ι G.functor b).hom y)) : f = g := by
  apply TensorProduct.ext
  refine colim_ext fun a x => ?_
  refine colim_ext fun b y => ?_
  exact h a b x y

lemma colimMap_ι_apply {F G : Sh E} (f : F ⟶ G) (a : Lat) (y : F.functor.obj a) :
    (colim.map f.natTrans).hom ((colimit.ι F.functor a).hom y) =
      (colimit.ι G.functor a).hom (f.natTrans.app a y) := by
  change (colimit.ι F.functor a ≫ colim.map f.natTrans).hom y = _
  rw [colimit.ι_map]
  rfl

/-- The coaction of `colim F`: a stalk at `a` has weight `a`. -/
def colimCoact (F : Sh E) : total.obj F →ₗ[E] (ℤ →₀ total.obj F) :=
  (colimit.desc F.functor (Cocone.mk (ModuleCat.of E (ℤ →₀ total.obj F))
    (Discrete.natTrans fun a =>
      ModuleCat.ofHom (Finsupp.lsingle (wt a) ∘ₗ (colimit.ι F.functor a).hom)))).hom

lemma colimCoact_ι (F : Sh E) (a : Lat) (y : F.functor.obj a) :
    colimCoact F ((colimit.ι F.functor a).hom y) =
      Finsupp.single (wt a) ((colimit.ι F.functor a).hom y : total.obj F) := by
  change (colimit.ι F.functor a ≫ colimit.desc F.functor _).hom y = _
  rw [colimit.ι_desc]
  rfl

/-- The projection `colim F → F_a` to the stalk at `a`. -/
def proj (F : Sh E) (a : Lat) : colimit F.functor ⟶ F.functor.obj a :=
  colimit.desc F.functor (Cocone.mk (F.functor.obj a) (Discrete.natTrans fun b =>
    if h : b = a then eqToHom (by subst h; rfl) else 0))

@[reassoc (attr := simp)]
lemma ι_proj (F : Sh E) (a : Lat) : colimit.ι F.functor a ≫ proj F a = 𝟙 _ := by
  simp [proj]

lemma ι_proj_of_ne (F : Sh E) {a b : Lat} (h : b ≠ a) : colimit.ι F.functor b ≫ proj F a = 0 := by
  simp [proj, h]

/-- The `a`-component of the coaction of `colim F` is the stalk at `a`. -/
lemma colimCoact_apply (F : Sh E) (a : Lat) (z : total.obj F) :
    colimCoact F z (wt a) = (colimit.ι F.functor a).hom ((proj F a).hom z) := by
  have : Finsupp.lapply (wt a) ∘ₗ colimCoact F =
      (colimit.ι F.functor a).hom ∘ₗ (proj F a).hom := colim_ext fun b y => by
    change colimCoact F ((colimit.ι F.functor b).hom y) (wt a) =
      (colimit.ι F.functor a).hom ((proj F a).hom ((colimit.ι F.functor b).hom y))
    rw [colimCoact_ι]
    by_cases h : b = a
    · subst h
      have := congrArg (fun f => f.hom y) (ι_proj F b)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_id,
        LinearMap.id_coe, id_eq] at this
      rw [this, Finsupp.single_eq_same]
    · have := congrArg (fun f => f.hom y) (ι_proj_of_ne F h)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at this
      rw [this, map_zero, Finsupp.single_apply, if_neg (fun h' => h (wt_injective h'))]
  exact LinearMap.congr_fun this z

/-- A vector of `colim F` of weight `a` lies in the stalk at `a`. -/
lemma ι_proj_of_weight (F : Sh E) (a : Lat) {z : total.obj F}
    (hz : colimCoact F z = Finsupp.single (wt a) z) :
    (colimit.ι F.functor a).hom ((proj F a).hom z) = z := by
  rw [← colimCoact_apply, hz, Finsupp.single_eq_same]

/-- `Perv_{G_O}(Gr_{𝔾_m}) ⥤ Rep(𝔾_m)` on objects: global sections `⊕_a F_a`, the stalk at
`a ∈ X_*(𝔾_m) = X^*(Ǧ)` placed in weight `a`. -/
abbrev weightObj (F : Sh E) : GmRep E where
  V := total.obj F
  coact := colimCoact F
  coassoc n := colim_ext fun a y => coassoc_of_weight (colimCoact F) (colimCoact_ι F a y) n
  counit := colim_ext fun a y => by
    change sumL E _ (colimCoact F _) = _
    rw [colimCoact_ι, sumL_single]
    rfl

@[simp] lemma weightObj_coact (F : Sh E) : (weightObj F).coact = colimCoact F := rfl

variable (E) in
/-- The weight functor `Perv_{G_O}(Gr_{𝔾_m}) ⥤ Rep(𝔾_m)`. -/
def weightFunctor : Sh E ⥤ GmRep E where
  obj := weightObj
  map {F G} f := ⟨colim.map f.natTrans, colim_ext fun a y => by
    change colimCoact G ((colim.map f.natTrans).hom _) =
      Finsupp.mapRange (colim.map f.natTrans).hom (map_zero _) (colimCoact F _)
    rw [colimCoact_ι, colimMap_ι_apply, colimCoact_ι, Finsupp.mapRange_single, colimMap_ι_apply]⟩
  map_id F := GmRep.hom_ext (colim.map_id F.functor)
  map_comp f g := GmRep.hom_ext (colim.map_comp f.natTrans g.natTrans)

lemma weightFunctor_map_hom {F G : Sh E} (f : F ⟶ G) :
    ((weightFunctor E).map f).hom = colim.map f.natTrans := rfl

instance : (weightFunctor E).Faithful where
  map_injective {F G} f g h := by
    have h' : colim.map f.natTrans = colim.map g.natTrans := congrArg GmRep.Hom.hom h
    have key : ∀ (φ : F ⟶ G) a,
        φ.natTrans.app a = colimit.ι F.functor a ≫ colim.map φ.natTrans ≫ proj G a := by
      intro φ a
      rw [colimit.ι_map_assoc, ι_proj, Category.comp_id]
    exact DayFunctor.hom_ext (NatTrans.ext (funext fun a => by rw [key f a, key g a, h']))

instance : (weightFunctor E).Full where
  map_surjective {F G} φ := by
    refine ⟨DayFunctor.Hom.mk (Discrete.natTrans fun a =>
      colimit.ι F.functor a ≫ φ.hom ≫ proj G a), ?_⟩
    ext1
    rw [weightFunctor_map_hom]
    refine colimit.hom_ext fun a => ?_
    rw [colimit.ι_map]
    ext y
    have hw : colimCoact G (φ.hom.hom ((colimit.ι F.functor a).hom y)) =
        Finsupp.single (wt a) (φ.hom.hom ((colimit.ι F.functor a).hom y) : total.obj G) := by
      have := LinearMap.congr_fun φ.comm ((colimit.ι F.functor a).hom y)
      change colimCoact G (φ.hom.hom ((colimit.ι F.functor a).hom y)) =
        Finsupp.mapRange (M := total.obj F) (N := total.obj G) φ.hom.hom (map_zero _)
          (colimCoact F ((colimit.ι F.functor a).hom y)) at this
      refine this.trans ?_
      rw [colimCoact_ι]
      exact Finsupp.mapRange_single
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact ι_proj_of_weight G a hw

/-- The weight space `V_n` of a comodule. -/
def wtSpace (X : GmRep E) (n : ℤ) : Submodule E X.V :=
  LinearMap.eqLocus X.coact (Finsupp.lsingle n)

/-- The sheaf on `Gr_{𝔾_m}` whose stalk at `a` is the weight space `X_a`. -/
def weightSheaf (X : GmRep E) : Sh E :=
  DayFunctor.mk (Discrete.functor fun m => ModuleCat.of E (wtSpace X (Multiplicative.toAdd m)))

/-- The projection `X → X_n`, `v ↦ v_n`. -/
def wtProj (X : GmRep E) (n : ℤ) : X.V →ₗ[E] wtSpace X n :=
  (Finsupp.lapply n ∘ₗ X.coact).codRestrict (wtSpace X n) fun v =>
    LinearMap.mem_eqLocus.mpr (coassoc_apply X v n)

/-- `⊕_a X_a → X`. -/
def sumWt (X : GmRep E) : colimit (weightSheaf X).functor ⟶ X.V :=
  colimit.desc _ (Cocone.mk X.V (Discrete.natTrans fun a => ModuleCat.ofHom
    (wtSpace X (wt a)).subtype))

lemma sumWt_ι (X : GmRep E) (a : Lat) (w : (weightSheaf X).functor.obj a) :
    (sumWt X).hom ((colimit.ι (weightSheaf X).functor a).hom w) = (w : wtSpace X (wt a)).1 := by
  change (colimit.ι (weightSheaf X).functor a ≫ sumWt X).hom w = _
  rw [sumWt, colimit.ι_desc]
  rfl

/-- `X → ⊕_a X_a`, `v ↦ Σ_n v_n`. -/
def splitWt (X : GmRep E) : X.V →ₗ[E] total.obj (weightSheaf X) :=
  Finsupp.lsum E (fun n => (colimit.ι (weightSheaf X).functor ⟨Multiplicative.ofAdd n⟩).hom ∘ₗ
    wtProj X n) ∘ₗ X.coact

/-- The weight decomposition `⊕_a X_a ≅ X`. -/
def sumWtIso (X : GmRep E) : colimit (weightSheaf X).functor ≅ X.V where
  hom := sumWt X
  inv := ModuleCat.ofHom (splitWt X)
  hom_inv_id := by
    refine colimit.hom_ext fun a => ?_
    ext w
    have hw' : X.coact (w : wtSpace X (wt a)).1 = Finsupp.single (wt a) (w : wtSpace X (wt a)).1 :=
      LinearMap.mem_eqLocus.mp (w : wtSpace X (wt a)).2
    change splitWt X ((sumWt X).hom ((colimit.ι (weightSheaf X).functor a).hom w)) =
      (colimit.ι (weightSheaf X).functor a).hom w
    rw [sumWt_ι]
    change Finsupp.lsum E _ (X.coact _) = _
    rw [hw', Finsupp.lsum_single]
    exact congrArg (colimit.ι (weightSheaf X).functor a).hom (Subtype.ext
      ((congrArg (· (wt a)) hw').trans Finsupp.single_eq_same))
  inv_hom_id := by
    ext v
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq, splitWt, Finsupp.lsum_apply, map_finsuppSum]
    conv_rhs => rw [← X.sum_coact v]
    refine Finsupp.sum_congr fun n _ => ?_
    exact (sumWt_ι X ⟨Multiplicative.ofAdd n⟩ (wtProj X n (X.coact v n))).trans
      ((congrArg (· n) (coassoc_apply X v n)).trans Finsupp.single_eq_same)

lemma sumWtIso_comm (X : GmRep E) :
    X.coact ∘ₗ (sumWtIso X).hom.hom =
      Finsupp.mapRange.linearMap (sumWtIso X).hom.hom ∘ₗ (weightObj (weightSheaf X)).coact :=
  colim_ext fun a w => by
    change X.coact ((sumWt X).hom ((colimit.ι (weightSheaf X).functor a).hom w)) =
      Finsupp.mapRange (sumWt X).hom (map_zero _)
        (colimCoact (weightSheaf X) ((colimit.ι (weightSheaf X).functor a).hom w))
    rw [colimCoact_ι, Finsupp.mapRange_single, sumWt_ι]
    exact LinearMap.mem_eqLocus.mp (w : wtSpace X (wt a)).2

instance : (weightFunctor E).EssSurj where
  mem_essImage X := ⟨weightSheaf X, ⟨GmRep.isoMk (sumWtIso X) (sumWtIso_comm X)⟩⟩

instance : (weightFunctor E).IsEquivalence where

lemma μIso_hom_apply (F G : Sh E) (a b : Lat) (x : F.functor.obj a) (y : G.functor.obj b) :
    (μIso F G).hom.hom ((colimit.ι F.functor a).hom x ⊗ₜ (colimit.ι G.functor b).hom y) =
      (colimit.ι (F ⊗ G).functor (a ⊗ b)).hom (((η F G).app (a, b)).hom (x ⊗ₜ y)) := by
  have := congrArg (fun f => f.hom (x ⊗ₜ y)) (ι_μIso_hom F G a b)
  simpa using this

lemma εIso_comm :
    (weightObj (𝟙_ (Sh E))).coact ∘ₗ (εIso E).hom.hom =
      Finsupp.mapRange.linearMap (εIso E).hom.hom ∘ₗ (unitObj E).coact := by
  refine LinearMap.ext fun c => ?_
  change colimCoact (𝟙_ (Sh E)) ((εIso E).hom.hom c) =
    Finsupp.mapRange (εIso E).hom.hom (map_zero _) (Finsupp.single 0 c)
  rw [Finsupp.mapRange_single]
  change colimCoact _
    ((colimit.ι (𝟙_ (Sh E)).functor (𝟙_ Lat)).hom ((ν Lat (ModuleCat.{0} E)).hom c)) = _
  rw [colimCoact_ι]
  rfl

lemma μIso_comm (F G : Sh E) :
    (weightObj (F ⊗ G)).coact ∘ₗ (μIso F G).hom.hom =
      Finsupp.mapRange.linearMap (μIso F G).hom.hom ∘ₗ
        (GmRep.tensorObj (weightObj F) (weightObj G)).coact :=
  tensor_colim_ext fun a b x y => by
    change colimCoact (F ⊗ G) ((μIso F G).hom.hom
        ((colimit.ι F.functor a).hom x ⊗ₜ (colimit.ι G.functor b).hom y)) =
      Finsupp.mapRange (μIso F G).hom.hom (map_zero _) (conv E _ _
        (colimCoact F ((colimit.ι F.functor a).hom x) ⊗ₜ
          colimCoact G ((colimit.ι G.functor b).hom y)))
    rw [μIso_hom_apply, colimCoact_ι, colimCoact_ι, colimCoact_ι, conv_single,
      Finsupp.mapRange_single, μIso_hom_apply]
    rfl

/-- The weight functor is monoidal: its structure maps are those of `H = colim`
(`totalCoreMonoidal`), which commute with the coactions. -/
def weightCoreMonoidal : (weightFunctor E).CoreMonoidal where
  εIso := GmRep.isoMk (εIso E) εIso_comm
  μIso F G := GmRep.isoMk (μIso F G) (μIso_comm F G)
  μIso_hom_natural_left f X := GmRep.hom_ext (totalCoreMonoidal.μIso_hom_natural_left f X)
  μIso_hom_natural_right X f := GmRep.hom_ext (totalCoreMonoidal.μIso_hom_natural_right X f)
  associativity X Y Z := GmRep.hom_ext (totalCoreMonoidal.associativity X Y Z)
  left_unitality X := GmRep.hom_ext (totalCoreMonoidal.left_unitality X)
  right_unitality X := GmRep.hom_ext (totalCoreMonoidal.right_unitality X)

instance : (weightFunctor E).Monoidal := weightCoreMonoidal.toMonoidal

end Weight

section Model

open GmRep

variable (E) in
/-- The weight equivalence `Perv_{G_O}(Gr_{𝔾_m}) ≌ Rep(𝔾_m)`. -/
abbrev weightEquiv : Sh E ≌ GmRep E := (weightFunctor E).asEquivalence

instance : (weightEquiv E).functor.Monoidal := inferInstanceAs (weightFunctor E).Monoidal

instance : (weightEquiv E).inverse.Monoidal := (weightEquiv E).inverseMonoidal

instance : (weightEquiv E).IsMonoidal := by
  let := (weightEquiv E).toAdjunction.rightAdjointLaxMonoidal
  exact (inferInstance : (weightEquiv E).toAdjunction.IsMonoidal)

variable (E) in
/-- `ω ∘ (weight functor) = H`: the underlying space of `⊕_a F_a` is global sections. -/
def forgetWeightIso : (weightEquiv E).functor ⋙ GmRep.forget E ≅ total (E := E) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

instance : NatTrans.IsMonoidal (forgetWeightIso E).hom where
  unit := by
    ext1
    rfl
  tensor F G := by
    ext1
    exact TensorProduct.ext' fun _ _ => rfl

variable (E) in
/-- `H ∘ S̃ ≅ ω` for `S̃` the inverse of the weight equivalence. -/
def cohomologyIsoGm : (weightEquiv E).inverse ⋙ total (E := E) ≅ GmRep.forget E :=
  Functor.isoWhiskerLeft _ (forgetWeightIso E).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (weightEquiv E).counitIso (GmRep.forget E) ≪≫ Functor.leftUnitor _

instance : NatTrans.IsMonoidal (cohomologyIsoGm E).hom := by
  have h3 := NatTrans.IsMonoidal.comp
    (Functor.whiskerRight (weightEquiv E).counit (GmRep.forget E))
    (Functor.leftUnitor (GmRep.forget E)).hom
  have h2 := NatTrans.IsMonoidal.comp
    (Functor.associator (weightEquiv E).inverse (weightEquiv E).functor (GmRep.forget E)).inv
    (Functor.whiskerRight (weightEquiv E).counit (GmRep.forget E) ≫
      (Functor.leftUnitor (GmRep.forget E)).hom)
  exact NatTrans.IsMonoidal.comp
    (Functor.whiskerLeft (weightEquiv E).inverse (forgetWeightIso E).inv)
    ((Functor.associator (weightEquiv E).inverse (weightEquiv E).functor (GmRep.forget E)).inv ≫
      Functor.whiskerRight (weightEquiv E).counit (GmRep.forget E) ≫
        (Functor.leftUnitor (GmRep.forget E)).hom)

/-- Geometric Satake for the torus `G = 𝔾_m` (`Ǧ = 𝔾_m`) with coefficients `ℚ`, the source's
functors at the smallest reductive group with nontrivial `Gr`:

* `RepG = Rep(𝔾_m)`, comodules over `ℚ[t, t⁻¹]` with the tensor product of comodules, and `ω`
  the underlying space;
* `P = Perv_{G_O}(Gr_{𝔾_m})`: `Gr_{𝔾_m}` is, reduced, the discrete set `X_*(𝔾_m) = ℤ`, a sheaf
  is its family of stalks, and convolution is Day convolution along `+`; `H = H^*(Gr, -)` is the
  sum of the stalks (`total`, monoidal by `totalCoreMonoidal`);
* `S̃` is the inverse of the weight equivalence `weightEquiv`, which puts the stalk at
  `a ∈ X_*(𝔾_m) = X^*(Ǧ)` in weight `a`; `H ∘ S̃ ≅ ω` is `cohomologyIsoGm`;
* loop rotation acts trivially on the discrete `Gr_{𝔾_m}`, so `P' = P`, `forget = 𝟭`, `S = S̃`. -/
def satakeFunctorsGmRep :
    SatakeFunctors ℚ (GmRep ℚ) (GmRep.forget ℚ) (Sh ℚ) (total (E := ℚ)) (Sh ℚ) (𝟭 _) where
  satakeTilde := (weightEquiv ℚ).inverse
  cohomologyIso := cohomologyIsoGm ℚ
  satake := (weightEquiv ℚ).inverse
  forgetIso := Functor.rightUnitor _

end Model

end RT.Witnesses.NumberTheory.Automorphic.LGroup.Unramified
