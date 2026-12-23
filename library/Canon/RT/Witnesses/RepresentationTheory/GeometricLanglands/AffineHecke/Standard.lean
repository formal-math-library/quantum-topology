import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Standard
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe u

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.Standard

/-- A constructible sheaf on `[0, 1)` for the stratification `{0} ⊔ (0, 1)`: a representation of
the exit-path category `0 → η`, i.e. stalks `K₀`, `K_η` and the specialisation `K₀ ⟶ K_η`. -/
structure ExitPathRep (C : Type (u + 1)) [Category.{u} C] where
  /-- The stalk at the closed point `0`. -/
  stalk₀ : C
  /-- The stalk on the open stratum `(0, 1)`. -/
  stalkη : C
  /-- The specialisation map. -/
  sp : stalk₀ ⟶ stalkη

namespace ExitPathRep

variable {C : Type (u + 1)} [Category.{u} C]

/-- A morphism of exit-path representations. -/
@[ext]
structure Hom (K L : ExitPathRep C) where
  /-- The map on stalks at `0`. -/
  f₀ : K.stalk₀ ⟶ L.stalk₀
  /-- The map on stalks at `η`. -/
  fη : K.stalkη ⟶ L.stalkη
  comm : f₀ ≫ L.sp = K.sp ≫ fη := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category.{u} (ExitPathRep C) where
  Hom := Hom
  id K := { f₀ := 𝟙 _, fη := 𝟙 _ }
  comp φ ψ := { f₀ := φ.f₀ ≫ ψ.f₀, fη := φ.fη ≫ ψ.fη }

@[simp] theorem id_f₀ (K : ExitPathRep C) : Hom.f₀ (𝟙 K) = 𝟙 K.stalk₀ := rfl
@[simp] theorem id_fη (K : ExitPathRep C) : Hom.fη (𝟙 K) = 𝟙 K.stalkη := rfl
@[simp] theorem comp_f₀ {K L M : ExitPathRep C} (φ : K ⟶ L) (ψ : L ⟶ M) :
    (φ ≫ ψ).f₀ = φ.f₀ ≫ ψ.f₀ := rfl
@[simp] theorem comp_fη {K L M : ExitPathRep C} (φ : K ⟶ L) (ψ : L ⟶ M) :
    (φ ≫ ψ).fη = φ.fη ≫ ψ.fη := rfl

@[ext]
theorem hom_ext {K L : ExitPathRep C} {φ ψ : K ⟶ L} (h₀ : φ.f₀ = ψ.f₀) (hη : φ.fη = ψ.fη) :
    φ = ψ :=
  Hom.ext h₀ hη

/-- An exit-path representation with both stalks zero is zero. -/
theorem isZero_of_stalks {K : ExitPathRep C} (h₀ : IsZero K.stalk₀) (hη : IsZero K.stalkη) :
    IsZero K where
  unique_to _ := ⟨⟨⟨{ f₀ := h₀.to_ _, fη := hη.to_ _, comm := h₀.eq_of_src _ _ }⟩,
    fun _ => hom_ext (h₀.eq_of_src _ _) (hη.eq_of_src _ _)⟩⟩
  unique_from _ := ⟨⟨⟨{ f₀ := h₀.from_ _, fη := hη.from_ _, comm := hη.eq_of_tgt _ _ }⟩,
    fun _ => hom_ext (h₀.eq_of_tgt _ _) (hη.eq_of_tgt _ _)⟩⟩

end ExitPathRep

section Sierpinski

variable (C : Type (u + 1)) [Category.{u} C] [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C]

open ZeroObject ExitPathRep

/-- `j_!` for the open stratum: extension by zero, `A ↦ (0 ⟶ A)`. -/
@[simps]
abbrev openLowerShriek : C ⥤ ExitPathRep C where
  obj A := ⟨0, A, 0⟩
  map f := { f₀ := 0, fη := f }

/-- `j_*` for the open stratum: `A ↦ (A ⟶ A)`. -/
@[simps]
abbrev openLowerStar : C ⥤ ExitPathRep C where
  obj A := ⟨A, A, 𝟙 A⟩
  map f := { f₀ := f, fη := f }

/-- `j^* = j^!` for the open stratum: the stalk `K ↦ K_η`. -/
@[simps]
abbrev openRestrict : ExitPathRep C ⥤ C where
  obj K := K.stalkη
  map φ := φ.fη

/-- `i_! = i_*` for the closed point: `B ↦ (B ⟶ 0)`. -/
@[simps]
abbrev closedLowerStar : C ⥤ ExitPathRep C where
  obj B := ⟨B, 0, 0⟩
  map f := { f₀ := f, fη := 0 }

/-- `i^*` for the closed point: the stalk `K ↦ K₀`. -/
@[simps]
abbrev closedRestrict : ExitPathRep C ⥤ C where
  obj K := K.stalk₀
  map φ := φ.f₀

/-- `i^!` for the closed point: sections supported at `0`, `K ↦ ker (K₀ ⟶ K_η)`. -/
@[simps]
abbrev closedUpperShriek : ExitPathRep C ⥤ C where
  obj K := kernel K.sp
  map φ := kernel.map _ _ φ.f₀ φ.fη φ.comm.symm

/-- `j_! ⊣ j^!` for the open stratum. -/
@[simps]
def openAdjShriek : openLowerShriek C ⊣ openRestrict C where
  unit := { app := fun A => 𝟙 A }
  counit := { app := fun K => { f₀ := 0, fη := 𝟙 K.stalkη } }

/-- `j^* ⊣ j_*` for the open stratum. -/
@[simps]
def openAdjStar : openRestrict C ⊣ openLowerStar C where
  unit := { app := fun K => { f₀ := K.sp, fη := 𝟙 K.stalkη } }
  counit := { app := fun A => 𝟙 A }

/-- `i^* ⊣ i_*` for the closed point. -/
@[simps]
def closedAdjStar : closedRestrict C ⊣ closedLowerStar C where
  unit := { app := fun K => { f₀ := 𝟙 K.stalk₀, fη := 0 } }
  counit := { app := fun B => 𝟙 B }

/-- `i_! ⊣ i^!` for the closed point. -/
@[simps]
def closedAdjShriek : closedLowerStar C ⊣ closedUpperShriek C where
  unit := { app := fun B => kernel.lift _ (𝟙 B) (by simp) }
  counit := { app := fun K => { f₀ := kernel.ι K.sp, fη := 0 } }

omit [HasKernels C] in
/-- `j_!` is fully faithful. -/
theorem isIso_openAdjShriek_unit : IsIso (openAdjShriek C).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => show IsIso (𝟙 A) from inferInstance

omit [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] in
/-- `j_*` is fully faithful. -/
theorem isIso_openAdjStar_counit : IsIso (openAdjStar C).counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => show IsIso (𝟙 A) from inferInstance

omit [HasKernels C] in
/-- `i_*` is fully faithful. -/
theorem isIso_closedAdjStar_counit : IsIso (closedAdjStar C).counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun B => show IsIso (𝟙 B) from inferInstance

/-- `i_!` is fully faithful: `ker (B ⟶ 0) = B`. -/
theorem isIso_closedAdjShriek_unit : IsIso (closedAdjShriek C).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun B =>
    show IsIso (kernel.lift (0 : B ⟶ 0) (𝟙 B) (by simp)) from
      ⟨⟨kernel.ι _, by simp, by ext; simp⟩⟩

end Sierpinski

/-- The stratification of a space by itself as its only stratum, on any triangulated category of
sheaves: all four functors are the identity. -/
def oneStratum.{w, v} (D : Type w) [hC : Category.{v} D] [hP : Preadditive D] [HasZeroObject D]
    [hS : HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [hT : Pretriangulated D]
    [IsTriangulated D] : StratifiedCategory Unit D where
  Stratum _ := D
  category _ := hC
  preadditive _ := hP
  hasZeroObject _ := inferInstance
  hasShift _ := hS
  additive_shiftFunctor _ _ := inferInstance
  pretriangulated _ := hT
  isTriangulated _ := inferInstance
  lowerShriek _ := 𝟭 D
  upperShriek _ := 𝟭 D
  upperStar _ := 𝟭 D
  lowerStar _ := 𝟭 D
  commShift_lowerShriek _ := inferInstance
  commShift_upperShriek _ := inferInstance
  commShift_upperStar _ := inferInstance
  commShift_lowerStar _ := inferInstance
  adjShriek _ := Adjunction.id
  adjStar _ := Adjunction.id
  isTriangulated_adjShriek _ := inferInstance
  isTriangulated_adjStar _ := inferInstance
  isIso_unit _ :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => show IsIso (𝟙 A) from inferInstance
  isIso_counit _ :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => show IsIso (𝟙 A) from inferInstance
  lowerShriekCompUpperStarIso _ := Functor.leftUnitor _
  lowerStarCompUpperShriekIso _ := Functor.leftUnitor _
  isZero_upperStar_lowerShriek h _ := (h (Subsingleton.elim _ _)).elim
  isZero_upperShriek_lowerStar h _ := (h (Subsingleton.elim _ _)).elim
  isZero_of_upperStar _ h := h ()

/-- The stratification of a point, on the homotopy category of cochain complexes of `ℚ`-vector
spaces.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1. -/
def pointStratification :
    StratifiedCategory Unit (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :=
  oneStratum _

/-- `F ≃ Hom_ℚ(ℚ, F)`, `x ↦ (1 ↦ x)`. -/
def homRatEquiv (F : ModuleCat.{0} ℚ) : F ≃ₗ[ℚ] (ModuleCat.of ℚ ℚ ⟶ F) where
  toFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F x)
  invFun f := f.hom 1
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv x := by simp
  right_inv f := by ext; simp

/-- `F ≅ Hom_ℚ(ℚ, F)` in `ModuleCat ℚ`. -/
def homRatIso (F : ModuleCat.{0} ℚ) : F ≅ ModuleCat.of ℚ (ModuleCat.of ℚ ℚ ⟶ F) :=
  (homRatEquiv F).toModuleIso

theorem homRatIso_naturality {F G : ModuleCat.{0} ℚ} (g : F ⟶ G) :
    g ≫ (homRatIso G).hom = (homRatIso F).hom ≫
      ((linearCoyoneda ℚ (ModuleCat.{0} ℚ)).obj (Opposite.op (ModuleCat.of ℚ ℚ))).map g := by
  ext x : 2
  ext : 2
  simp [homRatIso, homRatEquiv, linearCoyoneda]

/-- For `G` trivial, `Whit!(G) = Whit*(G) = Vect_ℚ` with the pairing `⟨F, N⟩ = F ⊗ N`; the
costandard object is `∇ = ℚ`, with `⟨F, ℚ⟩ = F ⊗ ℚ ≅ F ≅ Hom(ℚ, F)`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §1.4.9. -/
def vectCostandard :
    WhittakerCostandard ℚ (MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ))
      (ModuleCat.of ℚ ℚ) where
  obj := ModuleCat.of ℚ ℚ
  iso := rightUnitorNatIso (ModuleCat.{0} ℚ) ≪≫
    NatIso.ofComponents homRatIso fun g => homRatIso_naturality g

end RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.Standard
