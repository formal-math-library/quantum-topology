import Canon.AlgebraicGeometry.IndCoh.IndAffineCo
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

universe u

open CategoryTheory Limits ZeroObject Opposite
open scoped CategoryTheory.Pretriangulated CategoryTheory.Bicategory

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.IndAffineCo

noncomputable section TwoPoints

/-- `Vect = QCoh(pt)` over `ℚ`. -/
abbrev Vect : Type 1 := ModuleCat.{0} ℚ

/-- `QCoh(pt ⊔ pt) = Vect × Vect` is preadditive, componentwise. -/
instance vectPairPreadditive : Preadditive (Vect × Vect) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

@[simp]
lemma vectPair_add_fst {X Y : Vect × Vect} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

@[simp]
lemma vectPair_add_snd {X Y : Vect × Vect} (f g : X ⟶ Y) : (f + g).2 = f.2 + g.2 := rfl

@[simp]
lemma vectPair_comp_fst {X Y Z : Vect × Vect} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

@[simp]
lemma vectPair_comp_snd {X Y Z : Vect × Vect} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).2 = f.2 ≫ g.2 :=
  rfl

@[simp]
lemma vectPair_id_fst (X : Vect × Vect) : (𝟙 X : X ⟶ X).1 = 𝟙 X.1 := rfl

@[simp]
lemma vectPair_id_snd (X : Vect × Vect) : (𝟙 X : X ⟶ X).2 = 𝟙 X.2 := rfl

@[simp]
lemma vectPair_zero_fst {X Y : Vect × Vect} : (0 : X ⟶ Y).1 = 0 := rfl

@[simp]
lemma vectPair_zero_snd {X Y : Vect × Vect} : (0 : X ⟶ Y).2 = 0 := rfl

/-- `(0, 0)` is a zero object of `Vect × Vect`. -/
lemma vectPair_isZero : IsZero ((0, 0) : Vect × Vect) :=
  ⟨fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero _).eq_of_src _ _)
      ((isZero_zero _).eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero _).eq_of_tgt _ _)
      ((isZero_zero _).eq_of_tgt _ _)⟩⟩⟩

instance : HasZeroObject (Vect × Vect) := ⟨⟨_, vectPair_isZero⟩⟩

/-- The componentwise biproduct bicone in `Vect × Vect`. -/
noncomputable def vectPairBicone (X Y : Vect × Vect) : BinaryBicone X Y where
  pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
  fst := (biprod.fst, biprod.fst)
  snd := (biprod.snd, biprod.snd)
  inl := (biprod.inl, biprod.inl)
  inr := (biprod.inr, biprod.inr)
  inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
  inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
  inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
  inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd

instance : HasBinaryBiproducts (Vect × Vect) :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨vectPairBicone X Y,
    isBinaryBilimitOfTotal _ (by apply Prod.ext <;> exact biprod.total)⟩⟩

/-- `ȷ^* = pr₂ : QCoh(pt ⊔ pt) → QCoh(U)`. -/
abbrev restrict₀ : Vect × Vect ⥤ Vect := CategoryTheory.Prod.snd Vect Vect

instance : restrict₀.Additive := ⟨fun {_ _ _ _} => rfl⟩

/-- `ȷ_* = (0, -) : QCoh(U) → QCoh(pt ⊔ pt)`. -/
def extend₀ : Vect ⥤ Vect × Vect where
  obj M := (0, M)
  map f := (𝟙 0, f)

instance : extend₀.Additive :=
  ⟨fun {_ _ _ _} => by apply Prod.ext; exacts [(isZero_zero _).eq_of_src _ _, rfl]⟩

/-- `ι ι^! = (-, 0)`, the part on the closed point. -/
def red₀ : Vect × Vect ⥤ Vect × Vect where
  obj X := (X.1, 0)
  map f := (f.1, 𝟙 0)

instance : red₀.Additive :=
  ⟨fun {_ _ _ _} => by apply Prod.ext; exacts [rfl, (isZero_zero _).eq_of_src _ _]⟩

/-- The homotopy category `QCoh(pt ⊔ pt) = K(Vect × Vect)`. -/
abbrev TwoPt : Type 1 := HomotopyCategory (Vect × Vect) (ComplexShape.up ℤ)

/-- `QCoh(U) = K(Vect)`. -/
abbrev OnePt : Type 1 := HomotopyCategory Vect (ComplexShape.up ℤ)

/-- `ȷ^*` on `K(-)`. -/
abbrev restrictK : TwoPt ⥤ OnePt := restrict₀.mapHomotopyCategory _

/-- `ȷ_*` on `K(-)`. -/
abbrev extendK : OnePt ⥤ TwoPt := extend₀.mapHomotopyCategory _

/-- `ι ι^!` on `K(-)`. -/
abbrev redK : TwoPt ⥤ TwoPt := red₀.mapHomotopyCategory _

/-- Complexes over `Vect × Vect`. -/
abbrev Cx : Type 1 := HomologicalComplex (Vect × Vect) (ComplexShape.up ℤ)

/-- Chain maps over `Vect × Vect` agree when both components agree in every degree. -/
lemma cx_hom_ext {K L : Cx} {f g : K ⟶ L} (h₁ : ∀ n, (f.f n).1 = (g.f n).1)
    (h₂ : ∀ n, (f.f n).2 = (g.f n).2) : f = g :=
  HomologicalComplex.hom_ext _ _ fun n => Prod.ext (h₁ n) (h₂ n)

/-- The unit `K → ȷ_* ȷ^* K = (0, K₂)` on complexes. -/
def unitC (K : Cx) :
    K ⟶ (extend₀.mapHomologicalComplex _).obj ((restrict₀.mapHomologicalComplex _).obj K) where
  f n := (0, 𝟙 _)
  comm' i j _ := by
    apply Prod.ext
    · exact (isZero_zero _).eq_of_tgt _ _
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The inclusion `ȷ_* ȷ^* K = (0, K₂) → K` on complexes. -/
def inclC (K : Cx) :
    (extend₀.mapHomologicalComplex _).obj ((restrict₀.mapHomologicalComplex _).obj K) ⟶ K where
  f n := (0, 𝟙 _)
  comm' i j _ := by
    apply Prod.ext
    · exact (isZero_zero _).eq_of_src _ _
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The projection `K → (K₁, 0)` on complexes. -/
def projRedC (K : Cx) : K ⟶ (red₀.mapHomologicalComplex _).obj K where
  f n := (𝟙 _, 0)
  comm' i j _ := by
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (isZero_zero _).eq_of_tgt _ _

/-- The inclusion `ι ι^! K = (K₁, 0) → K` on complexes. -/
def inclRedC (K : Cx) : (red₀.mapHomologicalComplex _).obj K ⟶ K where
  f n := (𝟙 _, 0)
  comm' i j _ := by
    apply Prod.ext
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (isZero_zero _).eq_of_src _ _

/-- The unit `Id → ȷ_* ȷ^*` on `K(Vect × Vect)`. -/
def unitK : 𝟭 TwoPt ⟶ restrictK ⋙ extendK where
  app F := (HomotopyCategory.quotient _ _).map (unitC F.as)
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    change (HomotopyCategory.quotient _ _).map (f ≫ unitC L) =
      (HomotopyCategory.quotient _ _).map (unitC K ≫ (extend₀.mapHomologicalComplex _).map
        ((restrict₀.mapHomologicalComplex _).map f))
    congr 1

/-- The counit `ι ι^! → Id` on `K(Vect × Vect)`. -/
def counitRedK : redK ⟶ 𝟭 TwoPt where
  app F := (HomotopyCategory.quotient _ _).map (inclRedC F.as)
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    change (HomotopyCategory.quotient _ _).map ((red₀.mapHomologicalComplex _).map f ≫
      inclRedC L) = (HomotopyCategory.quotient _ _).map (inclRedC K ≫ f)
    congr 1
    refine cx_hom_ext (fun n => ?_) (fun n => (isZero_zero _).eq_of_src _ _)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- `ȷ^* ⊣ ȷ_*` on homotopy categories, with counit the identity `ȷ^* ȷ_* = Id`. -/
def adjK : restrictK ⊣ extendK := Adjunction.mkOfUnitCounit
  { unit := unitK
    counit :=
      { app := fun G => 𝟙 G
        naturality := by
          rintro ⟨K⟩ ⟨L⟩ f
          obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
          rfl }
    left_triangle := by
      ext ⟨K⟩
      change (HomotopyCategory.quotient _ _).map ((restrict₀.mapHomologicalComplex _).map
        (unitC K) ≫ 𝟙 _) = (HomotopyCategory.quotient _ _).map (𝟙 _)
      congr 1
    right_triangle := by
      ext ⟨G⟩
      change (HomotopyCategory.quotient _ _).map (unitC ((extend₀.mapHomologicalComplex _).obj G) ≫
        (extend₀.mapHomologicalComplex _).map (𝟙 _)) = (HomotopyCategory.quotient _ _).map (𝟙 _)
      congr 1
      refine cx_hom_ext (fun n => (isZero_zero _).eq_of_src _ _) (fun n => ?_)
      exact Category.comp_id _ }

/-- The counit of `ȷ^* ⊣ ȷ_*` is invertible (`ȷ_*` is fully faithful). -/
instance : IsIso adjK.counit :=
  have : ∀ G, IsIso (adjK.counit.app G) := fun G => (inferInstance : IsIso (𝟙 G))
  NatIso.isIso_of_isIso_app _

/-- `ι^!(F)` lies in `𝒜_red`: `ȷ^* (F₁, 0) = 0`. -/
lemma isZero_restrict_red (F : TwoPt) : IsZero (restrictK.obj (redK.obj F)) := by
  obtain ⟨K⟩ := F
  refine Functor.map_isZero (HomotopyCategory.quotient Vect _) ?_
  exact ⟨fun L => ⟨⟨⟨0⟩, fun f => HomologicalComplex.hom_ext _ _ fun n =>
      (isZero_zero _).eq_of_src _ _⟩⟩,
    fun L => ⟨⟨⟨0⟩, fun f => HomologicalComplex.hom_ext _ _ fun n =>
      (isZero_zero _).eq_of_tgt _ _⟩⟩⟩

/-- A composite of chain maps equal to the identity stays so in `K(-)`. -/
lemma q_comp_eq_id {X Y : Cx} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) :
    (HomotopyCategory.quotient _ _).map a ≫ (HomotopyCategory.quotient _ _).map b = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- A composite of chain maps equal to zero stays so in `K(-)`. -/
lemma q_comp_eq_zero {X Y Z : Cx} (a : X ⟶ Y) (b : Y ⟶ Z) (h : a ≫ b = 0) :
    (HomotopyCategory.quotient _ _).map a ≫ (HomotopyCategory.quotient _ _).map b = 0 := by
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_zero]

/-- `F = ι ι^! F ⊕ ȷ_* ȷ^* F` in `K(Vect × Vect)`, as a binary bicone. -/
abbrev splitBicone (K : Cx) :
    BinaryBicone (redK.obj ((HomotopyCategory.quotient _ _).obj K))
      (extendK.obj (restrictK.obj ((HomotopyCategory.quotient _ _).obj K))) where
  pt := (HomotopyCategory.quotient _ _).obj K
  fst := (HomotopyCategory.quotient _ _).map (projRedC K)
  snd := (HomotopyCategory.quotient _ _).map (unitC K)
  inl := (HomotopyCategory.quotient _ _).map (inclRedC K)
  inr := (HomotopyCategory.quotient _ _).map (inclC K)
  inl_fst := q_comp_eq_id _ _
    (cx_hom_ext (fun _ => Category.id_comp _) (fun _ => (isZero_zero _).eq_of_src _ _))
  inl_snd := q_comp_eq_zero _ _
    (cx_hom_ext (fun _ => (isZero_zero _).eq_of_tgt _ _) (fun _ => (isZero_zero _).eq_of_src _ _))
  inr_fst := q_comp_eq_zero _ _
    (cx_hom_ext (fun _ => (isZero_zero _).eq_of_src _ _) (fun _ => (isZero_zero _).eq_of_tgt _ _))
  inr_snd := q_comp_eq_id _ _
    (cx_hom_ext (fun _ => (isZero_zero _).eq_of_src _ _) (fun _ => Category.id_comp _))

/-- The splitting bicone is a biproduct: `p₁ i₁ + p₂ i₂ = 𝟙`. -/
lemma splitBicone_total (K : Cx) :
    (splitBicone K).fst ≫ (splitBicone K).inl + (splitBicone K).snd ≫ (splitBicone K).inr =
      𝟙 _ := by
  have h : projRedC K ≫ inclRedC K + unitC K ≫ inclC K = 𝟙 K := by
    refine cx_hom_ext (fun n => ?_) (fun n => ?_)
    · simp [projRedC, inclRedC, unitC, inclC]
      exact Category.id_comp _
    · simp [projRedC, inclRedC, unitC, inclC]
      exact Category.id_comp _
  have h' := congrArg (HomotopyCategory.quotient (Vect × Vect) (ComplexShape.up ℤ)).map h
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The splitting `F ≅ ι ι^! F ⊞ ȷ_* ȷ^* F` in `K(Vect × Vect)`. -/
def splitIso (K : Cx) : (HomotopyCategory.quotient _ _).obj K ≅
    redK.obj ((HomotopyCategory.quotient _ _).obj K) ⊞
      extendK.obj (restrictK.obj ((HomotopyCategory.quotient _ _).obj K)) :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal (splitBicone K) (splitBicone_total K))

/-- The fibre triangle `ι^! F → F → ȷ_* ȷ^* F → ι^! F[1]` is distinguished. -/
lemma fibreTriangle_distinguished (K : Cx) :
    Pretriangulated.Triangle.mk (counitRedK.app ((HomotopyCategory.quotient _ _).obj K))
      (adjK.unit.app ((HomotopyCategory.quotient _ _).obj K)) 0 ∈ distTriang TwoPt := by
  refine Pretriangulated.isomorphic_distinguished _
    (Pretriangulated.binaryBiproductTriangle_distinguished
      (redK.obj ((HomotopyCategory.quotient _ _).obj K))
      (extendK.obj (restrictK.obj ((HomotopyCategory.quotient _ _).obj K)))) _
    (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (splitIso K) (Iso.refl _) ?_ ?_ ?_)
  · change (splitBicone K).inl ≫ (splitIso K).hom = 𝟙 _ ≫ biprod.inl
    apply biprod.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (biprod.lift_fst _ _)).trans ((splitBicone K).inl_fst.trans (by simp)))
    · exact (Category.assoc _ _ _).trans
        ((congrArg _ (biprod.lift_snd _ _)).trans ((splitBicone K).inl_snd.trans (by simp)))
  · change (splitBicone K).snd ≫ 𝟙 _ = (splitIso K).hom ≫ biprod.snd
    exact (Category.comp_id _).trans (biprod.lift_snd _ _).symm
  · exact zero_comp.trans comp_zero.symm

/-- The colocalization `ι^!` of GLC V §1.3.2 for `X = pt ⊔ pt` over `ℚ` with the open
embedding `ȷ : U = pt → X` of the second point: `𝒜 = QCoh(X) = K(Vect × Vect)`,
`ℬ = QCoh(U) = K(Vect)`, `ȷ^* = pr₂`, `ȷ_* = (0, -)`, `𝒜_red = {F | ȷ^* F ≃ 0}`,
`ι^!(F₁, F₂) = (F₁, 0)`, and the fibre triangle `ι^! F → F → ȷ_* ȷ^* F → ι^! F[1]` is the split
triangle of `F = (F₁, 0) ⊕ (0, F₂)`. -/
def twoPointClosedColocalization :
    CategoryTheory.Pretriangulated.ClosedColocalization TwoPt OnePt where
  restrict := restrictK
  extend := extendK
  adj := adjK
  iotaShriek := ObjectProperty.lift _ redK isZero_restrict_red
  counit := counitRedK
  connecting _ := 0
  distinguished F := fibreTriangle_distinguished F.as

end TwoPoints

end RT.Witnesses.AlgebraicGeometry.IndCoh.IndAffineCo
