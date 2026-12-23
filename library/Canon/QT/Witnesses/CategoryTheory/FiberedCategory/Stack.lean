import Canon.CategoryTheory.FiberedCategory.Stack
import Canon.Geometry.Manifold.WithInclusions
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Geometry.Manifold.Instances.Sphere


universe w v u₁ u₂

open CategoryTheory Limits Functor TopologicalSpace CategoryTheory.Prod
open scoped Manifold ContDiff

namespace QT.Witnesses.CategoryTheory.FiberedCategory.Stack

local notation "pr₁" => CategoryTheory.Prod.fst

section Fibration

variable {𝒮 : Type u₁} {𝒟 : Type u₂} [Category.{v} 𝒮] [Category.{v} 𝒟]

theorem prodFst_isStronglyCartesian {R S : 𝒮} {x y : 𝒟} (f : R ⟶ S) (e : x ⟶ y) [IsIso e] :
    (pr₁ 𝒮 𝒟).IsStronglyCartesian f (f ×ₘ e : (R, x) ⟶ (S, y)) where
  toIsHomLift := IsHomLift.map (pr₁ 𝒮 𝒟) (f ×ₘ e : (R, x) ⟶ (S, y))
  universal_property' {a'} g φ' _ := by
    have h₁ : g ≫ f = φ'.1 := by simpa using IsHomLift.fac (pr₁ 𝒮 𝒟) (g ≫ f) φ'
    refine ⟨g ×ₘ (φ'.2 ≫ inv e), ⟨IsHomLift.map (pr₁ 𝒮 𝒟) (g ×ₘ (φ'.2 ≫ inv e)), ?_⟩, ?_⟩
    · exact Prod.hom_ext h₁ (by simp)
    · rintro χ ⟨hχ, rfl⟩
      have : χ.1 = g := by simpa using (IsHomLift.fac (pr₁ 𝒮 𝒟) g χ).symm
      exact Prod.hom_ext this (by simp)

end Fibration

section Glued

variable {𝒮 : Type u₁} {𝒟 : Type u₂} [Category.{v} 𝒮] [Category.{v} 𝒟]
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
  {c : ι → 𝒟} {c₀ : 𝒟} (e : ∀ i, c i ≅ c₀)

def gluedDescentData : DescentData (pr₁ 𝒮 𝒟) sq sq₃ where
  obj₁ i := (U i, c i)
  obj₂ i j := ((sq i j).pullback, c₀)
  obj₃ i j k := ((sq₃ i j k).pullback, c₀)
  fst i j := (sq i j).p₁ ×ₘ (e i).inv
  snd i j := (sq i j).p₂ ×ₘ (e j).inv
  p₁₂ i j k := (sq₃ i j k).p₁₂ ×ₘ 𝟙 c₀
  p₁₃ i j k := (sq₃ i j k).p₁₃ ×ₘ 𝟙 c₀
  p₂₃ i j k := (sq₃ i j k).p₂₃ ×ₘ 𝟙 c₀
  isCartesian_fst _ _ := prodFst_isStronglyCartesian _ _
  isCartesian_snd _ _ := prodFst_isStronglyCartesian _ _
  isCartesian_p₁₂ _ _ _ := prodFst_isStronglyCartesian _ _
  isCartesian_p₁₃ _ _ _ := prodFst_isStronglyCartesian _ _
  isCartesian_p₂₃ _ _ _ := prodFst_isStronglyCartesian _ _
  comm₁ _ _ _ := Prod.hom_ext (by simp) (by simp)
  comm₂ _ _ _ := Prod.hom_ext (by simp) (by simp)
  comm₃ _ _ _ := Prod.hom_ext (by simp) (by simp)

def gluedCube : CartesianCube (pr₁ 𝒮 𝒟) sq sq₃ where
  toDescentData := gluedDescentData sq sq₃ e
  apex := (D, c₀)
  leg i := f i ×ₘ (e i).hom
  apex_over := rfl
  isCartesian_leg _ := prodFst_isStronglyCartesian _ _
  comm₀ i j := Prod.hom_ext (sq i j).condition (by simp [gluedDescentData])

def gluedDescentHom (s : c₀ ⟶ c₀) :
    DescentData.Hom (gluedDescentData sq sq₃ e) (gluedDescentData sq sq₃ e) where
  hom₁ i := 𝟙 (U i) ×ₘ ((e i).hom ≫ s ≫ (e i).inv)
  hom₂ i j := 𝟙 (sq i j).pullback ×ₘ s
  hom₃ i j k := 𝟙 (sq₃ i j k).pullback ×ₘ s
  isHomLift₁ i := IsHomLift.map (pr₁ 𝒮 𝒟)
    (𝟙 (U i) ×ₘ ((e i).hom ≫ s ≫ (e i).inv) : (U i, c i) ⟶ (U i, c i))
  fst _ _ := Prod.hom_ext (by simp [gluedDescentData]) (by simp [gluedDescentData])
  snd _ _ := Prod.hom_ext (by simp [gluedDescentData]) (by simp [gluedDescentData])
  p₁₂ _ _ _ := Prod.hom_ext (by simp [gluedDescentData]) (by simp [gluedDescentData])
  p₁₃ _ _ _ := Prod.hom_ext (by simp [gluedDescentData]) (by simp [gluedDescentData])
  p₂₃ _ _ _ := Prod.hom_ext (by simp [gluedDescentData]) (by simp [gluedDescentData])

def gluedCubeHom (s : c₀ ⟶ c₀) :
    CartesianCube.Hom (gluedCube sq sq₃ e) (gluedCube sq sq₃ e) where
  toHom := gluedDescentHom sq sq₃ e s
  apex := 𝟙 D ×ₘ s
  isHomLift_apex := IsHomLift.map (pr₁ 𝒮 𝒟) (𝟙 D ×ₘ s : (D, c₀) ⟶ (D, c₀))
  leg _ := Prod.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    (by simp [gluedCube, gluedDescentHom, gluedDescentData])

end Glued

section Preorder

variable {α : Type u₁} [SemilatticeInf α]

def infPullback {a b s : α} (f₁ : a ⟶ s) (f₂ : b ⟶ s) : ChosenPullback f₁ f₂ where
  pullback := a ⊓ b
  p₁ := homOfLE inf_le_left
  p₂ := homOfLE inf_le_right
  condition := Subsingleton.elim _ _
  isLimit := PullbackCone.IsLimit.mk _
    (fun t => homOfLE (le_inf (leOfHom t.fst) (leOfHom t.snd)))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

def infPullback₃ {a b c s : α} (f₁ : a ⟶ s) (f₂ : b ⟶ s) (f₃ : c ⟶ s) :
    ChosenPullback₃ (infPullback f₁ f₂) (infPullback f₂ f₃) (infPullback f₁ f₃) where
  chosenPullback := infPullback _ _
  l :=
    { f := homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      f_p₁ := Subsingleton.elim _ _
      f_p₂ := Subsingleton.elim _ _
      f_p := Subsingleton.elim _ _ }

end Preorder

section HalfLines

def halfLine : Bool → Opens ℝ
  | true => ⟨Set.Ioi 0, isOpen_Ioi⟩
  | false => ⟨Set.Iio 1, isOpen_Iio⟩

def halfLineIncl (i : Bool) : halfLine i ⟶ (⊤ : Opens ℝ) := homOfLE le_top

theorem iSup_halfLine : ⨆ i, halfLine i = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [Opens.mem_iSup]
  by_cases hx : 0 < x
  · exact ⟨true, hx⟩
  · exact ⟨false, show x < 1 by linarith [not_lt.1 hx]⟩

def halfLineSq (i j : Bool) : ChosenPullback (halfLineIncl i) (halfLineIncl j) :=
  infPullback _ _

def halfLineSq₃ (i j k : Bool) :
    ChosenPullback₃ (halfLineSq i j) (halfLineSq j k) (halfLineSq i k) :=
  infPullback₃ _ _ _

def halfLineFibre : Bool → Type
  | true => Bool
  | false => Fin 2

def halfLineGlue : ∀ i, halfLineFibre i ≅ Bool
  | true => Iso.refl Bool
  | false => finTwoEquiv.toIso

def boolSwap : Bool ⟶ Bool := (Equiv.swap false true).toIso.hom

def halfLineDescentData :
    DescentData (pr₁ (Opens ℝ) Type) halfLineSq halfLineSq₃ :=
  gluedDescentData halfLineSq halfLineSq₃ halfLineGlue

def halfLineCube : CartesianCube (pr₁ (Opens ℝ) Type) halfLineSq halfLineSq₃ :=
  gluedCube halfLineSq halfLineSq₃ halfLineGlue

def halfLineDescentHom : DescentData.Hom halfLineDescentData halfLineDescentData :=
  gluedDescentHom halfLineSq halfLineSq₃ halfLineGlue boolSwap

def halfLineCubeHom : CartesianCube.Hom halfLineCube halfLineCube :=
  gluedCubeHom halfLineSq halfLineSq₃ halfLineGlue boolSwap

theorem halfLineCubeHom_apex_ne_id : halfLineCubeHom.apex ≠ 𝟙 halfLineCube.apex := by
  intro h
  have := congrArg (fun φ : halfLineCube.apex ⟶ halfLineCube.apex => φ.2 false) h
  exact Bool.noConfusion (this : true = false)

end HalfLines

section Manifolds

noncomputable def circle : ManifoldWithInclusions.{0} 1 :=
  ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩

noncomputable def plane : ManifoldWithInclusions.{0} 2 := ⟨EuclideanSpace ℝ (Fin 2)⟩

noncomputable def planeNeg :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toEquiv := Equiv.neg _
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

noncomputable def planeNegHom : ManifoldWithInclusions.Hom plane plane where
  toFun := planeNeg
  isOpenEmbedding := planeNeg.toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph := planeNeg.isLocalDiffeomorph

end Manifolds

end QT.Witnesses.CategoryTheory.FiberedCategory.Stack
