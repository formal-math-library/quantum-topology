import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg.Sanity
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Nilpotent.Basic


noncomputable section

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg

structure ConjDatum where
  grp (R : CommRingCat.{0}) : Subgroup (GL (Fin 2) R)
  map_grp {R S : CommRingCat.{0}} (f : R ⟶ S) {g : GL (Fin 2) R} :
    g ∈ grp R → Matrix.GeneralLinearGroup.map f.hom g ∈ grp S
  pts (R : CommRingCat.{0}) : Set (GL (Fin 2) R)
  map_pts {R S : CommRingCat.{0}} (f : R ⟶ S) {g : GL (Fin 2) R} :
    g ∈ pts R → Matrix.GeneralLinearGroup.map f.hom g ∈ pts S
  conj_mem {R : CommRingCat.{0}} {h g : GL (Fin 2) R} :
    h ∈ grp R → g ∈ pts R → h * g * h⁻¹ ∈ pts R

namespace ConjDatum

variable (D : ConjDatum) {R S T : CommRingCat.{0}}

@[ext]
structure Obj (R : CommRingCat.{0}) where
  pt : GL (Fin 2) R
  mem : pt ∈ D.pts R

instance (R : CommRingCat.{0}) : Groupoid (D.Obj R) where
  Hom x y := {h : GL (Fin 2) R // h ∈ D.grp R ∧ h * x.pt * h⁻¹ = y.pt}
  id x := ⟨1, one_mem _, by simp⟩
  comp {x _ _} f g := ⟨g.1 * f.1, mul_mem g.2.1 f.2.1, calc
    g.1 * f.1 * x.pt * (g.1 * f.1)⁻¹ = g.1 * (f.1 * x.pt * f.1⁻¹) * g.1⁻¹ := by group
    _ = _ := by rw [f.2.2, g.2.2]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  inv {x y} f := ⟨f.1⁻¹, inv_mem f.2.1, calc
    f.1⁻¹ * y.pt * f.1⁻¹⁻¹ = f.1⁻¹ * (f.1 * x.pt * f.1⁻¹) * f.1⁻¹⁻¹ := by rw [f.2.2]
    _ = x.pt := by group⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

variable {D}

theorem hom_ext {x y : D.Obj R} {f g : x ⟶ y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp]
theorem comp_val {x y z : D.Obj R} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = g.1 * f.1 := rfl

@[simp]
theorem eqToHom_val {x y : D.Obj R} (h : x = y) : (eqToHom h).1 = 1 := by
  subst h
  rfl

variable (D)

@[simps]
def mapObj (f : R ⟶ S) : D.Obj R ⥤ D.Obj S where
  obj x := ⟨Matrix.GeneralLinearGroup.map f.hom x.pt, D.map_pts f x.mem⟩
  map {x y} φ := ⟨Matrix.GeneralLinearGroup.map f.hom φ.1, D.map_grp f φ.2.1, by
    change Matrix.GeneralLinearGroup.map f.hom φ.1 * Matrix.GeneralLinearGroup.map f.hom x.pt *
      (Matrix.GeneralLinearGroup.map f.hom φ.1)⁻¹ = Matrix.GeneralLinearGroup.map f.hom y.pt
    rw [← map_inv, ← map_mul, ← map_mul, φ.2.2]⟩
  map_id _ := hom_ext (map_one _)
  map_comp _ _ := hom_ext (map_mul _ _ _)

def prestack : CommRingCat.{0} ⥤ Grpd.{0, 0} where
  obj R := Grpd.of (D.Obj R)
  map f := D.mapObj f
  map_id R := by
    have h (x : D.Obj R) : (D.mapObj (𝟙 R)).obj x = x := by
      ext1
      simp [CommRingCat.hom_id, Matrix.GeneralLinearGroup.map_id]
    refine CategoryTheory.Functor.ext h fun x y φ => hom_ext ?_
    simp [CommRingCat.hom_id, Matrix.GeneralLinearGroup.map_id]
    rfl
  map_comp f g := by
    have h x : (D.mapObj (f ≫ g)).obj x = (D.mapObj g).obj ((D.mapObj f).obj x) := by
      ext1
      simp [Matrix.GeneralLinearGroup.map_comp_apply]
    refine CategoryTheory.Functor.ext h fun x y φ => hom_ext ?_
    simp [Matrix.GeneralLinearGroup.map_comp_apply]
    rfl

def incl {D' : ConjDatum} (hg : ∀ R, D.grp R ≤ D'.grp R) (hp : ∀ R, D.pts R ⊆ D'.pts R) :
    D.prestack ⟶ D'.prestack where
  app R :=
    { obj x := ⟨x.pt, hp R x.mem⟩
      map φ := ⟨φ.1, hg R φ.2.1, φ.2.2⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  naturality _ _ _ := rfl

theorem grpd_mono {A B : Grpd.{0, 0}} (i : A ⟶ B) (hobj : Function.Injective i.obj)
    (hmap : ∀ {x y : A}, Function.Injective (i.map : (x ⟶ y) → _)) : Mono i := by
  constructor
  intro Z F G h
  have h' : F ⋙ i = G ⋙ i := h
  refine CategoryTheory.Functor.ext (fun z => hobj (CategoryTheory.Functor.congr_obj h' z))
    fun z z' φ => hmap ?_
  simpa [Functor.map_comp, eqToHom_map] using CategoryTheory.Functor.congr_hom h' φ

theorem mono_incl {D' : ConjDatum} (hg : ∀ R, D.grp R ≤ D'.grp R)
    (hp : ∀ R, D.pts R ⊆ D'.pts R) : Mono (D.incl hg hp) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun R => grpd_mono _ ?_ ?_
  · intro x y hxy
    have e := congrArg Obj.pt hxy
    exact Obj.ext e
  · intro x y φ ψ h
    have e := congrArg Subtype.val h
    exact hom_ext e

end ConjDatum

def borelSubgroup (R : CommRingCat.{0}) : Subgroup (GL (Fin 2) R) where
  carrier := {g | g.val 1 0 = 0}
  mul_mem' {g h} hg hh := by
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g * h).val 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  one_mem' := by simp
  inv_mem' {g} hg := by
    change g.val 1 0 = 0 at hg
    change (g⁻¹ : GL (Fin 2) R).val 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [hg]

theorem borel_diag_mul {R : CommRingCat.{0}} {h g : GL (Fin 2) R} (hh : h ∈ borelSubgroup R)
    (hg : g ∈ borelSubgroup R) (i : Fin 2) : (h * g).val i i = h.val i i * g.val i i := by
  change h.val 1 0 = 0 at hh
  change g.val 1 0 = 0 at hg
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hh, hg]

theorem borel_diag_conj {R : CommRingCat.{0}} {h g : GL (Fin 2) R} (hh : h ∈ borelSubgroup R)
    (hg : g ∈ borelSubgroup R) (i : Fin 2) : (h * g * h⁻¹).val i i = g.val i i := by
  have hi : h⁻¹ ∈ borelSubgroup R := inv_mem hh
  have hhg : h * g ∈ borelSubgroup R := mul_mem hh hg
  rw [borel_diag_mul hhg hi, borel_diag_mul hh hg, mul_comm (h.val i i), mul_assoc,
    ← borel_diag_mul hh hi, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, mul_one]

theorem map_mem_borel {R S : CommRingCat.{0}} (f : R ⟶ S) {g : GL (Fin 2) R}
    (hg : g ∈ borelSubgroup R) : Matrix.GeneralLinearGroup.map f.hom g ∈ borelSubgroup S := by
  change g.val 1 0 = 0 at hg
  change f.hom (g.val 1 0) = 0
  rw [hg, map_zero]

def adjointDatum : ConjDatum where
  grp _ := ⊤
  map_grp _ _ _ := Subgroup.mem_top _
  pts _ := Set.univ
  map_pts _ _ _ := Set.mem_univ _
  conj_mem _ _ := Set.mem_univ _

def borelDatum : ConjDatum where
  grp := borelSubgroup
  map_grp f _ := map_mem_borel f
  pts R := borelSubgroup R
  map_pts f _ := map_mem_borel f
  conj_mem hh hg := mul_mem (mul_mem hh hg) (inv_mem hh)

def unipotentDatum : ConjDatum where
  grp := borelSubgroup
  map_grp f _ := map_mem_borel f
  pts R := {g | g ∈ borelSubgroup R ∧ ∀ i, g.val i i = 1}
  map_pts f g hg := ⟨map_mem_borel f hg.1, fun i => by
    change f.hom (g.val i i) = 1
    rw [hg.2 i, map_one]⟩
  conj_mem hh hg := ⟨mul_mem (mul_mem hh hg.1) (inv_mem hh), fun i => by
    rw [borel_diag_conj hh hg.1, hg.2 i]⟩

def completedDatum : ConjDatum where
  grp := borelSubgroup
  map_grp f _ := map_mem_borel f
  pts R := {g | g ∈ borelSubgroup R ∧ ∀ i, IsNilpotent (g.val i i - 1)}
  map_pts f g hg := ⟨map_mem_borel f hg.1, fun i => by
    change IsNilpotent (f.hom (g.val i i) - 1)
    rw [← map_one f.hom, ← map_sub]
    exact (hg.2 i).map f.hom⟩
  conj_mem hh hg := ⟨mul_mem (mul_mem hh hg.1) (inv_mem hh), fun i => by
    rw [borel_diag_conj hh hg.1]
    exact hg.2 i⟩


theorem springerDatumGL2_unipotent_ne_borel :
    ∃ R : CommRingCat.{0}, ∃ b : borelDatum.Obj R, b.pt ∉ unipotentDatum.pts R := by
  refine ⟨CommRingCat.of ℤ, ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1), ?_⟩, ?_⟩
  · show (_ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp
  · rintro ⟨-, h⟩
    have := h 0
    simp at this

section TrivialGroup

open MonoidalCategory Limits AlgebraicGeometry

variable (k : Type) [Field k]

def tensorFlipIso (X : ModuleCat.{0} k) :
    (curriedTensor (ModuleCat.{0} k)).obj X ≅ (curriedTensor (ModuleCat.{0} k)).flip.obj X :=
  NatIso.ofComponents (fun Y => β_ X Y) (fun f => by simp)

instance (X : ModuleCat.{0} k) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} k)).flip.obj X) :=
  preservesColimits_of_natIso (tensorFlipIso k X)

abbrev CVect := CochainComplex (ModuleCat.{0} k) ℤ

instance isMonoidal_homotopyEquivalences :
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{0} k) (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft X _ _ _ := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := X ◁ e.hom, inv := X ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
              ((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyHomInvId _ _).trans
                (Homotopy.ofEq (by exact whiskerLeft_id X _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
              ((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) e.homotopyInvHomId _ _).trans
                (Homotopy.ofEq (by exact whiskerLeft_id X _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ Y
    exact ⟨{ hom := e.hom ▷ Y, inv := e.inv ▷ Y
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
              ((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 Y) _ _).trans
                (Homotopy.ofEq (by exact id_whiskerRight _ Y)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
              ((HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 Y) _ _).trans
                (Homotopy.ofEq (by exact id_whiskerRight _ Y))) }, rfl⟩

abbrev KVect := LocalizedMonoidal (HomotopyCategory.quotient (ModuleCat.{0} k) (ComplexShape.up ℤ))
  (HomologicalComplex.homotopyEquivalences _ _) (Iso.refl _)

abbrev KVect₀ := HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ)

instance : Preadditive (KVect k) := inferInstanceAs (Preadditive (KVect₀ k))
instance : HasZeroObject (KVect k) := inferInstanceAs (HasZeroObject (KVect₀ k))
instance : HasShift (KVect k) ℤ := inferInstanceAs (HasShift (KVect₀ k) ℤ)
instance (n : ℤ) : (shiftFunctor (KVect k) n).Additive :=
  inferInstanceAs (shiftFunctor (KVect₀ k) n).Additive
instance : Pretriangulated (KVect k) := inferInstanceAs (Pretriangulated (KVect₀ k))


def bifunctorIdIso {A B E : Type*} [Category A] [Category B] [Category E] (P : A ⥤ B ⥤ E) :
    P ≅ 𝟭 A ⋙ P ⋙ (Functor.whiskeringLeft _ _ _).obj (𝟭 B) ⋙
      (Functor.whiskeringRight _ _ _).obj (𝟭 E) :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (by simp)) (by
    intros; ext; simp)

theorem not_isZero_unit : ¬ IsZero (𝟙_ (KVect k)) := by
  intro h
  have h₁ : IsZero ((HomotopyCategory.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).obj
      ((HomotopyCategory.quotient _ _).obj (𝟙_ (CVect k)))) := Functor.map_isZero _ h
  have h₂ := h₁.of_iso ((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).symm
  have h₃ := h₂.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{0} k))).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h₃
  exact zero_ne_one (Subsingleton.elim (0 : (𝟙_ (ModuleCat.{0} k) : ModuleCat k)) 1)

end TrivialGroup


end RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg
