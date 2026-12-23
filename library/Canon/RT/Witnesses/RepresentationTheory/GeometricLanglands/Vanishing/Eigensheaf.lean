import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Data.Rat.Init

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open CategoryTheory.ShriekSheafFormalism
open scoped ZeroObject

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X` (indexed through `ULift` so that
objects and morphisms live in the same universe). -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.id_app, Sigma.map_id, Discrete.natTrans_app,
        Category.comp_id]
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.comp_app, Discrete.natTrans_app, Sigma.ι_map,
        Category.assoc, Sigma.ι_map_assoc]

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

/-- Naturality of `pushIdIso`. -/
lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- `C_n`: two points (two components). -/
abbrev Cn : Type := Fin 2

/-- `E⁰_n = C_n × Fin 2`. -/
abbrev E0 : Type := Fin 2 ⊗ Fin 2

/-- `ρ⁰_n = pr₁ : E⁰_n → C_n`, surjective. -/
def rho : E0 ⟶ Cn := fst (Fin 2) (Fin 2)

/-- `F_{E,1} = ℚ_ℓ` on `E⁰_1`. -/
def fEn : shModel.D E0 := 𝟙_ (Sh E0)

/-- `S⁰_E = ℚ_ℓ` on `C_n`. -/
def sZero : Sh Cn := 𝟙_ (Sh Cn)

/-- The isomorphism `ρ^*ℚ_ℓ ≅ ℚ_ℓ ⊗ p^*ℚ_ℓ` underlying descent, for `p` the map from `E⁰_1` to the
point. Half Tate twists need a fully faithful embedding of affine schemes in the category of
spaces, which discrete spaces do not admit, so the twist is left out. -/
def descentIso :
    (shModel.pull rho).obj sZero ≅
      fEn ⊗ (shModel.pull (toUnit E0)).obj (𝟙_ (shModel.D (𝟙_ (Type)))) :=
  (Functor.Monoidal.εIso (shModel.pull rho)).symm ≪≫ (λ_ (𝟙_ (Sh E0))).symm ≪≫
    whiskerLeftIso (𝟙_ (Sh E0)) (Functor.Monoidal.εIso (shModel.pull (toUnit E0)))

/-- The Goresky–MacPherson extension of `S⁰_E` to `C_n × S`: the arrow `0 → S⁰_E` (the stalks
at the closed points vanish), along the restriction `Arrow.rightFunc` to the open `C_n × {u}`. -/
def sExt :
    AlgebraicGeometry.Laumon.IntermediateExtension (Arrow.rightFunc (C := Sh Cn)) sZero where
  obj := Arrow.mk (0 : (0 : Sh Cn) ⟶ sZero)
  iso := Iso.refl _
  isZero_of_mono {A} f _ h := by
    have hl : IsZero A.left := IsZero.of_mono f.left (isZero_zero _)
    exact ⟨fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.to_ Y.left) (h.to_ Y.right) (hl.eq_of_src _ _)⟩,
      fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_src _ _) (h.eq_of_src _ _)⟩⟩,
     fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.from_ Y.left) (h.from_ Y.right) (h.eq_of_tgt _ _)⟩,
      fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_tgt _ _) (h.eq_of_tgt _ _)⟩⟩⟩
  isZero_of_epi {B} g _ h := by
    let u : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : Sh Cn)) := Arrow.homMk (𝟙 _) 0 (by simp)
    let v : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : Sh Cn)) := Arrow.homMk 0 0 (by simp)
    have huv : u = v := (cancel_epi g).1
      (Arrow.hom_ext _ _ ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_tgt _ _))
    have hl : IsZero B.left := (IsZero.iff_id_eq_zero _).2 (congrArg CommaMorphism.left huv)
    exact ⟨fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.to_ Y.left) (h.to_ Y.right) (hl.eq_of_src _ _)⟩,
      fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_src _ _) (h.eq_of_src _ _)⟩⟩,
     fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.from_ Y.left) (h.from_ Y.right) (h.eq_of_tgt _ _)⟩,
      fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_tgt _ _) (h.eq_of_tgt _ _)⟩⟩⟩

/-- `S⁰_E = ℚ_ℓ` is not zero: its stalk at `0 ∈ C_1` is `ℚ`. -/
theorem sZero_not_isZero : ¬ IsZero sZero := by
  intro h
  have h0 : IsZero (sZero.obj ⟨⟨0⟩⟩) := h.obj _
  have := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : ℚ)) ((IsZero.iff_id_eq_zero _).1 h0)
  change (1 : ℚ) = 0 at this
  exact one_ne_zero this

/-- Non-degeneracy: the restriction of `S_E` to the open `C_1 × {u}` is not zero. -/
theorem sExt_restrict_not_isZero :
    ¬ IsZero ((Arrow.rightFunc (C := Sh Cn)).obj sExt.obj) :=
  sZero_not_isZero

/-- `ρ = pr₁` is surjective. -/
theorem rho_surjective : Function.Surjective rho := fun c => ⟨(c, 0), rfl⟩

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf
