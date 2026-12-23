/-
The vector spaces which a linear field theory assigns to the endomorphisms of the unit object.
-/
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.Lemmas.Bicategory.ScalarTwoCell
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The spaces of closed 1-cells

A symmetric monoidal homomorphism to finite semisimple linear categories sends a 1-cell from the
unit object to itself to an endofunctor of a category with one generating object `u`; its space
is `Hom(u, F u)`.  For a bordism bicategory these are the spaces of the closed surfaces.

## Main definitions and results

* `ExtendedTheory.emptySpace`: the functor of these spaces.
* `ExtendedTheory.isClosedValue_of_map_eq`: a scalar which a closed 2-cell induces on the space
  of the identity 1-cell is its value.
* `ExtendedTheory.emptyCoord`: the space of the identity 1-cell is a line.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory FinSemisimpleLinCat

noncomputable section

namespace ReshetikhinTuraev.ExtendedTheory

variable {k : Type w} [Field k] {M : SymMonBicat.{w₁, v₁, u₁}}
  {V : DeligneSymMonBicat.{w, v, u} k}
  (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)

/-- The underlying homomorphism to linear categories. -/
abbrev linearValues : Pseudofunctor M.carrier (FinSemisimpleLinCat.{w, v, u} k) :=
  Z.toPseudofunctor

/-- The comparison of the unit category with the category of the unit object. -/
abbrev unitEquiv : Bicategory.Equivalence (V.monoidal.tensorUnit.unit : FinSemisimpleLinCat k)
    ((linearValues Z).obj M.monoidal.tensorUnit.unit) :=
  Z.ι

/-- The generating object of the category of the unit object. -/
def emptyObj : (linearValues Z).obj M.monoidal.tensorUnit.unit :=
  (unitEquiv Z).hom.functor.obj V.unitObj

/-- The space of a 1-cell from the unit object to itself, functorially in 2-cells. -/
def emptySpace : (M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorUnit.unit) ⥤
    ModuleCat.{v} k where
  obj f := ModuleCat.of k (emptyObj Z ⟶ ((linearValues Z).map f).functor.obj (emptyObj Z))
  map η := ModuleCat.ofHom
    (Linear.rightComp k (emptyObj Z) (NatTrans.app ((linearValues Z).map₂ η) (emptyObj Z)))
  map_id f := by
    ext v
    change v ≫ NatTrans.app ((linearValues Z).map₂ (𝟙 f)) (emptyObj Z) = v
    rw [(linearValues Z).map₂_id]
    exact Category.comp_id v
  map_comp η η' := by
    ext v
    change v ≫ NatTrans.app ((linearValues Z).map₂ (η ≫ η')) (emptyObj Z) =
      (v ≫ NatTrans.app ((linearValues Z).map₂ η) (emptyObj Z)) ≫
        NatTrans.app ((linearValues Z).map₂ η') (emptyObj Z)
    rw [(linearValues Z).map₂_comp, Category.assoc]
    rfl

/-- The vector of the identity 1-cell: the comparison of `Z (𝟙)` with the identity. -/
def emptyVec : (emptySpace Z).obj (𝟙 M.monoidal.tensorUnit.unit) :=
  (appIso ((linearValues Z).mapId M.monoidal.tensorUnit.unit) (emptyObj Z)).inv

/-- The scalar by which a closed 2-cell acts on the space of the identity 1-cell is its value. -/
theorem isClosedValue_of_map_eq (η : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit)
    (z : k) (h : (emptySpace Z).map η (emptyVec Z) = z • emptyVec Z) :
    IsClosedValue (linearValues Z) η z := by
  obtain ⟨z', hz', -⟩ := existsUnique_map₂_app_eq_smul_id (Z := linearValues Z)
      (unitEquiv Z) V.unitObj
    V.unitObj_scalar V.unitObj_generates η
  suffices z' = z by subst this; exact hz'
  have hne : ¬ Limits.IsZero (emptyObj Z) := fun h0 => by
    have hu : Limits.IsZero V.unitObj :=
      (Functor.map_isZero (unitEquiv Z).inv.functor h0).of_iso (unitApp (unitEquiv Z) V.unitObj)
    exact one_ne_zero (V.unitObj_scalar.injective (hu.eq_of_src ((1 : k) • _) ((0 : k) • _)))
  have hs : z' • emptyVec Z = z • emptyVec Z := by
    refine Eq.trans ?_ h
    symm
    change emptyVec Z ≫ NatTrans.app ((linearValues Z).map₂ η) (emptyObj Z) = z' • emptyVec Z
    refine (congrArg (emptyVec Z ≫ ·) (hz' (emptyObj Z))).trans ?_
    refine (Linear.comp_smul (R := k) _ _ _ (emptyVec Z) z' _).trans ?_
    exact congrArg (z' • ·) (Category.comp_id (emptyVec Z))
  refine sub_eq_zero.1 ((smul_eq_zero.1
    ((sub_smul z' z _).trans (sub_eq_zero.2 hs))).resolve_right fun h0 => hne ?_)
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  exact ((appIso ((linearValues Z).mapId M.monoidal.tensorUnit.unit)
    (emptyObj Z)).inv_hom_id).symm.trans ((congrArg (· ≫ _) h0).trans Limits.zero_comp)

/-- An endomorphism which is a scalar after a conjugation is that scalar. -/
theorem eq_smul_id_of_conj {D : Type*} [Category D] [Preadditive D] [Linear k D] {y y' : D}
    (i : y ≅ y') (f : y' ⟶ y') (a : k) (h : i.hom ≫ f ≫ i.inv = a • 𝟙 y) : f = a • 𝟙 y' := by
  rw [← cancel_epi i.hom, ← cancel_mono i.inv, Category.assoc, h]
  simp [Linear.smul_comp, Linear.comp_smul]

/-- The space of the identity 1-cell is the line of its vector. -/
theorem bijective_smul_emptyVec : Function.Bijective fun a : k => a • emptyVec Z := by
  let e := unitEquiv Z
  let i := appIso ((linearValues Z).mapId M.monoidal.tensorUnit.unit) (emptyObj Z)
  have hend : ∀ g : emptyObj Z ⟶ emptyObj Z, ∃ a : k, g = a • 𝟙 (emptyObj Z) := fun g => by
    obtain ⟨a, ha⟩ := V.unitObj_scalar.surjective
      ((unitApp e V.unitObj).hom ≫ e.inv.functor.map g ≫ (unitApp e V.unitObj).inv)
    refine ⟨a, ?_⟩
    have hg : e.inv.functor.map g = e.inv.functor.map (a • 𝟙 (emptyObj Z)) := by
      refine (eq_smul_id_of_conj (unitApp e V.unitObj) _ a ha.symm).trans ?_
      exact ((Functor.map_smul e.inv.functor a (𝟙 (emptyObj Z))).trans
        (congrArg (a • ·) (e.inv.functor.map_id (emptyObj Z)))).symm
    have h := counitApp_naturality e g
    rw [hg, counitApp_naturality e (a • 𝟙 (emptyObj Z)), cancel_epi] at h
    exact h.symm
  have hne : emptyVec Z ≠ 0 := fun h0 => by
    have hu : Limits.IsZero (emptyObj Z) := (Limits.IsZero.iff_id_eq_zero _).2
      (i.inv_hom_id.symm.trans ((congrArg (· ≫ i.hom) h0).trans Limits.zero_comp))
    exact one_ne_zero (V.unitObj_scalar.injective
      (((Functor.map_isZero e.inv.functor hu).of_iso (unitApp e V.unitObj)).eq_of_src
        ((1 : k) • _) ((0 : k) • _)))
  refine ⟨fun a b h => smul_left_injective k hne h, fun v => ?_⟩
  obtain ⟨a, ha⟩ := hend (v ≫ i.hom)
  refine ⟨a, ((Category.comp_id v).symm.trans ((congrArg (v ≫ ·) i.hom_inv_id.symm).trans ?_)).symm⟩
  refine (Category.assoc v i.hom i.inv).symm.trans ((congrArg (· ≫ i.inv) ha).trans ?_)
  exact (Linear.smul_comp (R := k) _ _ _ a _ i.inv).trans
      (congrArg (a • ·) (Category.id_comp i.inv))

/-- The space of the identity 1-cell is a line. -/
def emptyCoord : (emptySpace Z).obj (𝟙 M.monoidal.tensorUnit.unit) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (emptyVec Z))
    (bijective_smul_emptyVec Z)).symm

/-- A closed 2-cell has for value the coordinate of the image of the vector. -/
theorem isClosedValue_emptyCoord
    (η : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit) :
    IsClosedValue Z.toPseudofunctor η (emptyCoord Z ((emptySpace Z).map η (emptyVec Z))) :=
  isClosedValue_of_map_eq Z η _
    ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (emptyVec Z))
      (bijective_smul_emptyVec Z)).apply_symm_apply _).symm

end ReshetikhinTuraev.ExtendedTheory
