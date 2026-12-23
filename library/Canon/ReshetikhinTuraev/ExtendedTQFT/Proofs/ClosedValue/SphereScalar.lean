/-
The scalar of the birth followed by the death of a ball in the data of a modular category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.Lemmas.DelignePseudomonoid.Extension
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.Bridge

/-!
# The scalar of the sphere in a modular object

Let the trace on the category of the data of a modular object be `ρ⁻¹` times that of the ribbon
structure.  The transpose of the unit of `e ⊣ ē` turns the trace on the unit category of the
composite `ν ≫ ν†` into the trace of the unit object.  So the 3-sphere, for which `ν ≫ ν†`
stands, gets the scalar `ρ⁻¹`.

## Main results

* `tr_nu_comp_nuDagger`: the trace of the composite.
* `app_nu_comp_nuDagger`: the scalar `ρ⁻¹`.
* `isClosedValue_of_transformation`: the scalar of a closed 2-cell along an equivalence of field
  theories is its value.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat LinearTrace

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The cell of a birth followed by a death at an object of the unit category. -/
abbrev sphereApp (x : V.monoidal.tensorUnit.unit.carrier) : x ⟶ x :=
  let U : FinSemisimpleLinCat.{w, v, u} k := V.monoidal.tensorUnit.unit
  NatTrans.app (show 𝟙 U ⟶ 𝟙 U from
    (data K θ adjm adje tA t₂ t₁).nu ≫ (data K θ adjm adje tA t₂ t₁).nuDagger) x

/-- The trace of a birth followed by a death is the trace of the unit object. -/
theorem tr_nu_comp_nuDagger :
    t₁.tr V.unitObj (sphereApp K θ adjm adje tA t₂ t₁ V.unitObj) =
      tA.tr (𝟙_ A.carrier) (𝟙 _) := by
  refine (tr_comp_unitDaggerApp t₁ tA adje (adje.unit.app V.unitObj)).trans ?_
  refine (congrArg (tA.tr (K.e.functor.obj V.unitObj))
    (adje.left_triangle_components V.unitObj)).trans ?_
  calc tA.tr _ (𝟙 (K.e.functor.obj V.unitObj))
      = tA.tr _ (K.ν.inv ≫ K.ν.hom) := by rw [Iso.inv_hom_id]
    _ = tA.tr (𝟙_ A.carrier) (K.ν.hom ≫ K.ν.inv) := tA.comm _ _
    _ = _ := by rw [Iso.hom_inv_id]

variable [RightRigidCategory A.carrier]

/-- **The scalar of the sphere**: a birth followed by a death is `ρ⁻¹` on every object. -/
theorem app_nu_comp_nuDagger (hθ : TensorCat.IsRibbon θ) {ρ : k}
    (hne : 𝟙 (𝟙_ A.carrier) ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a)
    (x : V.monoidal.tensorUnit.unit.carrier) :
    sphereApp K θ adjm adje tA t₂ t₁ x = ρ⁻¹ • 𝟙 x := by
  have h1 : tA.tr (𝟙_ A.carrier) (𝟙 _) = ρ⁻¹ := by
    refine eq_inv_of_mul_eq_one_right (TensorCat.smul_id_injective k hne ?_)
    exact (htA _ _).symm.trans ((ribbonDim_unit θ hθ.1.app_unit).trans (one_smul k _).symm)
  have h0 : sphereApp K θ adjm adje tA t₂ t₁ V.unitObj = ρ⁻¹ • 𝟙 V.unitObj := by
    obtain ⟨a, ha⟩ := V.exists_eq_smul (sphereApp K θ adjm adje tA t₂ t₁ V.unitObj)
    rw [ha, ← h1, ← tr_nu_comp_nuDagger K θ adjm adje tA t₂ t₁, ha, ht₁]
  obtain ⟨n, _, p, t, hpt⟩ := V.generates_unitObj x
  calc sphereApp K θ adjm adje tA t₂ t₁ x
      = (∑ i, p i ≫ t i) ≫ sphereApp K θ adjm adje tA t₂ t₁ x := by rw [hpt, Category.id_comp]
    _ = ∑ i, p i ≫ t i ≫ sphereApp K θ adjm adje tA t₂ t₁ x := by simp [Preadditive.sum_comp]
    _ = ∑ i, p i ≫ sphereApp K θ adjm adje tA t₂ t₁ V.unitObj ≫ t i := by
        refine Finset.sum_congr rfl fun i _ => congrArg (p i ≫ ·) ?_
        let U : FinSemisimpleLinCat.{w, v, u} k := V.monoidal.tensorUnit.unit
        exact NatTrans.naturality (show 𝟙 U ⟶ 𝟙 U from
          (data K θ adjm adje tA t₂ t₁).nu ≫ (data K θ adjm adje tA t₂ t₁).nuDagger) (t i)
    _ = ρ⁻¹ • 𝟙 x := by
        rw [h0, ← hpt, Finset.smul_sum]
        simp

end BordismPresentation.SignatureTheory

namespace ReshetikhinTuraev.ExtendedTheory

open FinSemisimpleLinCat Bicategory

variable {k : Type w} [Field k] {K : Type u₁} [Bicategory.{w₁, v₁} K]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A 2-cell that is a scalar after a transformation with an equivalence at its target is that
scalar before it. -/
theorem app_map₂_eq_smul_of_transformation
    {F₁ F₂ : Pseudofunctor K (FinSemisimpleLinCat.{w, v, u} k)}
    (η : Pseudofunctor.StrongTrans F₁ F₂) {a b : K} (h : Bicategory.IsEquivalence (η.app b))
    {f : a ⟶ b} (c : f ⟶ f) {z : k}
    (hc : ∀ y, NatTrans.app (F₂.map₂ c) y = z • 𝟙 ((F₂.map f).functor.obj y)) (x : F₁.obj a) :
    NatTrans.app (F₁.map₂ c) x = z • 𝟙 ((F₁.map f).functor.obj x) := by
  refine (bijective_map_app η h _ _).1 ?_
  change (η.app b).functor.map (NatTrans.app (F₁.map₂ c) x) =
    (η.app b).functor.map (z • 𝟙 ((F₁.map f).functor.obj x))
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  let n := (cellIso (η.naturality f)).app x
  have hn : (η.app b).functor.map (NatTrans.app (F₁.map₂ c) x) ≫ n.hom =
      n.hom ≫ NatTrans.app (F₂.map₂ c) ((η.app a).functor.obj x) :=
    congrArg (fun t => NatTrans.app t x) (η.naturality_naturality c)
  rw [hc] at hn
  refine (cancel_mono n.hom).1 (hn.trans ?_)
  exact (Linear.comp_smul (R := k) _ _ _ n.hom z _).trans ((congrArg (z • ·)
    ((Category.comp_id n.hom).trans (Category.id_comp n.hom).symm)).trans
      (Linear.smul_comp (R := k) _ _ _ z _ n.hom).symm)

/-- A closed 2-cell that comes, up to a change of its 1-cell, from a 2-cell which an equivalent
theory takes to a scalar has this scalar for value. -/
theorem isClosedValue_of_transformation (W : Pseudofunctor K B)
    (Z : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k))
    {G : Pseudofunctor K (FinSemisimpleLinCat.{w, v, u} k)}
    (η : Pseudofunctor.StrongTrans (W.comp Z) G) {a : K}
    (h : Bicategory.IsEquivalence (η.app a)) {f : a ⟶ a} (c : f ⟶ f) {z : k}
    (hc : ∀ y, NatTrans.app (G.map₂ c) y = z • 𝟙 ((G.map f).functor.obj y))
    (j : 𝟙 (W.obj a) ≅ W.map f) : IsClosedValue Z (j.hom ≫ W.map₂ c ≫ j.inv) z := fun x => by
  let x' : (W.comp Z).obj a := x
  have hx : NatTrans.app (Z.map₂ (W.map₂ c)) x = z • 𝟙 ((Z.map (W.map f)).functor.obj x) :=
    app_map₂_eq_smul_of_transformation η h c hc x'
  rw [Z.map₂_comp, Z.map₂_comp]
  change NatTrans.app (Z.map₂ j.hom) x ≫ NatTrans.app (Z.map₂ (W.map₂ c)) x ≫
    NatTrans.app (Z.map₂ j.inv) x = _
  rw [hx, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  refine congrArg (z • ·) ?_
  exact congrArg (fun t => NatTrans.app t x)
    ((Z.map₂_comp j.hom j.inv).symm.trans ((congrArg Z.map₂ j.hom_inv_id).trans (Z.map₂_id _)))

end ReshetikhinTuraev.ExtendedTheory

end
