/-
Every tensor category as a central algebra over the vector spaces.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Fixed
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Lemmas.BraidedDualizability.ProductExtension.Scalars
import Canon.Lemmas.CategoryTheory.CenterLift

/-!
# Loops of the vector spaces from tensor categories

A monoidal cocontinuous linear functor `u` from the vector spaces to a tensor category `C` lifts
to the Drinfeld centre: the half-braiding of `u V` is the one of the unit object, extended from
`V = k`. The lift is braided and its image centralizes itself, so it makes `C` a central algebra
of the vector spaces over themselves.

* `BraidedDualizability.AdjointOne.nonempty_vectCentre`: the lift.
* `BraidedDualizability.AdjointOne.vectLoop`: the central algebra, with tensor category `C`.
-/

noncomputable section

universe u

namespace BraidedDualizability.AdjointOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] {C : TensCat k}

section Scalars

variable (v : ModuleCat.{u} k ⥤ C.carrier) [v.Monoidal] (hv : IsCocontinuousLinear k v)

/-- The half-braiding of the value at `k`. -/
abbrev unitCrossing (x : C.carrier) :
    v.obj (𝟙_ (ModuleCat.{u} k)) ⊗ x ≅ x ⊗ v.obj (𝟙_ (ModuleCat.{u} k)) :=
  whiskerRightIso (Functor.Monoidal.εIso v).symm x ≪≫ λ_ x ≪≫ (ρ_ x).symm ≪≫
    whiskerLeftIso x (Functor.Monoidal.εIso v)

include hv in
/-- It extends to all vector spaces. -/
theorem exists_crossing (x : C.carrier) :
    ∃ θ : v ⋙ tensorRight x ≅ v ⋙ tensorLeft x,
      θ.hom.app (𝟙_ (ModuleCat.{u} k)) = (unitCrossing v x).hom :=
  exists_iso_app_tensorUnit
    (hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x))
    (hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x))
    (unitCrossing v x)

/-- The crossing of a value with an object. -/
def crossing (x : C.carrier) (V : ModuleCat.{u} k) : v.obj V ⊗ x ≅ x ⊗ v.obj V :=
  (exists_crossing v hv x).choose.app V

/-- The crossing is natural in the vector space. -/
theorem crossing_naturality_left (x : C.carrier) {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    v.map f ▷ x ≫ (crossing v hv x W).hom = (crossing v hv x V).hom ≫ x ◁ v.map f :=
  (exists_crossing v hv x).choose.hom.naturality f

/-- The crossing at `k`. -/
theorem crossing_unit (x : C.carrier) :
    (crossing v hv x (𝟙_ (ModuleCat.{u} k))).hom = (unitCrossing v x).hom :=
  (exists_crossing v hv x).choose_spec

/-- The half-braiding of a value. -/
def crossingBraiding (V : ModuleCat.{u} k) : HalfBraiding (v.obj V) where
  β x := crossing v hv x V
  monoidal x y := by
    let G : ModuleCat.{u} k ⥤ C.carrier := v ⋙ tensorRight (x ⊗ y)
    let G' : ModuleCat.{u} k ⥤ C.carrier := v ⋙ tensorLeft (x ⊗ y)
    let a : G ⟶ G' :=
      { app := fun V => (crossing v hv (x ⊗ y) V).hom
        naturality := fun _ _ f => crossing_naturality_left v hv (x ⊗ y) f }
    let b : G ⟶ G' :=
      { app := fun V => (α_ (v.obj V) x y).inv ≫ (crossing v hv x V).hom ▷ y ≫
          (α_ x (v.obj V) y).hom ≫ x ◁ (crossing v hv y V).hom ≫ (α_ x y (v.obj V)).inv
        naturality := fun V W f => by
          change v.map f ▷ (x ⊗ y) ≫ _ = (_ ≫ _) ≫ (x ⊗ y) ◁ v.map f
          simp only [Category.assoc]
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            crossing_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            crossing_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
            associator_inv_naturality_right] }
    have h : a = b := natTrans_ext_at_tensorUnit
      (hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (x ⊗ y))) (by
        change (crossing v hv (x ⊗ y) (𝟙_ _)).hom = _ ≫ (crossing v hv x (𝟙_ _)).hom ▷ y ≫ _ ≫
          x ◁ (crossing v hv y (𝟙_ _)).hom ≫ _
        simp only [crossing_unit, unitCrossing, Iso.trans_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_hom,
          Functor.Monoidal.εIso_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        rw [associator_naturality_middle_assoc x (ε v) y, ← whiskerLeft_comp_assoc,
          ← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        monoidal)
    exact congrArg (fun t => t.app V) h
  naturality {x x'} g := by
    let a : v ⋙ tensorRight x ⟶ v ⋙ tensorLeft x' :=
      { app := fun V => v.obj V ◁ g ≫ (crossing v hv x' V).hom
        naturality := fun V W f => by
          change v.map f ▷ x ≫ _ ≫ _ = (_ ≫ _) ≫ x' ◁ v.map f
          rw [← whisker_exchange_assoc, crossing_naturality_left, Category.assoc] }
    let b : v ⋙ tensorRight x ⟶ v ⋙ tensorLeft x' :=
      { app := fun V => (crossing v hv x V).hom ≫ g ▷ v.obj V
        naturality := fun V W f => by
          change v.map f ▷ x ≫ _ ≫ _ = (_ ≫ _) ≫ x' ◁ v.map f
          rw [← Category.assoc, crossing_naturality_left, Category.assoc, whisker_exchange,
            Category.assoc] }
    have h : a = b := natTrans_ext_at_tensorUnit
      (hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x)) (by
        change v.obj (𝟙_ _) ◁ g ≫ (crossing v hv x' (𝟙_ _)).hom =
          (crossing v hv x (𝟙_ _)).hom ≫ g ▷ v.obj (𝟙_ _)
        simp only [crossing_unit, unitCrossing, Iso.trans_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_hom,
          Functor.Monoidal.εIso_inv, Category.assoc]
        rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
          whisker_exchange])
    exact congrArg (fun t => t.app V) h

/-- The lift to the centre. -/
def vectLift : ModuleCat.{u} k ⥤ Center C.carrier :=
  Center.liftFunctor v (crossingBraiding v hv) fun f x => crossing_naturality_left v hv x f

/-- The map of units commutes with the crossings. -/
theorem ε_comm_crossing (x : C.carrier) :
    ε v ▷ x ≫ ((crossingBraiding v hv (𝟙_ (ModuleCat.{u} k))).β x).hom =
      ((𝟙_ (Center C.carrier)).2.β x).hom ≫ x ◁ ε v := by
  change ε v ▷ x ≫ (crossing v hv x (𝟙_ _)).hom = ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ ε v
  simp only [crossing_unit, unitCrossing, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
  rw [← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp,
    Category.assoc]

/-- The tensorators commute with the crossings. -/
theorem μ_comm_crossing (V W : ModuleCat.{u} k) (x : C.carrier) :
    μ v V W ▷ x ≫ ((crossingBraiding v hv (V ⊗ W)).β x).hom =
      ((α_ (v.obj V) (v.obj W) x).hom ≫ v.obj V ◁ ((crossingBraiding v hv W).β x).hom ≫
        (α_ (v.obj V) x (v.obj W)).inv ≫ ((crossingBraiding v hv V).β x).hom ▷ v.obj W ≫
          (α_ x (v.obj V) (v.obj W)).hom) ≫ x ◁ μ v V W := by
  let R : ModuleCat.{u} k ⥤ C.carrier := v ⋙ tensorRight (v.obj W) ⋙ tensorRight x
  let R' : ModuleCat.{u} k ⥤ C.carrier := tensorRight W ⋙ v ⋙ tensorLeft x
  let a : R ⟶ R' :=
    { app := fun V => μ v V W ▷ x ≫ (crossing v hv x (V ⊗ W)).hom
      naturality := fun V V' f => by
        change v.map f ▷ v.obj W ▷ x ≫ _ ≫ _ = (_ ≫ _) ≫ x ◁ v.map (f ▷ W)
        rw [← comp_whiskerRight_assoc, μ_natural_left, comp_whiskerRight_assoc,
          crossing_naturality_left, Category.assoc] }
  let b : R ⟶ R' :=
    { app := fun V => ((α_ (v.obj V) (v.obj W) x).hom ≫ v.obj V ◁ (crossing v hv x W).hom ≫
        (α_ (v.obj V) x (v.obj W)).inv ≫ (crossing v hv x V).hom ▷ v.obj W ≫
          (α_ x (v.obj V) (v.obj W)).hom) ≫ x ◁ μ v V W
      naturality := fun V V' f => by
        change v.map f ▷ v.obj W ▷ x ≫ _ = (_ ≫ _) ≫ x ◁ v.map (f ▷ W)
        simp only [Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
          crossing_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp, μ_natural_left,
          MonoidalCategory.whiskerLeft_comp] }
  have h : a = b := natTrans_ext_at_tensorUnit
    ((hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (v.obj W))).comp k
      (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x)) (by
      -- at `k` the tensorator is underlying a morphism of the centre
      let E : 𝟙_ (Center C.carrier) ⟶ (vectLift v hv).obj (𝟙_ _) := ⟨ε v, ε_comm_crossing v hv⟩
      let E' : (vectLift v hv).obj (𝟙_ _) ⟶ 𝟙_ (Center C.carrier) :=
        ⟨η v, Center.comm_of_inverse E (η v) (Functor.Monoidal.ε_η v) (Functor.Monoidal.η_ε v)⟩
      let m : (vectLift v hv).obj (𝟙_ _) ⊗ (vectLift v hv).obj W ⟶
          (vectLift v hv).obj (𝟙_ _ ⊗ W) :=
        E' ▷ (vectLift v hv).obj W ≫ (λ_ _).hom ≫ (vectLift v hv).map (λ_ W).inv
      have hm : m.f = μ v (𝟙_ _) W := by
        change η v ▷ v.obj W ≫ (λ_ (v.obj W)).hom ≫ v.map (λ_ W).inv = _
        rw [Functor.LaxMonoidal.left_unitality v W, Category.assoc, Category.assoc,
          ← v.map_comp, Iso.hom_inv_id, v.map_id, Category.comp_id, ← comp_whiskerRight_assoc,
          Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
      have hc := m.comm x
      rw [hm] at hc
      exact hc)
  exact congrArg (fun t => t.app V) h

/-- The lift is braided. -/
@[instance_reducible]
def vectLiftBraided : (vectLift v hv).Braided :=
  Center.liftFunctorBraided v (crossingBraiding v hv) _ (ε_comm_crossing v hv)
    (μ_comm_crossing v hv) fun V W => by
    let R : ModuleCat.{u} k ⥤ C.carrier := v ⋙ tensorRight (v.obj W)
    let R' : ModuleCat.{u} k ⥤ C.carrier := tensorLeft W ⋙ v
    let a : R ⟶ R' :=
      { app := fun V => μ v V W ≫ v.map (β_ V W).hom
        naturality := fun V V' f => by
          change v.map f ▷ v.obj W ≫ _ ≫ _ = (_ ≫ _) ≫ v.map (W ◁ f)
          rw [← Category.assoc, μ_natural_left, Category.assoc, Category.assoc, ← v.map_comp,
            ← v.map_comp, BraidedCategory.braiding_naturality_left] }
    let b : R ⟶ R' :=
      { app := fun V => (crossing v hv (v.obj W) V).hom ≫ μ v W V
        naturality := fun V V' f => by
          change v.map f ▷ v.obj W ≫ _ ≫ _ = (_ ≫ _) ≫ v.map (W ◁ f)
          rw [← Category.assoc, crossing_naturality_left, Category.assoc, μ_natural_right,
            Category.assoc] }
    have h : a = b := natTrans_ext_at_tensorUnit
      (hv.comp k (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (v.obj W))) (by
        change μ v (𝟙_ _) W ≫ v.map (β_ (𝟙_ _) W).hom =
          (crossing v hv (v.obj W) (𝟙_ _)).hom ≫ μ v W (𝟙_ _)
        have hl : μ v (𝟙_ _) W = η v ▷ v.obj W ≫ (λ_ (v.obj W)).hom ≫ v.map (λ_ W).inv := by
          rw [Functor.LaxMonoidal.left_unitality v W, Category.assoc, Category.assoc,
            ← v.map_comp, Iso.hom_inv_id, v.map_id, Category.comp_id, ← comp_whiskerRight_assoc,
            Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
        have hr : v.obj W ◁ ε v ≫ μ v W (𝟙_ _) = (ρ_ (v.obj W)).hom ≫ v.map (ρ_ W).inv := by
          simp [Functor.LaxMonoidal.right_unitality v W, ← v.map_comp]
        simp only [crossing_unit, unitCrossing, Iso.trans_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_hom,
          Functor.Monoidal.εIso_inv, Category.assoc]
        rw [hr, hl, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, ← v.map_comp,
          braiding_tensorUnit_left, Iso.inv_hom_id_assoc])
    exact congrArg (fun t => t.app V) h

end Scalars

variable (C) in
/-- The vector spaces map to the centre of every tensor category by a braided functor,
cocontinuous and linear to the tensor category. -/
theorem nonempty_vectCentre :
    ∃ (L : ModuleCat.{u} k ⥤ Center C.carrier) (_ : L.Braided),
      IsCocontinuousLinear k (L ⋙ Center.forget C.carrier) := by
  obtain ⟨v, hm, hv⟩ := TensBridge.exists_monoidal_vectFunctor C
  let v' : ModuleCat.{u} k ⥤ C.carrier := v
  let _ : v'.Monoidal := hm
  exact ⟨vectLift v' hv, vectLiftBraided v' hv, hv.of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable (C) in
/-- The vector spaces in the centre. -/
def vectCentre : (BrTensCat.vect k).carrier ⥤ Center C.carrier :=
  (nonempty_vectCentre C).choose

instance : (vectCentre C).Braided :=
  (nonempty_vectCentre C).choose_spec.choose

variable (C) in
/-- They are cocontinuous and linear to the tensor category. -/
theorem isCocontinuousLinear_vectCentre :
    IsCocontinuousLinear k (vectCentre C ⋙ Center.forget C.carrier) :=
  (nonempty_vectCentre C).choose_spec.choose_spec

/-- Two values centralize each other. -/
theorem centralize_vectCentre (a b : (BrTensCat.vect k).carrier) :
    (β_ ((vectCentre C).obj a) ((vectCentre C).obj b)).hom ≫
      (β_ ((vectCentre C).obj b) ((vectCentre C).obj a)).hom = 𝟙 _ := by
  rw [← cancel_mono (μ (vectCentre C) a b), Category.assoc, ← Functor.LaxBraided.braided,
    ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc, ← Functor.map_comp,
    Category.id_comp]
  have : (β_ a b).hom ≫ (β_ b a).hom = 𝟙 _ :=
    SymmetricCategory.symmetry (C := ModuleCat.{u} k) a b
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

variable (C) in
/-- A tensor category as a central algebra of the vector spaces over themselves. -/
@[reducible]
def vectLoop : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k) :=
  centralAlgOfPair C (vectCentre C) (vectCentre C)
    (fun x y => by
      rw [vect_braiding_inv]
      exact Functor.LaxBraided.braided x y)
    centralize_vectCentre (isCocontinuousLinear_vectCentre C) (isCocontinuousLinear_vectCentre C)

end BraidedDualizability.AdjointOne

end
