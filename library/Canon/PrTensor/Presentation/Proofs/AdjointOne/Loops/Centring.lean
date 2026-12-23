/-
Over the vector spaces every bimodule category has a centred structure.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCentred
import Canon.Lemmas.BraidedDualizability.MopDual.Extension
import Canon.Lemmas.PrTensor.CenteredUnit

/-!
# Centrings over the vector spaces

Between two central algebras of the vector spaces over themselves a centred structure on a
bimodule category is the composite of the unit isomorphisms at the pair of units, extended to all
pairs, so there is exactly one and every bimodule functor commutes with it.

The actions are matched only up to unfolding their definitions, so some declarations set
`backward.isDefEq.respectTransparency` to false.

* `BraidedDualizability.AdjointOne.pairUnit_ext`: transformations of functors on pairs of vector
  spaces, cocontinuous in each variable, are determined at the units.
* `BraidedDualizability.AdjointOne.exists_iso_pairs`: isomorphisms at the units extend.
* `BraidedDualizability.AdjointOne.centre`: the centred structure.
* `BraidedDualizability.AdjointOne.centre_toBimodCatB`: it is the only one.
-/

noncomputable section

universe u

namespace BraidedDualizability.AdjointOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open TensorCat (BimoduleCategory)

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

variable {k : Type u} [Field k]

section Extension

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Transformations out of a functor on pairs of vector spaces, cocontinuous linear in each
variable, agree when they agree at the units. -/
theorem pairUnit_ext
    {F G : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier ⥤ L}
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) {α β : F ⟶ G}
    (h : α.app (𝟙_ _) = β.app (𝟙_ _)) : α = β := by
  have h₁ : ((flipFunctor _ _ _).map (Functor.curry.map α)).app (𝟙_ _) =
      ((flipFunctor _ _ _).map (Functor.curry.map β)).app (𝟙_ _) :=
    natTrans_ext_at_tensorUnit (hF.2 _) h
  ext ⟨a, b⟩
  have h₂ : (Functor.curry.map α).app a = (Functor.curry.map β).app a :=
    natTrans_ext_at_tensorUnit (hF.1 a) (congrArg (fun t => t.app a) h₁)
  exact congrArg (fun t => t.app b) h₂

/-- An isomorphism at the units of two functors on pairs of vector spaces, cocontinuous linear in
each variable, extends. -/
theorem exists_iso_pairs [IsLocallyPresentable.{u} L]
    {F G : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier ⥤ L}
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hG : IsCocontinuousBilinear k (Functor.curry.obj G)) (e : F.obj (𝟙_ _) ≅ G.obj (𝟙_ _)) :
    ∃ θ : F ≅ G, θ.hom.app (𝟙_ _) = e.hom := by
  have hU := TensDual.isCocontDense_unit (k := k)
  let e' : ((Functor.curry.obj F).obj (𝟙_ (BrTensCat.vect k).carrier)).obj
      (𝟙_ (BrTensCat.vect k).bop.carrier) ≅
    ((Functor.curry.obj G).obj (𝟙_ (BrTensCat.vect k).carrier)).obj
      (𝟙_ (BrTensCat.vect k).bop.carrier) := e
  obtain ⟨γ, hγ⟩ := hU.exists_natIso₂ hU hF hG (fun _ _ => e')
    (fun {x y} f _ => by
      obtain ⟨⟨⟩⟩ := x
      obtain ⟨⟨⟩⟩ := y
      rw [Subsingleton.elim f (𝟙 _)]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id])
    (fun _ {x y} f => by
      obtain ⟨⟨⟩⟩ := x
      obtain ⟨⟨⟩⟩ := y
      rw [Subsingleton.elim f (𝟙 _)]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id])
  refine ⟨NatIso.ofComponents (fun p => (γ.app p.1).app p.2) fun {p q} f => ?_,
    hγ ⟨PUnit.unit⟩ ⟨PUnit.unit⟩⟩
  have hl : F.map f = ((Functor.curry.obj F).map f.1).app p.2 ≫
      ((Functor.curry.obj F).obj q.1).map f.2 := by
    refine Eq.trans ?_ (F.map_comp _ _)
    exact congrArg _ (Prod.hom_ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm)
  have hr : G.map f = ((Functor.curry.obj G).map f.1).app p.2 ≫
      ((Functor.curry.obj G).obj q.1).map f.2 := by
    refine Eq.trans ?_ (G.map_comp _ _)
    exact congrArg _ (Prod.hom_ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm)
  rw [hl, hr, Category.assoc]
  refine (congrArg (_ ≫ ·) ((γ.hom.app q.1).naturality f.2)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (congrArg (fun t => t.app p.2) (γ.hom.naturality f.1))).trans (Category.assoc _ _ _))

end Extension

section Middle

variable {C D : TensCat k} (M : BimodCatB C D)

/-- The inverse middle associator is natural in the left object. -/
theorem middle_inv_left {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier) (d : D.carrier) :
    f ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso c' m d).inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa using (BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)).symm

/-- The inverse middle associator is natural in the right object. -/
theorem middle_inv_right (c : C.carrier) (m : M.carrier) {d d' : D.carrier} (h : d ⟶ d') :
    c ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middleAssocIso c m d').inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ h :=
  (PrTensorLemmas.middleAssocIso_inv_actionHomRight c m h).symm

end Middle

variable {C D : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
  (M : BimodCatB C.toTensCat D.toTensCat)

variable (k) in
/-- The pairs of vector spaces. -/
abbrev Pairs : Type (u + 1) :=
  (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier

/-- (Pairs k) acting on the left of an object through the central functor. -/
abbrev centralLeft (m : M.carrier) : (Pairs k) ⥤ M.carrier :=
  (C.functor ⋙ Center.forget C.carrier) ⋙
    (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m

/-- (Pairs k) acting on the right of an object through the central functor. -/
abbrev centralRight (m : M.carrier) : (Pairs k) ⥤ M.carrier :=
  (D.functor ⋙ Center.forget D.carrier) ⋙
    (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m

/-- It is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_centralLeft (m : M.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (centralLeft M m)) :=
  ⟨fun a => (C.isCocontinuousBilinear.1 a).comp k (M.leftAction_bilinear.2 m),
    fun b => (C.isCocontinuousBilinear.2 b).comp k (M.leftAction_bilinear.2 m)⟩

/-- It is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_centralRight (m : M.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (centralRight M m)) :=
  ⟨fun a => (D.isCocontinuousBilinear.1 a).comp k (M.rightAction_bilinear.2 m),
    fun b => (D.isCocontinuousBilinear.2 b).comp k (M.rightAction_bilinear.2 m)⟩

variable (C) in
/-- The counit of the central functor, on objects. -/
abbrev leftCounit : (C.functor.obj (𝟙_ (Pairs k))).1 ⟶ 𝟙_ C.carrier :=
  (η C.functor).f

variable (D) in
/-- The unit of the central functor, on objects. -/
abbrev rightUnit : 𝟙_ D.carrier ⟶ (D.functor.obj (𝟙_ (Pairs k))).1 :=
  (ε D.functor).f

/-- The composite of the unit isomorphisms. -/
abbrev unitCentring (m : M.carrier) :
    (C.functor.obj (𝟙_ (Pairs k))).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj (𝟙_ (Pairs k))).1 :=
  ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).mapIso
      ((Center.forget C.carrier).mapIso (Functor.Monoidal.εIso C.functor).symm) ≪≫
    λₗ m ≪≫ (ρᵣ m).symm ≪≫
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).mapIso
        ((Center.forget D.carrier).mapIso (Functor.Monoidal.εIso D.functor))

/-- It extends to all pairs. -/
theorem exists_centring (m : M.carrier) :
    ∃ θ : centralLeft M m ≅ centralRight M m,
      θ.hom.app (𝟙_ (Pairs k)) = (unitCentring M m).hom := by
  have := M.isLocallyPresentable
  exact exists_iso_pairs (isCocontinuousBilinear_centralLeft M m)
    (isCocontinuousBilinear_centralRight M m) (unitCentring M m)

/-- The centring of a pair at an object. -/
def centring (p : (Pairs k)) (m : M.carrier) :
    (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1 :=
  (exists_centring M m).choose.app p

/-- The centring at the units. -/
theorem centring_unit (m : M.carrier) :
    (centring M (𝟙_ (Pairs k)) m).hom =
      ((leftCounit C) ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ (rightUnit D)) :=
  (exists_centring M m).choose_spec

/-- The centring is natural in the pair. -/
theorem centring_naturality_left {p q : (Pairs k)} (f : p ⟶ q) (m : M.carrier) :
    (C.functor.map f).f ⊵ₗ m ≫ (centring M q m).hom =
      (centring M p m).hom ≫ m ⊴ᵣ (D.functor.map f).f :=
  (exists_centring M m).choose.hom.naturality f

/-- The centring is natural in the object. -/
theorem centring_naturality_right (p : (Pairs k)) {m m' : M.carrier} (g : m ⟶ m') :
    (C.functor.obj p).1 ⊴ₗ g ≫ (centring M p m').hom =
      (centring M p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1 := by
  let a : centralLeft M m ⟶ centralRight M m' :=
    { app := fun p => (C.functor.obj p).1 ⊴ₗ g ≫ (centring M p m').hom
      naturality := fun p q f => by
        change (C.functor.map f).f ⊵ₗ m ≫ _ ≫ _ = (_ ≫ _) ≫ m' ⊴ᵣ (D.functor.map f).f
        rw [← MonoidalLeftAction.action_exchange_assoc, centring_naturality_left, Category.assoc] }
  let b : centralLeft M m ⟶ centralRight M m' :=
    { app := fun p => (centring M p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1
      naturality := fun p q f => by
        change (C.functor.map f).f ⊵ₗ m ≫ _ ≫ _ = (_ ≫ _) ≫ m' ⊴ᵣ (D.functor.map f).f
        rw [← Category.assoc, centring_naturality_left, Category.assoc,
          MonoidalRightAction.action_exchange, Category.assoc] }
  have h : a = b := pairUnit_ext (isCocontinuousBilinear_centralLeft M m) (by
    change (C.functor.obj (𝟙_ (Pairs k))).1 ⊴ₗ g ≫ (centring M (𝟙_ (Pairs k)) m').hom =
      (centring M (𝟙_ (Pairs k)) m).hom ≫ g ⊵ᵣ (D.functor.obj (𝟙_ (Pairs k))).1
    rw [centring_unit, centring_unit, MonoidalLeftAction.action_exchange_assoc]
    erw [MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
    simp only [Category.assoc]
    simp only [Category.assoc, MonoidalLeftAction.unit_actionHomRight, Iso.inv_hom_id_assoc]
    have hg : m ⊴ᵣ rightUnit D ≫ g ⊵ᵣ (D.functor.obj (𝟙_ (Pairs k))).1 =
        g ⊵ᵣ 𝟙_ D.carrier ≫ m' ⊴ᵣ rightUnit D := MonoidalRightAction.action_exchange _ _
    rw [hg]
    simp)
  exact congrArg (fun t => t.app p) h

/-- The half-braiding of the central functor at the units, after the counit. -/
theorem halfBraiding_unit_η (c : C.carrier) :
    ((C.functor.obj (𝟙_ (Pairs k))).2.β c).hom ≫ c ◁ (leftCounit C) =
      (leftCounit C) ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv := by
  exact ((η C.functor).comm c).symm

/-- The half-braiding of the central functor at the units, after the unit. -/
theorem ε_halfBraiding_unit (d : D.carrier) :
    (rightUnit D) ▷ d ≫ ((D.functor.obj (𝟙_ (Pairs k))).2.β d).hom =
      ((λ_ d).hom ≫ (ρ_ d).inv) ≫ d ◁ (rightUnit D) := by
  exact (ε D.functor).comm d

set_option backward.isDefEq.respectTransparency false in
/-- The centring passes an object acting on the left by its half-braiding. -/
theorem centring_left (p : (Pairs k)) (c : C.carrier) (m : M.carrier) :
    (centring M p (c ⊙ₗ m)).hom =
      (αₗ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (C.functor.obj p).1 m).hom ≫ (c ⊴ₗ (centring M p m).hom) ≫
          (BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv := by
  let a : centralLeft M (c ⊙ₗ m) ⟶ centralRight M (c ⊙ₗ m) :=
    (exists_centring M (c ⊙ₗ m)).choose.hom
  let b : centralLeft M (c ⊙ₗ m) ⟶ centralRight M (c ⊙ₗ m) :=
    { app := fun p => (αₗ (C.functor.obj p).1 c m).inv ≫
        (((C.functor.obj p).2.β c).hom ⊵ₗ m) ≫ (αₗ c (C.functor.obj p).1 m).hom ≫
          (c ⊴ₗ (centring M p m).hom) ≫
            (BimoduleCategory.middleAssocIso c m (D.functor.obj p).1).inv
      naturality := fun p q f => by
        change (C.functor.map f).f ⊵ₗ (c ⊙ₗ m) ≫ _ = _ ≫ (c ⊙ₗ m) ⊴ᵣ (D.functor.map f).f
        simp only [Category.assoc]
        rw [← middle_inv_right, ← MonoidalLeftAction.actionHomRight_comp_assoc,
          ← centring_naturality_left, MonoidalLeftAction.actionHomRight_comp_assoc]
        have h₁ : (C.functor.map f).f ⊵ₗ (c ⊙ₗ m) ≫ (αₗ (C.functor.obj q).1 c m).inv =
            (αₗ (C.functor.obj p).1 c m).inv ≫ ((C.functor.map f).f ▷ c) ⊵ₗ m := by
          rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp only [Iso.inv_hom_id_assoc]
        have h₂ : (c ◁ (C.functor.map f).f) ⊵ₗ m ≫ (αₗ c (C.functor.obj q).1 m).hom =
            (αₗ c (C.functor.obj p).1 m).hom ≫ c ⊴ₗ ((C.functor.map f).f ⊵ₗ m) := by
          rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [reassoc_of% h₁, ← reassoc_of% h₂, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
          (C.functor.map f).comm c, MonoidalLeftAction.comp_actionHomLeft_assoc] }
  have h : a = b := pairUnit_ext (isCocontinuousBilinear_centralLeft M (c ⊙ₗ m)) (by
    change (centring M (𝟙_ (Pairs k)) (c ⊙ₗ m)).hom = (αₗ _ c m).inv ≫ _ ≫ _ ≫
      (c ⊴ₗ (centring M (𝟙_ (Pairs k)) m).hom) ≫ _
    simp only [centring_unit, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    have h₂ : (αₗ c (C.functor.obj (𝟙_ (Pairs k))).1 m).hom ≫ c ⊴ₗ ((leftCounit C) ⊵ₗ m) =
        (c ◁ (leftCounit C)) ⊵ₗ m ≫ (αₗ c (𝟙_ C.carrier) m).hom := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₃ : c ⊴ₗ (ρᵣ m).inv ≫ (BimoduleCategory.middleAssocIso c m (𝟙_ D.carrier)).inv =
        (ρᵣ (c ⊙ₗ m)).inv := by
      rw [Iso.comp_inv_eq, ← cancel_mono (c ⊴ₗ (ρᵣ m).hom), Category.assoc,
        BimoduleCategory.triangle_right, Iso.inv_hom_id, ← MonoidalLeftAction.actionHomRight_comp,
        Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id]
    have h₄ : (ρ_ c).inv ⊵ₗ m ≫ (αₗ c (𝟙_ C.carrier) m).hom ≫ c ⊴ₗ (λₗ m).hom = 𝟙 (c ⊙ₗ m) := by
      rw [← MonoidalLeftAction.rightUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
        Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
    rw [reassoc_of% h₂, ← MonoidalLeftAction.comp_actionHomLeft_assoc, halfBraiding_unit_η,
      middle_inv_right, reassoc_of% h₃]
    simp [MonoidalLeftAction.leftUnitor_actionHom, reassoc_of% h₄])
  exact congrArg (fun t => t.app p) h

set_option backward.isDefEq.respectTransparency false in
/-- The centring passes an object acting on the right by its half-braiding. -/
theorem centring_right (p : (Pairs k)) (m : M.carrier) (d : D.carrier) :
    (centring M p (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((centring M p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom := by
  let a : centralLeft M (m ⊙ᵣ d) ⟶ centralRight M (m ⊙ᵣ d) :=
    (exists_centring M (m ⊙ᵣ d)).choose.hom
  let b : centralLeft M (m ⊙ᵣ d) ⟶ centralRight M (m ⊙ᵣ d) :=
    { app := fun p => (BimoduleCategory.middleAssocIso (C.functor.obj p).1 m d).inv ≫
        ((centring M p m).hom ⊵ᵣ d) ≫ (αᵣ m (D.functor.obj p).1 d).inv ≫
          (m ⊴ᵣ ((D.functor.obj p).2.β d).hom) ≫ (αᵣ m d (D.functor.obj p).1).hom
      naturality := fun p q f => by
        change (C.functor.map f).f ⊵ₗ (m ⊙ᵣ d) ≫ _ = _ ≫ (m ⊙ᵣ d) ⊴ᵣ (D.functor.map f).f
        have h₁ : (αᵣ m d (D.functor.obj p).1).hom ≫ (m ⊙ᵣ d) ⊴ᵣ (D.functor.map f).f =
            m ⊴ᵣ (d ◁ (D.functor.map f).f) ≫ (αᵣ m d (D.functor.obj q).1).hom := by
          rw [MonoidalRightAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have h₂ : (m ⊴ᵣ (D.functor.map f).f) ⊵ᵣ d ≫ (αᵣ m (D.functor.obj q).1 d).inv =
            (αᵣ m (D.functor.obj p).1 d).inv ≫ m ⊴ᵣ ((D.functor.map f).f ▷ d) := by
          rw [MonoidalRightAction.actionHomRight_whiskerRight]
          simp only [Iso.inv_hom_id_assoc]
        simp only [Category.assoc]
        rw [h₁, ← MonoidalRightAction.actionHomRight_comp_assoc,
          ← (D.functor.map f).comm d, MonoidalRightAction.actionHomRight_comp_assoc,
          ← reassoc_of% h₂, ← MonoidalRightAction.comp_actionHomLeft_assoc,
          ← centring_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc,
          reassoc_of% (middle_inv_left M (C.functor.map f).f m d)] }
  have h : a = b := pairUnit_ext (isCocontinuousBilinear_centralLeft M (m ⊙ᵣ d)) (by
    change (centring M (𝟙_ (Pairs k)) (m ⊙ᵣ d)).hom = _ ≫
      ((centring M (𝟙_ (Pairs k)) m).hom ⊵ᵣ d) ≫ _
    simp only [centring_unit, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    have h₂ : (m ⊴ᵣ (rightUnit D)) ⊵ᵣ d ≫ (αᵣ m (D.functor.obj (𝟙_ (Pairs k))).1 d).inv =
        (αᵣ m (𝟙_ D.carrier) d).inv ≫ m ⊴ᵣ ((rightUnit D) ▷ d) := by
      rw [MonoidalRightAction.actionHomRight_whiskerRight]
      simp only [Iso.inv_hom_id_assoc]
    have h₃ : (BimoduleCategory.middleAssocIso (𝟙_ C.carrier) m d).inv ≫ (λₗ m).hom ⊵ᵣ d =
        (λₗ (m ⊙ᵣ d)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
    rw [← reassoc_of% (middle_inv_left M (leftCounit C) m d), reassoc_of% h₃,
      reassoc_of% h₂, ← MonoidalRightAction.actionHomRight_comp_assoc, ε_halfBraiding_unit]
    have h₅ : m ⊴ᵣ (ρ_ d).inv = (ρᵣ (m ⊙ᵣ d)).inv ≫ (αᵣ m d (𝟙_ D.carrier)).inv := by
      rw [← cancel_mono (m ⊴ᵣ (ρ_ d).hom), ← MonoidalRightAction.actionHomRight_comp,
        Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id,
        MonoidalRightAction.actionHom_rightUnitor]
      simp
    simp [MonoidalRightAction.actionHom_leftUnitor, reassoc_of% h₅])
  exact congrArg (fun t => t.app p) h

set_option backward.isDefEq.respectTransparency false in
/-- The centring respects tensor products of pairs. -/
theorem centring_tensor (p q : (Pairs k)) (m : M.carrier) :
    (centring M (p ⊗ q) m).hom =
      ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        ((C.functor.obj p).1 ⊴ₗ (centring M q m).hom) ≫
          (BimoduleCategory.middleAssocIso (C.functor.obj p).1 m (D.functor.obj q).1).inv ≫
            ((centring M p m).hom ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f) := by
  let F := tensorRight q ⋙ centralLeft M m
  let G := tensorRight q ⋙ centralRight M m
  let a : F ⟶ G := Functor.whiskerLeft (tensorRight q) (exists_centring M m).choose.hom
  let b : F ⟶ G :=
    { app := fun p => ((δ C.functor p q).f ⊵ₗ m) ≫
        (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        ((C.functor.obj p).1 ⊴ₗ (centring M q m).hom) ≫
          (BimoduleCategory.middleAssocIso (C.functor.obj p).1 m (D.functor.obj q).1).inv ≫
            ((centring M p m).hom ⊵ᵣ (D.functor.obj q).1) ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f)
      naturality := fun p p' f => by
        change (C.functor.map (f ▷ q)).f ⊵ₗ m ≫ _ = _ ≫ m ⊴ᵣ (D.functor.map (f ▷ q)).f
        simp only [Category.assoc]
        have h₁ : (C.functor.map (f ▷ q)).f ≫ (δ C.functor p' q).f =
            (δ C.functor p q).f ≫ (C.functor.map f).f ▷ (C.functor.obj q).1 :=
          congrArg Center.Hom.f (δ_natural_left C.functor f q).symm
        have h₂ : (μ D.functor p q).f ≫ (D.functor.map (f ▷ q)).f =
            (D.functor.map f).f ▷ (D.functor.obj q).1 ≫ (μ D.functor p' q).f :=
          congrArg Center.Hom.f (μ_natural_left D.functor f q).symm
        have h₃ : ((C.functor.map f).f ▷ (C.functor.obj q).1) ⊵ₗ m ≫
            (αₗ (C.functor.obj p').1 (C.functor.obj q).1 m).hom =
            (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
              (C.functor.map f).f ⊵ₗ ((C.functor.obj q).1 ⊙ₗ m) := by
          rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have h₄ : (m ⊴ᵣ (D.functor.map f).f) ⊵ᵣ (D.functor.obj q).1 ≫
            (αᵣ m (D.functor.obj p').1 (D.functor.obj q).1).inv =
            (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
              m ⊴ᵣ ((D.functor.map f).f ▷ (D.functor.obj q).1) := by
          rw [MonoidalRightAction.actionHomRight_whiskerRight]
          simp only [Iso.inv_hom_id_assoc]
        rw [← MonoidalRightAction.actionHomRight_comp, h₂,
          MonoidalRightAction.actionHomRight_comp, ← reassoc_of% h₄,
          ← MonoidalRightAction.comp_actionHomLeft_assoc, ← centring_naturality_left,
          MonoidalRightAction.comp_actionHomLeft_assoc,
          ← MonoidalLeftAction.comp_actionHomLeft_assoc, h₁,
          MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h₃,
          ← MonoidalLeftAction.action_exchange_assoc,
          reassoc_of% (middle_inv_left M (C.functor.map f).f m (D.functor.obj q).1)] }
  have hF : IsCocontinuousBilinear k (Functor.curry.obj F) :=
    ⟨fun a₀ => by
        let F₀ := (curriedTensor (BrTensCat.vect k).bop.carrier).flip.obj q.2 ⋙
          (Functor.curry.obj (centralLeft M m)).obj (a₀ ⊗ q.1)
        refine IsCocontinuousLinear.of_iso (F := F₀)
          (NatIso.ofComponents (fun x => Iso.refl (F₀.obj x)) fun g => ?_)
          (((BrTensCat.vect k).bop.isPrTensor.isCocontinuousBilinear_curriedTensor.2 q.2).comp k
            ((isCocontinuousBilinear_centralLeft M m).1 (a₀ ⊗ q.1)))
        change (centralLeft M m).map (Prod.mkHom (𝟙 (a₀ ⊗ q.1)) (g ▷ q.2)) ≫ 𝟙 _ =
          𝟙 _ ≫ (centralLeft M m).map (Prod.mkHom (𝟙 a₀ ▷ q.1) (g ▷ q.2))
        rw [id_whiskerRight, Category.comp_id, Category.id_comp],
      fun b₀ => by
        let F₀ := (curriedTensor (BrTensCat.vect k).carrier).flip.obj q.1 ⋙
          (Functor.curry.obj (centralLeft M m)).flip.obj (b₀ ⊗ q.2)
        refine IsCocontinuousLinear.of_iso (F := F₀)
          (NatIso.ofComponents (fun x => Iso.refl (F₀.obj x)) fun g => ?_)
          (((BrTensCat.vect k).isPrTensor.isCocontinuousBilinear_curriedTensor.2 q.1).comp k
            ((isCocontinuousBilinear_centralLeft M m).2 (b₀ ⊗ q.2)))
        change (centralLeft M m).map (Prod.mkHom (g ▷ q.1) (𝟙 (b₀ ⊗ q.2))) ≫ 𝟙 _ =
          𝟙 _ ≫ (centralLeft M m).map (Prod.mkHom (g ▷ q.1) (𝟙 b₀ ▷ q.2))
        rw [id_whiskerRight, Category.comp_id, Category.id_comp]⟩
  have h : a = b := pairUnit_ext hF (by
    change (centring M (𝟙_ (Pairs k) ⊗ q) m).hom = _ ≫ _ ≫ _ ≫ _ ≫
      ((centring M (𝟙_ (Pairs k)) m).hom ⊵ᵣ _) ≫ _
    have hn := centring_naturality_left M (λ_ q).hom m
    have hC : (C.functor.map (λ_ q).hom).f = (δ C.functor (𝟙_ (Pairs k)) q).f ≫
        (leftCounit C) ▷ (C.functor.obj q).1 ≫ (λ_ (C.functor.obj q).1).hom :=
      congrArg Center.Hom.f (Functor.Monoidal.map_leftUnitor C.functor q)
    have hD : (D.functor.map (λ_ q).inv).f = (λ_ (D.functor.obj q).1).inv ≫
        (rightUnit D) ▷ (D.functor.obj q).1 ≫ (μ D.functor (𝟙_ (Pairs k)) q).f :=
      (congrArg Center.Hom.f (Functor.Monoidal.map_leftUnitor_inv D.functor q)).trans
        (congrArg (· ≫ _) (Center.leftUnitor_inv_f _))
    have e : (centring M (𝟙_ (Pairs k) ⊗ q) m).hom = (C.functor.map (λ_ q).hom).f ⊵ₗ m ≫
        (centring M q m).hom ≫ m ⊴ᵣ (D.functor.map (λ_ q).inv).f := by
      rw [← Category.assoc, hn, Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
        ← Center.comp_f, ← D.functor.map_comp, Iso.hom_inv_id, D.functor.map_id, Center.id_f,
        MonoidalRightAction.actionHomRight_id, Category.comp_id]
    rw [e, hC, hD]
    simp only [centring_unit, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp]
    have h₃ : (BimoduleCategory.middleAssocIso (𝟙_ C.carrier) m (D.functor.obj q).1).inv ≫
        (λₗ m).hom ⊵ᵣ (D.functor.obj q).1 = (λₗ (m ⊙ᵣ (D.functor.obj q).1)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
    rw [← reassoc_of% (middle_inv_left M (leftCounit C) m (D.functor.obj q).1),
      reassoc_of% h₃, MonoidalLeftAction.action_exchange_assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
    have h₄ : ∀ {x : C.carrier} (c : C.carrier) (f : x ⟶ 𝟙_ C.carrier),
        (f ▷ c) ⊵ₗ m ≫ (λ_ c).hom ⊵ₗ m = (αₗ x c m).hom ≫ f ⊵ₗ (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).hom :=
      fun c f => by
        rw [MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h₅ : m ⊴ᵣ (λ_ (D.functor.obj q).1).inv ≫ (αᵣ m (𝟙_ D.carrier) (D.functor.obj q).1).hom =
        (ρᵣ m).inv ⊵ᵣ (D.functor.obj q).1 := by
      rw [← cancel_mono ((ρᵣ m).hom ⊵ᵣ (D.functor.obj q).1), Category.assoc,
        ← MonoidalRightAction.actionHom_leftUnitor, ← MonoidalRightAction.actionHomRight_comp,
        Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id,
        ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    rw [reassoc_of% h₄, MonoidalRightAction.actionHomRight_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% h₅]
    simp only [Category.assoc, MonoidalLeftAction.unit_actionHomRight, Iso.inv_hom_id_assoc])
  exact congrArg (fun t => t.app p) h

/-- The centred structure. -/
def centre : CenteredBimod C D where
  toBimodCatB := M
  centering := centring M
  centering_naturality {p p' m m'} f g := by
    rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def, Category.assoc,
      centring_naturality_right, ← Category.assoc, centring_naturality_left, Category.assoc,
      MonoidalRightAction.action_exchange]
  centering_left := centring_left M
  centering_right := centring_right M
  centering_tensor := centring_tensor M

set_option backward.isDefEq.respectTransparency false in
/-- It is the only centred structure. -/
theorem centre_toBimodCatB (N : CenteredBimod C D) : centre N.toBimodCatB = N := by
  have key : centring N.toBimodCatB = N.centering := by
    funext p m
    refine Iso.ext ?_
    have h : (exists_centring N.toBimodCatB m).choose.hom =
        ({ app := fun p => (N.centering p m).hom
           naturality := fun p q f => by
             have h := N.centering_naturality f (𝟙 m)
             simpa using h } :
          centralLeft N.toBimodCatB m ⟶ centralRight N.toBimodCatB m) :=
      pairUnit_ext (isCocontinuousBilinear_centralLeft N.toBimodCatB m)
        ((centring_unit N.toBimodCatB m).trans (N.centering_unit m).symm)
    exact congrArg (fun t => t.app p) h
  obtain ⟨M', θ, _, _, _, _⟩ := N
  obtain rfl : θ = centring M' := key.symm
  rfl

end BraidedDualizability.AdjointOne

end
