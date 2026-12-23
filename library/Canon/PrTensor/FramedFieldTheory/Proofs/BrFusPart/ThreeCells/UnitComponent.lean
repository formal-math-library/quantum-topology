/-
Bimodule transformations out of a regular bimodule category restricted to the product.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Points

/-!
# Transformations out of a restricted regular bimodule category

Out of the product of two objects a natural transformation of centered functors that commutes
with the right action is a bimodule transformation: on pairs it is one as the centerings are
natural, and pairs are dense. So out of the regular bimodule category with left action restricted
to the product every endomorphism of a value at the unit is the component of exactly one bimodule
transformation.

* `BraidedDualizability.FFT.left_comm_of_right`.
* `BraidedDualizability.FFT.exists_transformation_unit`, `transformation_ext_unit`.
-/

universe u

namespace BraidedDualizability.FFT

open CategoryTheory MonoidalCategory PrTensor TwoCells

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y}

section Left

variable {M N : CenteredBimod (productAlg π) D}

/-- The underlying functor of a centered functor. -/
abbrev underFunctor (F : M ⟶ N) : M.carrier ⥤ N.carrier :=
  F.toHom.toBimoduleFunctor.toFunctor

/-- A natural transformation compatible with the right actions is compatible with the left
ones. -/
theorem left_comm_of_right (F G : M ⟶ N) (γ : underFunctor F ⟶ underFunctor G)
    (hγ : ∀ (m : M.carrier) (d : D.carrier), δᵣ (underFunctor F) m d ≫ γ.app m ⊵ᵣ d =
      γ.app (m ⊙ᵣ d) ≫ δᵣ (underFunctor G) m d)
    (w : (productAlg π).carrier) (m : M.carrier) :
    δₗ (underFunctor F) w m ≫ w ⊴ₗ γ.app m = γ.app (w ⊙ₗ m) ≫ δₗ (underFunctor G) w m := by
  have := N.toBimodCatB.isLocallyPresentable
  have hM : IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight (productAlg π).carrier m) :=
    M.toBimodCatB.leftAction_bilinear.2 m
  have hF : IsCocontinuousLinear k (underFunctor F) :=
    ⟨F.toHom.toBimoduleFunctor.isRightExactLinear.1, F.toHom.toBimoduleFunctor.isRightExactLinear.2.1,
      F.toHom.preservesColimits⟩
  have hA : IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight (productAlg π).carrier m ⋙ underFunctor F) :=
    IsCocontinuousLinear.comp k hM hF
  have hB : IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight (productAlg π).carrier
        ((underFunctor G).obj m)) :=
    N.toBimodCatB.leftAction_bilinear.2 _
  let γ₁ : MonoidalLeftAction.actionRight (productAlg π).carrier m ⋙ underFunctor F ⟶
      MonoidalLeftAction.actionRight (productAlg π).carrier ((underFunctor G).obj m) :=
    { app := fun w => δₗ (underFunctor F) w m ≫ w ⊴ₗ γ.app m
      naturality := fun a b f => by
        change (underFunctor F).map (f ⊵ₗ m) ≫ δₗ (underFunctor F) b m ≫ b ⊴ₗ γ.app m =
          (δₗ (underFunctor F) a m ≫ a ⊴ₗ γ.app m) ≫ f ⊵ₗ (underFunctor G).obj m
        rw [δₗ_naturality_left_assoc (F := underFunctor F), Category.assoc,
          MonoidalLeftAction.action_exchange] }
  let γ₂ : MonoidalLeftAction.actionRight (productAlg π).carrier m ⋙ underFunctor F ⟶
      MonoidalLeftAction.actionRight (productAlg π).carrier ((underFunctor G).obj m) :=
    { app := fun w => γ.app (w ⊙ₗ m) ≫ δₗ (underFunctor G) w m
      naturality := fun a b f => by
        change (underFunctor F).map (f ⊵ₗ m) ≫ γ.app (b ⊙ₗ m) ≫ δₗ (underFunctor G) b m =
          (γ.app (a ⊙ₗ m) ≫ δₗ (underFunctor G) a m) ≫ f ⊵ₗ (underFunctor G).obj m
        rw [γ.naturality_assoc, Category.assoc, δₗ_naturality_left (F := underFunctor G)] }
  refine congrArg (fun t => t.app w) ((isCocontDense_pairs π).natTrans_ext hA hB
    (γ := γ₁) (γ' := γ₂) fun p => ?_)
  change δₗ (underFunctor F) ((productAlg π).functor.obj p).1 m ≫
      ((productAlg π).functor.obj p).1 ⊴ₗ γ.app m =
    γ.app (((productAlg π).functor.obj p).1 ⊙ₗ m) ≫
      δₗ (underFunctor G) ((productAlg π).functor.obj p).1 m
  rw [← cancel_mono (N.centering p ((underFunctor G).obj m)).hom, Category.assoc, Category.assoc,
    ← G.centering_comm, ← γ.naturality_assoc, ← hγ]
  have hn := N.centering_naturality (𝟙 p) (γ.app m)
  simp only [CategoryTheory.Functor.map_id, Center.id_f, MonoidalLeftAction.id_actionHom,
    MonoidalRightAction.actionHom_id] at hn
  rw [hn, ← Category.assoc, ← F.centering_comm, Category.assoc]

end Left

section Unit

variable {e : PairExtension π D.functor} {N : CenteredBimod (productAlg π) D}
  (F : restrictLeft e (CenteredBimod.regular D) ⟶ N)

/-- The unit object, as an object of the restricted regular bimodule category. -/
noncomputable abbrev unitObj (e : PairExtension π D.functor) :
    (restrictLeft e (CenteredBimod.regular D)).carrier :=
  (𝟙_ D.carrier : D.carrier)

/-- The underlying functor, on the tensor category. -/
noncomputable abbrev regFunctor : D.carrier ⥤ N.carrier :=
  underFunctor F

/-- The right lineator at a pair of objects. -/
noncomputable abbrev lineatorRight (a b : D.carrier) :
    (regFunctor F).obj (a ⊗ b) ⟶ (regFunctor F).obj a ⊙ᵣ b :=
  δᵣ (underFunctor F) (a : (restrictLeft e (CenteredBimod.regular D)).carrier) b

/-- A value is the value at the unit, acted on from the right. -/
noncomputable def valueIso (d : D.carrier) :
    (regFunctor F).obj d ≅ (regFunctor F).obj (𝟙_ D.carrier) ⊙ᵣ d :=
  (regFunctor F).mapIso (λ_ d).symm ≪≫
    (Functor.RightLinear.μᵣIso (underFunctor F) (unitObj e) d).symm

theorem valueIso_hom (d : D.carrier) :
    (valueIso F d).hom = (regFunctor F).map (λ_ d).inv ≫ lineatorRight F (𝟙_ D.carrier) d :=
  rfl

/-- Lineators in terms of values at the unit. -/
theorem lineatorRight_valueIso (a b : D.carrier) :
    lineatorRight F a b ≫ (valueIso F a).hom ⊵ᵣ b =
      (valueIso F (a ⊗ b : D.carrier)).hom ≫
        (αᵣ ((regFunctor F).obj (𝟙_ D.carrier)) a b).hom := by
  have h : (regFunctor F).map (α_ (𝟙_ D.carrier) a b).inv ≫
      lineatorRight F (𝟙_ D.carrier ⊗ a) b ≫ lineatorRight F (𝟙_ D.carrier) a ⊵ᵣ b =
      lineatorRight F (𝟙_ D.carrier) (a ⊗ b) ≫
        (αᵣ ((regFunctor F).obj (𝟙_ D.carrier)) a b).hom :=
    (δᵣ_associativity (F := underFunctor F) (unitObj e) a b).symm
  have hn : (regFunctor F).map ((λ_ a).inv ▷ b) ≫ lineatorRight F (𝟙_ D.carrier ⊗ a) b =
      lineatorRight F a b ≫ (regFunctor F).map (λ_ a).inv ⊵ᵣ b :=
    δᵣ_naturality_left (F := underFunctor F)
      ((λ_ a).inv : (a : (restrictLeft e (CenteredBimod.regular D)).carrier) ⟶ _) b
  rw [valueIso_hom, valueIso_hom, MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% hn,
    Category.assoc, ← h, ← Functor.map_comp_assoc]
  have hl : (λ_ (a ⊗ b)).inv ≫ (α_ (𝟙_ D.carrier) a b).inv = (λ_ a).inv ▷ b := by monoidal
  exact (congrArg (fun t => (regFunctor F).map t ≫ _) hl).symm

/-- The value iso at the unit only moves the unit. -/
theorem valueIso_unit :
    (valueIso F (𝟙_ D.carrier)).hom =
      (ρᵣ ((regFunctor F).obj (𝟙_ D.carrier))).inv := by
  rw [← cancel_mono (ρᵣ ((regFunctor F).obj (𝟙_ D.carrier))).hom, Iso.inv_hom_id, valueIso_hom,
    Category.assoc]
  have h : lineatorRight F (𝟙_ D.carrier) (𝟙_ D.carrier) ≫
      (ρᵣ ((regFunctor F).obj (𝟙_ D.carrier))).hom =
      (regFunctor F).map (ρ_ (𝟙_ D.carrier)).hom :=
    δᵣ_unitality_hom (F := underFunctor F) (unitObj e)
  rw [h, ← Functor.map_comp]
  refine (congrArg (regFunctor F).map ?_).trans ((regFunctor F).map_id _)
  monoidal

/-- A bimodule transformation is its component at the unit, acted on from the right. -/
theorem app_eq_unit {G : restrictLeft e (CenteredBimod.regular D) ⟶ N} (t : F ⟶ G)
    (d : D.carrier) :
    t.1.app d = (valueIso F d).hom ≫ t.1.app (unitObj e) ⊵ᵣ d ≫ (valueIso G d).inv := by
  have h : lineatorRight F (𝟙_ D.carrier) d ≫ t.1.app (unitObj e) ⊵ᵣ d =
      t.1.app (𝟙_ D.carrier ⊗ d : D.carrier) ≫ lineatorRight G (𝟙_ D.carrier) d :=
    t.2.2 (unitObj e) d
  rw [← Category.assoc, Iso.eq_comp_inv, valueIso_hom, valueIso_hom, Category.assoc, h]
  exact (t.1.naturality_assoc (λ_ d).inv _).symm

/-- Bimodule transformations agreeing at the unit are equal. -/
theorem transformation_ext_unit {G : restrictLeft e (CenteredBimod.regular D) ⟶ N} {t t' : F ⟶ G}
    (h : t.1.app (unitObj e) = t'.1.app (unitObj e)) : t = t' :=
  Subtype.ext <| NatTrans.ext <| funext fun d => by
    rw [app_eq_unit F t d, app_eq_unit F t' d, h]

/-- Every endomorphism of the value at the unit is the component of a bimodule
transformation. -/
theorem exists_transformation_unit
    (p : (regFunctor F).obj (𝟙_ D.carrier) ⟶ (regFunctor F).obj (𝟙_ D.carrier)) :
    ∃ t : F ⟶ F, t.1.app (unitObj e) = p := by
  let γ : regFunctor F ⟶ regFunctor F :=
    { app := fun d => (valueIso F d).hom ≫ p ⊵ᵣ d ≫ (valueIso F d).inv
      naturality := fun a b f => by
        have hn : (regFunctor F).map f ≫ (valueIso F b).hom =
            (valueIso F a).hom ≫ (regFunctor F).obj (𝟙_ D.carrier) ⊴ᵣ f := by
          rw [valueIso_hom, valueIso_hom, Category.assoc, ← Functor.map_comp_assoc]
          have hl : f ≫ (λ_ b).inv = (λ_ a).inv ≫ 𝟙_ D.carrier ◁ f := leftUnitor_inv_naturality f
          refine (congrArg (fun t => (regFunctor F).map t ≫ _) hl).trans ?_
          erw [Functor.map_comp, Category.assoc]
          exact congrArg (_ ≫ ·)
            (δᵣ_naturality_right (F := underFunctor F) (unitObj e) f)
        change (regFunctor F).map f ≫ (valueIso F b).hom ≫ p ⊵ᵣ b ≫ (valueIso F b).inv =
          ((valueIso F a).hom ≫ p ⊵ᵣ a ≫ (valueIso F a).inv) ≫ (regFunctor F).map f
        rw [reassoc_of% hn, MonoidalRightAction.action_exchange_assoc]
        simp only [Category.assoc, cancel_epi]
        rw [← cancel_mono (valueIso F b).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hn, Iso.inv_hom_id_assoc] }
  have hr : ∀ a b : D.carrier, lineatorRight F a b ≫ γ.app a ⊵ᵣ b =
      γ.app (a ⊗ b : D.carrier) ≫ lineatorRight F a b := by
    intro a b
    change lineatorRight F a b ≫
        ((valueIso F a).hom ≫ p ⊵ᵣ a ≫ (valueIso F a).inv) ⊵ᵣ b =
      ((valueIso F (a ⊗ b : D.carrier)).hom ≫ p ⊵ᵣ (a ⊗ b) ≫
        (valueIso F (a ⊗ b : D.carrier)).inv) ≫ lineatorRight F a b
    have h := lineatorRight_valueIso F a b
    have h' : (valueIso F (a ⊗ b : D.carrier)).inv ≫ lineatorRight F a b =
        (αᵣ _ a b).hom ≫ (valueIso F a).inv ⊵ᵣ b := by
      rw [Iso.inv_comp_eq, ← reassoc_of% h, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h, h']
    simp
  refine ⟨⟨γ, fun w m => left_comm_of_right F F γ (fun m d => hr m d) w m, fun m d => hr m d⟩,
    ?_⟩
  change (valueIso F (𝟙_ D.carrier)).hom ≫ p ⊵ᵣ 𝟙_ D.carrier ≫
      (valueIso F (𝟙_ D.carrier)).inv = p
  rw [← Category.assoc, Iso.comp_inv_eq, valueIso_unit, Iso.inv_comp_eq, ← Category.assoc,
    Iso.eq_comp_inv]
  simp

end Unit

end BraidedDualizability.FFT
