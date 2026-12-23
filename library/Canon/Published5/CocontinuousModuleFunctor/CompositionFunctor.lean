/-
Composition of cocontinuous module functors as a functor of one and of two variables, after Douglas,
Schommer-Pries and Snyder, Dualizable tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# Composition with a module functor

Let `M`, `N` and `P` be bimodule categories in the presentable setting on which the same tensor
category `C` acts from the left, while `D`, `E` and `E'` act from the right. To act on the composite
`F.comp G` of two `C`-module functors `F : M → N` and `G : N → P` from the left is to act on `F`,
and to act on it from the right is to act on `G`. An object of `E` gives the same composite whether
it acts on `F` from the right or on `G` from the left.

## Main definitions

* `Published5.CocontinuousModuleFunctor.compFunctor M N P`: composition as a functor of two
  variables.
* `Published5.CocontinuousModuleFunctor.postcompose M G`: the functor `F ↦ F.comp G` of left module
  categories over `D`.
* `Published5.CocontinuousModuleFunctor.precompose P F`: the functor `G ↦ F.comp G` of right module
  categories over `E'`.
* `Published5.CocontinuousModuleFunctor.compBalancedFunctor M N P`: composition as an `E`-balanced
  functor.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C D E E' : TensCat k}

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E} {P : BimodCatB C E'}

section Actions

/-- To act on a composite from the left is to act on its first factor. -/
noncomputable def leftActionCompIso (d : D.carrier) (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) : (d ⊙ₗ F).comp G ≅ d ⊙ₗ F.comp G :=
  associator (actionRight M d) F G

/-- To act on a composite from the right is to act on its second factor. -/
noncomputable def compRightActionIso (F : CocontinuousModuleFunctor M N)
    (G : CocontinuousModuleFunctor N P) (e' : E'.carrier) :
    F.comp (G ⊙ᵣ e') ≅ F.comp G ⊙ᵣ e' :=
  (associator F G (actionRight P e')).symm

/-- A composite is the same whether an object acts on its first factor from the right or on its
second factor from the left. -/
noncomputable def rightActionCompIso (F : CocontinuousModuleFunctor M N) (e : E.carrier)
    (G : CocontinuousModuleFunctor N P) : (F ⊙ᵣ e).comp G ≅ F.comp (e ⊙ₗ G) :=
  associator F (actionRight N e) G

variable (F : CocontinuousModuleFunctor M N) (G : CocontinuousModuleFunctor N P)
  (d : D.carrier) (e : E.carrier) (e' : E'.carrier) (m : M.carrier)

/-- The components of `leftActionCompIso` are identities. -/
@[simp]
theorem natTrans_leftActionCompIso_hom_app :
    (natTrans (leftActionCompIso d F G).hom).app m =
      𝟙 (G.functor.obj (F.functor.obj (m ⊙ᵣ d))) :=
  natTrans_associator_hom_app _ _ _ _

/-- The components of `compRightActionIso` are identities. -/
@[simp]
theorem natTrans_compRightActionIso_hom_app :
    (natTrans (compRightActionIso F G e').hom).app m =
      𝟙 (G.functor.obj (F.functor.obj m) ⊙ᵣ e') :=
  natTrans_associator_inv_app _ _ _ _

/-- The components of `rightActionCompIso` are identities. -/
@[simp]
theorem natTrans_rightActionCompIso_hom_app :
    (natTrans (rightActionCompIso F e G).hom).app m =
      𝟙 (G.functor.obj (F.functor.obj m ⊙ᵣ e)) :=
  natTrans_associator_hom_app _ _ _ _

end Actions

variable (M N P) in
/-- Composition of module functors, as a functor of two variables. -/
@[simps]
noncomputable def compFunctor :
    CocontinuousModuleFunctor M N ⥤ CocontinuousModuleFunctor N P ⥤
      CocontinuousModuleFunctor M P where
  obj F :=
    { obj G := F.comp G
      map η := F.whiskerLeft η
      map_id G := by ext; simp
      map_comp η θ := by ext; simp }
  map η :=
    { app G := whiskerRight η G
      naturality G H θ := by ext; simp }
  map_id F := by ext; simp
  map_comp η θ := by ext; simp

variable (M N P) in
/-- Composition of module functors is linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_compFunctor : IsCocontinuousBilinear k (compFunctor M N P) := by
  refine ⟨fun F => isCocontinuousLinear_of_evaluation _ fun m => ?_,
    fun G => isCocontinuousLinear_of_evaluation _ fun m => ?_⟩
  · let e : forget N P ⋙ (evaluation N.carrier P.carrier).obj (F.functor.obj m) ≅
        (compFunctor M N P).obj F ⋙ forget M P ⋙ (evaluation M.carrier P.carrier).obj m :=
      NatIso.ofComponents (fun G => Iso.refl _) fun η => (Category.comp_id _).trans
        ((natTrans_whiskerLeft_app F η m).symm.trans (Category.id_comp _).symm)
    exact (isCocontinuousLinear_evaluation N P (F.functor.obj m)).of_iso e
  · let e : (forget M N ⋙ (evaluation M.carrier N.carrier).obj m) ⋙ G.functor ≅
        (compFunctor M N P).flip.obj G ⋙ forget M P ⋙ (evaluation M.carrier P.carrier).obj m :=
      NatIso.ofComponents (fun F => Iso.refl _) fun η => (Category.comp_id _).trans
        ((natTrans_whiskerRight_app η G m).symm.trans (Category.id_comp _).symm)
    exact ((isCocontinuousLinear_evaluation M N m).comp k G.isCocontinuousLinear).of_iso e

variable (M) in
/-- For a module functor `G : N → P` the functor `F ↦ F.comp G` from `Fun_C(M, N)` to `Fun_C(M, P)`,
as a functor of left module categories over the tensor category `D` that acts on `M` from the right.
To act on a composite from the left is to act on its first factor: the isomorphisms
`(d ⊙ₗ F).comp G ≅ d ⊙ₗ F.comp G` have identities as components, since both sides send `m` to
`G (F (m ⊙ᵣ d))`.

See more: dsps-dualizable-tensor-categories p.40
See more: dsps-dualizable-tensor-categories p.50
See more: dsps-dualizable-tensor-categories p.44 -/
noncomputable def postcompose (G : CocontinuousModuleFunctor N P) :
    LeftModuleFunctor k D.carrier (CocontinuousModuleFunctor M N)
      (CocontinuousModuleFunctor M P) where
  functor := (compFunctor M N P).flip.obj G
  leftLinear := TensorCat.leftLinearOfLineator _ (fun d F => leftActionCompIso d F G)
    (fun {d d'} f F => by
      change whiskerRight (f ⊵ₗ F) G ≫ (leftActionCompIso d' F G).hom =
        (leftActionCompIso d F G).hom ≫ f ⊵ₗ F.comp G
      ext
      simp)
    (fun d {F F'} η => by
      change whiskerRight (d ⊴ₗ η) G ≫ (leftActionCompIso d F' G).hom =
        (leftActionCompIso d F G).hom ≫ d ⊴ₗ whiskerRight η G
      ext
      simp)
    (fun d d' F => by
      change (leftActionCompIso (d ⊗ d') F G).hom ≫ (αₗ d d' (F.comp G)).hom =
        whiskerRight (αₗ d d' F).hom G ≫ (leftActionCompIso d (d' ⊙ₗ F) G).hom ≫
          d ⊴ₗ (leftActionCompIso d' F G).hom
      ext
      simp)
    (fun F => by
      change (leftActionCompIso (𝟙_ D.carrier) F G).hom ≫ (λₗ (F.comp G)).hom =
        whiskerRight (λₗ F).hom G
      ext
      simp)
  isRightExactLinear :=
    have h := ((isCocontinuousBilinear_compFunctor M N P).2 G).isRightExactLinear
    ⟨h.1, h.2.1, h.2.2⟩

variable (P) in
/-- For a module functor `F : M → N` the functor `G ↦ F.comp G` from `Fun_C(N, P)` to `Fun_C(M, P)`,
as a functor of right module categories over the tensor category `E'` that acts on `P` from the
right. To act on a composite from the right is to act on its second factor: the isomorphisms
`F.comp (G ⊙ᵣ e') ≅ F.comp G ⊙ᵣ e'` have identities as components, since both sides send `m` to
`G (F m) ⊙ᵣ e'`.

See more: dsps-dualizable-tensor-categories p.40
See more: dsps-dualizable-tensor-categories p.50
See more: dsps-dualizable-tensor-categories p.44 -/
noncomputable def precompose (F : CocontinuousModuleFunctor M N) :
    RightModuleFunctor k E'.carrier (CocontinuousModuleFunctor N P)
      (CocontinuousModuleFunctor M P) where
  functor := (compFunctor M N P).obj F
  rightLinear := TensorCat.rightLinearOfLineator _ (fun G e => compRightActionIso F G e)
    (fun G {e e'} f => by
      change F.whiskerLeft (G ⊴ᵣ f) ≫ (compRightActionIso F G e').hom =
        (compRightActionIso F G e).hom ≫ F.comp G ⊴ᵣ f
      ext
      simp)
    (fun {G G'} η e => by
      change F.whiskerLeft (η ⊵ᵣ e) ≫ (compRightActionIso F G' e).hom =
        (compRightActionIso F G e).hom ≫ F.whiskerLeft η ⊵ᵣ e
      ext
      simp)
    (fun G e e' => by
      change (compRightActionIso F G (e ⊗ e')).hom ≫ (αᵣ (F.comp G) e e').hom =
        F.whiskerLeft (αᵣ G e e').hom ≫ (compRightActionIso F (G ⊙ᵣ e) e').hom ≫
          (compRightActionIso F G e).hom ⊵ᵣ e'
      ext
      simp)
    (fun G => by
      change (compRightActionIso F G (𝟙_ E'.carrier)).hom ≫ (ρᵣ (F.comp G)).hom =
        F.whiskerLeft (ρᵣ G).hom
      ext
      simp)
  isRightExactLinear :=
    have h := ((isCocontinuousBilinear_compFunctor M N P).1 F).isRightExactLinear
    ⟨h.1, h.2.1, h.2.2⟩

variable (M N P) in
/-- Composition of module functors `M → N → P` as a functor of two variables that is balanced over
the tensor category `E` that acts on `N` from the right. A composite is the same whether an object
`e` of `E` acts on its first factor from the right or on its second factor from the left: the
isomorphisms `(F ⊙ᵣ e).comp G ≅ F.comp (e ⊙ₗ G)` have identities as components, since both sides
send `m` to `G (F m ⊙ᵣ e)`.

See more: dsps-dualizable-tensor-categories p.41
See more: dsps-dualizable-tensor-categories p.44
See more: dsps-dualizable-tensor-categories p.51 -/
noncomputable def compBalancedFunctor :
    TensorCat.BalancedFunctor k E.carrier (CocontinuousModuleFunctor M N)
      (CocontinuousModuleFunctor N P) (CocontinuousModuleFunctor M P) where
  functor := compFunctor M N P
  isRightExactBilinear := (isCocontinuousBilinear_compFunctor M N P).isRightExactBilinear
  balancing F e G := rightActionCompIso F e G
  balancing_naturality {F F' e₁ e₂ G G'} f g h := by
    change whiskerRight (f ⊙ᵣₘ g) G ≫ (F' ⊙ᵣ e₂).whiskerLeft h ≫
        (rightActionCompIso F' e₂ G').hom =
      (rightActionCompIso F e₁ G).hom ≫ whiskerRight f (e₁ ⊙ₗ G) ≫ F'.whiskerLeft (g ⊙ₗₘ h)
    ext
    simp [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def]
  pentagon F e₁ e₂ G := by
    change whiskerRight (αᵣ F e₁ e₂).hom G ≫ (rightActionCompIso (F ⊙ᵣ e₁) e₂ G).hom ≫
        (rightActionCompIso F e₁ (e₂ ⊙ₗ G)).hom =
      (rightActionCompIso F (e₁ ⊗ e₂) G).hom ≫ F.whiskerLeft (αₗ e₁ e₂ G).hom
    ext
    simp
  triangle F G := by
    change (rightActionCompIso F (𝟙_ E.carrier) G).hom ≫ F.whiskerLeft (λₗ G).hom =
      whiskerRight (ρᵣ F).hom G
    ext
    simp

end CocontinuousModuleFunctor

end Published5
