import Canon.RingTheory.ReducedQuotient
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Nilpotent.Lemmas

universe w v v' u u'

noncomputable section

open CategoryTheory MonoidalCategory Limits

attribute [local instance] endofunctorMonoidalCategory

namespace AlgebraicGeometry.GroupPrestack

variable {k : Type u} [CommRing k]

/-- An object of `G-mod = QCoh(G)-comod`: `C = F(k)`, `F(R) = QCoh(Spec R) ⊗ C`, with an action of
the group prestack `G`: for every `R` a monoidal functor `Discrete G(R) ⥤ End(F(R))`, `g ↦ (- · g)`
(`act(1) ≅ id`, `act(gh) ≅ act(g) ⋙ act(h)`, coherently), with `f^*(X · g) ≅ f^*(X) · f(g)` along
`f : R → R'`, trivial along `𝟙 R`, composing along `f ≫ f'`, and compatible with `ε` and `μ`.
See more: gaitsgory-sheaves-of-categories, §10.2.1.
Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
structure CategoryAction (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) where
  /-- `g ↦ (- · g)`. -/
  act (R : CommAlgCat.{u} k) : Discrete (G.obj R) ⥤ (F.obj R ⥤ F.obj R)
  /-- `act R` is monoidal: `act(1) ≅ id` and `act(gh) ≅ act(g) ⋙ act(h)`, coherently. -/
  [monoidal (R : CommAlgCat.{u} k) : (act R).Monoidal]
  /-- `(X · g)|_{R'} ≅ X|_{R'} · f(g)`. -/
  baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : G.obj R) :
    (act R).obj ⟨g⟩ ⋙ (F.map f).toFunctor ≅ (F.map f).toFunctor ⋙ (act R').obj ⟨(G.map f).hom g⟩
  /-- Base change along `𝟙 R` is the identity. -/
  baseChange_id (R : CommAlgCat.{u} k) (g : G.obj R) (X : F.obj R) :
    (baseChange (𝟙 R) g).hom.app X = eqToHom (by simp only [CategoryTheory.Functor.map_id,
        Cat.Hom.id_toFunctor, Functor.comp_obj, Functor.id_obj, GrpCat.hom_id, MonoidHom.id_apply])
  /-- Base change along `f ≫ f'` is base change along `f`, then along `f'`. -/
  baseChange_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (f' : R' ⟶ R'') (g : G.obj R)
      (X : F.obj R) :
    (baseChange (f ≫ f') g).hom.app X = eqToHom (by simp only [Functor.map_comp,
        Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
      (F.map f').toFunctor.map ((baseChange f g).hom.app X) ≫
        (baseChange f' ((G.map f).hom g)).hom.app ((F.map f).toFunctor.obj X) ≫
          eqToHom (by simp only [Functor.comp_obj, Functor.map_comp, Cat.Hom.comp_toFunctor,
            GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply])
  /-- Base change is compatible with `ε : id ⟶ act(1)`. -/
  baseChange_ε {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R) :
    (F.map f).toFunctor.map ((Functor.LaxMonoidal.ε (act R)).app X) ≫
        (baseChange f 1).hom.app X =
      (Functor.LaxMonoidal.ε (act R') ≫ (act R').map (Discrete.eqToHom
          (by simp only [Discrete.monoidal_tensorUnit_as, map_one]))).app
        ((F.map f).toFunctor.obj X)
  /-- Base change is compatible with `μ : act(g) ⋙ act(h) ⟶ act(gh)`. -/
  baseChange_μ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g h : G.obj R) (X : F.obj R) :
    (F.map f).toFunctor.map ((Functor.LaxMonoidal.μ (act R) ⟨g⟩ ⟨h⟩).app X) ≫
        (baseChange f (g * h)).hom.app X =
      (baseChange f h).hom.app (((act R).obj ⟨g⟩).obj X) ≫
        ((act R').obj ⟨(G.map f).hom h⟩).map ((baseChange f g).hom.app X) ≫
          (Functor.LaxMonoidal.μ (act R') ⟨(G.map f).hom g⟩ ⟨(G.map f).hom h⟩ ≫
            (act R').map (Discrete.eqToHom (by simp only [Discrete.monoidal_tensorObj_as,
                map_mul]))).app ((F.map f).toFunctor.obj X)

attribute [instance] CategoryAction.monoidal

namespace CategoryAction

/-- `g ↦ id` is monoidal.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
instance trivialMonoidal (M : Type*) [Monoid M] (C : Type*) [Category C] :
    ((Functor.const (Discrete M)).obj (𝟭 C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _ }

/-- The trivial action, `X · g = X`.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
def trivial (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) :
    CategoryAction G F where
  act _ := (Functor.const _).obj (𝟭 _)
  baseChange _ _ := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  baseChange_id _ _ _ := by simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.id_obj,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.comp_id, eqToHom_refl]
  baseChange_comp _ _ _ _ := by simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.id_obj,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.comp_id, CategoryTheory.Functor.map_id, Functor.map_comp,
    Cat.Hom.comp_toFunctor, eqToHom_naturality, eqToHom_trans, eqToHom_refl]
  baseChange_ε _ _ := by
    simp only [endofunctorMonoidalCategory_tensorUnit_obj, Functor.const_obj_obj, Functor.comp_obj,
      Functor.id_obj, Functor.CoreMonoidal.toLaxMonoidal_ε, Iso.refl_hom, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id,
      Functor.const_obj_map]
  baseChange_μ _ _ _ _ := by
    simp only [Functor.const_obj_obj, endofunctorMonoidalCategory_tensorObj_obj, Functor.id_obj,
      Functor.comp_obj, Functor.CoreMonoidal.toLaxMonoidal_μ, Iso.refl_hom, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id, Functor.id_map,
      Functor.const_obj_map]

/-- Restriction along a map `φ : G' → G` of group prestacks, `X · g' = X · φ(g')`.
See more: glc-ii-kac-moody-fle, §B.14.12, unnumbered.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
def restrict {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} {F : CommAlgCat.{u} k ⥤ Cat.{v, w}}
    (φ : G' ⟶ G) (a : CategoryAction G F) : CategoryAction G' F where
  act R := Discrete.monoidalFunctor (φ.app R).hom ⋙ a.act R
  baseChange {R R'} f g :=
    have h : (G.map f).hom ((φ.app R).hom g) = (φ.app R').hom ((G'.map f).hom g) := by
      simp only [NatTrans.naturality_apply]
    a.baseChange f ((φ.app R).hom g) ≪≫
      Functor.isoWhiskerLeft _ ((a.act R').mapIso (Discrete.eqToIso' h))
  baseChange_id R g X := by
    have hmap : ∀ {x y : Discrete (G.obj R)} (m : x ⟶ y),
        (a.act R).map m = eqToHom (congrArg _ (Discrete.ext (Discrete.eq_of_hom m))) := by
      rintro ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩; simp only [Discrete.id_def', Discrete.functor_map_id, eqToHom_refl]
    simp only [Functor.comp_obj, Discrete.monoidalFunctor_obj, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Functor.mapIso_hom, eqToIso.hom, hmap, NatTrans.comp_app,
      a.baseChange_id, Functor.whiskerLeft_app, eqToHom_app, eqToHom_trans]
  baseChange_comp {R R' R''} f f' g X := by
    have hmap : ∀ {R : CommAlgCat.{u} k} {x y : Discrete (G.obj R)} (m : x ⟶ y),
        (a.act R).map m = eqToHom (congrArg _ (Discrete.ext (Discrete.eq_of_hom m))) := by
      rintro _ ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩; simp only [Discrete.id_def', Discrete.functor_map_id, eqToHom_refl]
    have hbc : ∀ {g₁ g₂ : G.obj R'} (p : g₁ = g₂) (Y : F.obj R'),
        (a.baseChange f' g₁).hom.app Y =
          eqToHom (by subst p; rfl) ≫ (a.baseChange f' g₂).hom.app Y ≫
            eqToHom (by subst p; rfl) := by
      rintro _ _ rfl _; simp only [Functor.comp_obj, eqToHom_refl, Category.comp_id,
        Category.id_comp]
    simp only [Functor.comp_obj, Discrete.monoidalFunctor_obj, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Functor.mapIso_hom, eqToIso.hom, hmap, NatTrans.comp_app,
      a.baseChange_comp, Functor.whiskerLeft_app, eqToHom_app, Category.assoc, eqToHom_trans,
      Functor.map_comp]
    rw [hbc (by simp only [NatTrans.naturality_apply] :
      (G.map f).hom ((φ.app R).hom g) = (φ.app R').hom ((G'.map f).hom g))]
    simp only [eqToHom_map, Category.assoc]
    congr 4
    rw [eqToHom_trans]
    erw [eqToHom_trans]
  baseChange_ε {R R'} f X := by
    have hN : ∀ {g₁ g₂ : G.obj R} (m : (⟨g₁⟩ : Discrete (G.obj R)) ⟶ ⟨g₂⟩) (Y : F.obj R),
        (F.map f).toFunctor.map (((a.act R).map m).app Y) ≫ (a.baseChange f g₂).hom.app Y =
          (a.baseChange f g₁).hom.app Y ≫ ((a.act R').map (Discrete.eqToHom
            (congrArg (G.map f).hom (Discrete.eq_of_hom m)))).app ((F.map f).toFunctor.obj Y) := by
      rintro _ _ ⟨⟨⟨⟩⟩⟩ _; simp only [Functor.comp_obj, Discrete.id_def', Discrete.functor_map_id,
        NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_refl,
        Category.comp_id]
    simp only [Functor.LaxMonoidal.comp_ε, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    erw [Iso.trans_hom, NatTrans.comp_app, reassoc_of% hN, reassoc_of% (a.baseChange_ε f X)]
    simp only [Category.assoc, Functor.comp_map, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, ← NatTrans.comp_app, ← Functor.map_comp]
    have hmap : ∀ {x y : Discrete (G.obj R')} (m : x ⟶ y),
        (a.act R').map m = eqToHom (congrArg _ (Discrete.ext (Discrete.eq_of_hom m))) := by
      rintro ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩; simp only [Discrete.id_def', Discrete.functor_map_id, eqToHom_refl]
    simp only [endofunctorMonoidalCategory_tensorUnit_obj, Functor.comp_obj,
      Discrete.monoidalFunctor_obj, hmap, Discrete.monoidal_tensorUnit_as, Functor.mapIso_hom,
      eqToIso.hom, eqToHom_trans, NatTrans.comp_app, eqToHom_app]
  baseChange_μ {R R'} f g h X := by
    have hN : ∀ {g₁ g₂ : G.obj R} (m : (⟨g₁⟩ : Discrete (G.obj R)) ⟶ ⟨g₂⟩) (Y : F.obj R),
        (F.map f).toFunctor.map (((a.act R).map m).app Y) ≫ (a.baseChange f g₂).hom.app Y =
          (a.baseChange f g₁).hom.app Y ≫ ((a.act R').map (Discrete.eqToHom
            (congrArg (G.map f).hom (Discrete.eq_of_hom m)))).app ((F.map f).toFunctor.obj Y) := by
      rintro _ _ ⟨⟨⟨⟩⟩⟩ _; simp only [Functor.comp_obj, Discrete.id_def', Discrete.functor_map_id,
        NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_refl,
        Category.comp_id]
    have hmap : ∀ {x y : Discrete (G.obj R')} (m : x ⟶ y),
        (a.act R').map m = eqToHom (congrArg _ (Discrete.ext (Discrete.eq_of_hom m))) := by
      rintro ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩; simp only [Discrete.id_def', Discrete.functor_map_id, eqToHom_refl]
    have hM : ∀ {x₁ x₂ y₁ y₂ : G.obj R'} (m : (⟨x₁⟩ : Discrete (G.obj R')) ⟶ ⟨x₂⟩)
        (n : (⟨y₁⟩ : Discrete (G.obj R')) ⟶ ⟨y₂⟩) (Y : F.obj R'),
        ((a.act R').map n).app (((a.act R').obj ⟨x₁⟩).obj Y) ≫
            ((a.act R').obj ⟨y₂⟩).map (((a.act R').map m).app Y) ≫
              (Functor.LaxMonoidal.μ (a.act R') ⟨x₂⟩ ⟨y₂⟩).app Y =
          (Functor.LaxMonoidal.μ (a.act R') ⟨x₁⟩ ⟨y₁⟩).app Y ≫
            ((a.act R').map (Discrete.eqToHom (show x₁ * y₁ = x₂ * y₂ from
              congrArg₂ (· * ·) (Discrete.eq_of_hom m) (Discrete.eq_of_hom n)))).app Y := by
      rintro _ _ _ _ ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ _; simp only [hmap]; simp only [eqToHom_refl, NatTrans.id_app,
        CategoryTheory.Functor.map_id, Category.id_comp,
        endofunctorMonoidalCategory_tensorObj_obj]; exact (Category.comp_id _).symm
    simp only [Functor.LaxMonoidal.comp_μ, NatTrans.comp_app, Discrete.monoidalFunctor_obj]
    erw [Functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% hN,
      reassoc_of% (a.baseChange_μ f ((φ.app R).hom g) ((φ.app R).hom h) X)]
    dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.mapIso_hom, Functor.comp_obj, Functor.comp_map,
      Discrete.monoidalFunctor_obj]
    simp only [Category.assoc, Functor.map_comp]
    congr 1
    rw [← NatTrans.naturality_assoc]
    congr 1
    rw [reassoc_of% hM]
    simp only [hmap, eqToHom_app]
    erw [hmap, hmap]
    simp only [eqToHom_app, eqToHom_trans]
    rw [Category.assoc]
    erw [eqToHom_trans]

end CategoryAction

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- An object of `Hom_G(C, D)`: continuous functors `Φ_R`, compatible with base change
(`Φ_{R'}(X|_{R'}) ≅ Φ_R(X)|_{R'}`, trivial along `𝟙 R`, composing along `f ≫ f'`), with
isomorphisms `Φ(X) · g ≅ Φ(X · g)` compatible with the unit and the multiplication of the actions
and with base change along every `f : R → R'`.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
structure EquivariantFunctor {F F' : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : CategoryAction G F)
    (b : CategoryAction G F') where
  /-- `Φ_R`. -/
  func (R : CommAlgCat.{u} k) : F.obj R ⥤ F'.obj R
  /-- `Φ_R` is continuous: it preserves all small colimits. -/
  [continuous (R : CommAlgCat.{u} k) : PreservesColimits (func R)]
  /-- `Φ_{R'}(X|_{R'}) ≅ Φ_R(X)|_{R'}` along `f : R → R'`. -/
  baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    func R ⋙ (F'.map f).toFunctor ≅ (F.map f).toFunctor ⋙ func R'
  /-- Base change along `𝟙 R` is the identity. -/
  baseChange_id (R : CommAlgCat.{u} k) (X : F.obj R) :
    (baseChange (𝟙 R)).hom.app X = eqToHom (by simp only [CategoryTheory.Functor.map_id,
        Cat.Hom.id_toFunctor, Functor.comp_obj, Functor.id_obj])
  /-- Base change along `f ≫ f'` is base change along `f`, then along `f'`. -/
  baseChange_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (f' : R' ⟶ R'') (X : F.obj R) :
    (baseChange (f ≫ f')).hom.app X = eqToHom (by simp only [Functor.map_comp,
        Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
      (F'.map f').toFunctor.map ((baseChange f).hom.app X) ≫
        (baseChange f').hom.app ((F.map f).toFunctor.obj X) ≫
          eqToHom (by simp only [Functor.comp_obj, Functor.map_comp, Cat.Hom.comp_toFunctor])
  /-- `Φ(X) · g ≅ Φ(X · g)`. -/
  equiv (R : CommAlgCat.{u} k) (g : G.obj R) :
    func R ⋙ (b.act R).obj ⟨g⟩ ≅ (a.act R).obj ⟨g⟩ ⋙ func R
  /-- The equivariance is compatible with `act(1) ≅ id`. -/
  equiv_one (R : CommAlgCat.{u} k) (X : F.obj R) :
    (Functor.LaxMonoidal.ε (b.act R)).app ((func R).obj X) ≫ (equiv R 1).hom.app X =
      (func R).map ((Functor.LaxMonoidal.ε (a.act R)).app X)
  /-- The equivariance is compatible with `act(gh) ≅ act(g) ⋙ act(h)`. -/
  equiv_mul (R : CommAlgCat.{u} k) (g h : G.obj R) (X : F.obj R) :
    (Functor.LaxMonoidal.μ (b.act R) ⟨g⟩ ⟨h⟩).app ((func R).obj X) ≫
        (equiv R (g * h)).hom.app X =
      ((b.act R).obj ⟨h⟩).map ((equiv R g).hom.app X) ≫
        (equiv R h).hom.app (((a.act R).obj ⟨g⟩).obj X) ≫
          (func R).map ((Functor.LaxMonoidal.μ (a.act R) ⟨g⟩ ⟨h⟩).app X)
  /-- The equivariance commutes with base change along `f : R → R'` (of `Φ`, `a` and `b`). -/
  equiv_baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : G.obj R) (X : F.obj R) :
    (F'.map f).toFunctor.map ((equiv R g).hom.app X) ≫
        (baseChange f).hom.app (((a.act R).obj ⟨g⟩).obj X) ≫
          (func R').map ((a.baseChange f g).hom.app X) =
      (b.baseChange f g).hom.app ((func R).obj X) ≫
        ((b.act R').obj ⟨(G.map f).hom g⟩).map ((baseChange f).hom.app X) ≫
          (equiv R' ((G.map f).hom g)).hom.app ((F.map f).toFunctor.obj X)

attribute [instance] EquivariantFunctor.continuous

namespace EquivariantFunctor

variable {F F' F'' : CommAlgCat.{u} k ⥤ Cat.{v, w}} {a : CategoryAction G F}
  {b : CategoryAction G F'} {c : CategoryAction G F''}

/-- A morphism of `Hom_G(C, D)`: natural transformations `Φ_R ⟶ Ψ_R` commuting with the
equivariance isomorphisms and with base change.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
@[ext]
structure Hom (Φ Ψ : EquivariantFunctor a b) where
  /-- `Φ_R ⟶ Ψ_R`. -/
  app (R : CommAlgCat.{u} k) : Φ.func R ⟶ Ψ.func R
  /-- `app` commutes with `Φ(X) · g ≅ Φ(X · g)` and `Ψ(X) · g ≅ Ψ(X · g)`. -/
  app_equiv (R : CommAlgCat.{u} k) (g : G.obj R) (X : F.obj R) :
    ((b.act R).obj ⟨g⟩).map ((app R).app X) ≫ (Ψ.equiv R g).hom.app X =
      (Φ.equiv R g).hom.app X ≫ (app R).app (((a.act R).obj ⟨g⟩).obj X)
  /-- `app` commutes with the base-change isomorphisms of `Φ` and `Ψ`. -/
  app_baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R) :
    (F'.map f).toFunctor.map ((app R).app X) ≫ (Ψ.baseChange f).hom.app X =
      (Φ.baseChange f).hom.app X ≫ (app R').app ((F.map f).toFunctor.obj X)

/-- `Hom_G(C, D)` is a category: the morphisms of `Hom`, composed componentwise.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
instance category : Category (EquivariantFunctor a b) where
  Hom := Hom
  id Φ :=
    { app := fun R => 𝟙 (Φ.func R)
      app_equiv := fun _ _ _ => by simp only [Functor.comp_obj, NatTrans.id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      app_baseChange := fun _ _ => by simp only [Functor.comp_obj, NatTrans.id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
  comp α β :=
    { app := fun R => α.app R ≫ β.app R
      app_equiv := fun R g X => by
        simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc, β.app_equiv,
          reassoc_of% α.app_equiv]
      app_baseChange := fun f X => by
        simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc, β.app_baseChange,
          reassoc_of% α.app_baseChange] }
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- The identity of `C` as an object of `Hom_G(C, C)`.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
def id (a : CategoryAction G F) : EquivariantFunctor a a where
  func _ := 𝟭 _
  baseChange _ := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  baseChange_id _ _ := by simp only [Functor.id_obj, Functor.comp_obj, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
    Category.comp_id, eqToHom_refl]
  baseChange_comp _ _ _ := by simp only [Functor.id_obj, Functor.comp_obj, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
    Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl]
  equiv _ _ := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  equiv_one _ _ := by
    simp only [Functor.id_obj, endofunctorMonoidalCategory_tensorUnit_obj,
      Functor.comp_obj, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Category.comp_id, Functor.id_map]
    exact Category.comp_id _
  equiv_mul _ _ _ _ := by
    simp only [Functor.id_obj, endofunctorMonoidalCategory_tensorObj_obj,
      Functor.comp_obj, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Category.comp_id, CategoryTheory.Functor.map_id, Functor.id_map,
      Category.id_comp]
    exact Category.comp_id _
  equiv_baseChange _ _ _ := by
    simp only [Functor.comp_obj, Functor.id_obj, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
      Category.comp_id, CategoryTheory.Functor.map_id, Functor.id_map, Category.id_comp]

/-- The composite `Ψ ∘ Φ` in `Hom_G`: `(Ψ ∘ Φ)(X) · g ≅ Ψ(Φ(X) · g) ≅ Ψ(Φ(X · g))`.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
def comp (Φ : EquivariantFunctor a b) (Ψ : EquivariantFunctor b c) : EquivariantFunctor a c where
  func R := Φ.func R ⋙ Ψ.func R
  baseChange {R R'} f := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Ψ.baseChange f) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Φ.baseChange f) _ ≪≫
      Functor.associator _ _ _
  baseChange_id R X := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Category.id_comp,
      Category.comp_id, Ψ.baseChange_id, Φ.baseChange_id, eqToHom_map, eqToHom_trans]
  baseChange_comp {R R' R''} f f' X := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Category.id_comp,
      Category.comp_id, Ψ.baseChange_comp, Φ.baseChange_comp, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
    have h := (Ψ.baseChange f').hom.naturality ((Φ.baseChange f).hom.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at h
    rw [reassoc_of% h]
  equiv R g := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Ψ.equiv R g) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Φ.equiv R g) _ ≪≫
      Functor.associator _ _ _
  equiv_one R X := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map,
      Category.id_comp, Category.comp_id]
    rw [reassoc_of% (Ψ.equiv_one R _), ← Functor.map_comp, Φ.equiv_one]
  equiv_mul R g h X := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map,
      Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    rw [reassoc_of% (Ψ.equiv_mul R g h _), ← Functor.map_comp, Φ.equiv_mul]
    simp only [Functor.map_comp]
    rw [← reassoc_of% ((Ψ.equiv R h).hom.naturality ((Φ.equiv R g).hom.app X))]
  equiv_baseChange {R R'} f g X := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map,
      Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    have h₁ := (Ψ.baseChange f).hom.naturality ((Φ.equiv R g).hom.app X)
    have h₂ := (Ψ.equiv R' ((G.map f).hom g)).hom.naturality ((Φ.baseChange f).hom.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
    rw [reassoc_of% h₁, ← Functor.map_comp (Ψ.func R'), ← Functor.map_comp (Ψ.func R'),
      Φ.equiv_baseChange, Functor.map_comp, Functor.map_comp,
      reassoc_of% (Ψ.equiv_baseChange f g ((Φ.func R).obj X)), reassoc_of% h₂]

/-- Restriction of an equivariant functor along `φ : G' → G`.
See more: glc-ii-kac-moody-fle, §B.14.12, unnumbered.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
def restrict {G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G' ⟶ G) (Φ : EquivariantFunctor a b) :
    EquivariantFunctor (a.restrict φ) (b.restrict φ) where
  func := Φ.func
  baseChange := Φ.baseChange
  baseChange_id := Φ.baseChange_id
  baseChange_comp := Φ.baseChange_comp
  equiv R g := Φ.equiv R ((φ.app R).hom g)
  equiv_one R X := by
    have hE : ∀ {g₁ g₂ : G.obj R} (m : (⟨g₁⟩ : Discrete (G.obj R)) ⟶ ⟨g₂⟩) (Y : F.obj R),
        ((b.act R).map m).app ((Φ.func R).obj Y) ≫ (Φ.equiv R g₂).hom.app Y =
          (Φ.equiv R g₁).hom.app Y ≫ (Φ.func R).map (((a.act R).map m).app Y) := by
      rintro _ _ ⟨⟨⟨⟩⟩⟩ _; simp only [Functor.comp_obj, Discrete.id_def', Discrete.functor_map_id,
        NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    let m : (⟨1⟩ : Discrete (G.obj R)) ⟶ ⟨(φ.app R).hom 1⟩ := Discrete.eqToHom (map_one _).symm
    change (Functor.LaxMonoidal.ε (b.act R) ≫ (b.act R).map m).app _ ≫
        (Φ.equiv R ((φ.app R).hom 1)).hom.app X =
      (Φ.func R).map ((Functor.LaxMonoidal.ε (a.act R) ≫ (a.act R).map m).app X)
    simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp]
    erw [hE, reassoc_of% (Φ.equiv_one R X)]
  equiv_mul R g h X := by
    have hE : ∀ {g₁ g₂ : G.obj R} (m : (⟨g₁⟩ : Discrete (G.obj R)) ⟶ ⟨g₂⟩) (Y : F.obj R),
        ((b.act R).map m).app ((Φ.func R).obj Y) ≫ (Φ.equiv R g₂).hom.app Y =
          (Φ.equiv R g₁).hom.app Y ≫ (Φ.func R).map (((a.act R).map m).app Y) := by
      rintro _ _ ⟨⟨⟨⟩⟩⟩ _; simp only [Functor.comp_obj, Discrete.id_def', Discrete.functor_map_id,
        NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    let m : (⟨(φ.app R).hom g * (φ.app R).hom h⟩ : Discrete (G.obj R)) ⟶ ⟨(φ.app R).hom (g * h)⟩ :=
      Discrete.eqToHom (map_mul _ _ _).symm
    change (Functor.LaxMonoidal.μ (b.act R) ⟨(φ.app R).hom g⟩ ⟨(φ.app R).hom h⟩ ≫
        (b.act R).map m).app _ ≫
          (Φ.equiv R ((φ.app R).hom (g * h))).hom.app X =
      ((b.act R).obj ⟨(φ.app R).hom h⟩).map ((Φ.equiv R ((φ.app R).hom g)).hom.app X) ≫
        (Φ.equiv R ((φ.app R).hom h)).hom.app (((a.act R).obj ⟨(φ.app R).hom g⟩).obj X) ≫
          (Φ.func R).map ((Functor.LaxMonoidal.μ (a.act R) ⟨(φ.app R).hom g⟩ ⟨(φ.app R).hom h⟩ ≫
            (a.act R).map m).app X)
    simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp]
    erw [hE]
    rw [← Category.assoc, Φ.equiv_mul]
    simp only [Category.assoc]
  equiv_baseChange {R R'} f g X := by
    have hE : ∀ {g₁ g₂ : G.obj R'} (m : (⟨g₁⟩ : Discrete (G.obj R')) ⟶ ⟨g₂⟩) (Y : F.obj R'),
        ((b.act R').map m).app ((Φ.func R').obj Y) ≫ (Φ.equiv R' g₂).hom.app Y =
          (Φ.equiv R' g₁).hom.app Y ≫ (Φ.func R').map (((a.act R').map m).app Y) := by
      rintro _ _ ⟨⟨⟨⟩⟩⟩ _; simp only [Functor.comp_obj, Discrete.id_def', Discrete.functor_map_id,
        NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
    dsimp only [CategoryAction.restrict, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.mapIso_hom, Functor.comp_obj,
      Functor.comp_map, Discrete.monoidalFunctor_obj]
    rw [Functor.map_comp, reassoc_of% (Φ.equiv_baseChange f _ X), ← hE, Category.assoc,
      NatTrans.naturality_assoc]

end EquivariantFunctor

variable (G) in
/-- `Rep(G) := Hom_G(Vect, Vect)`, `V` the family `R ↦ QCoh(Spec R)` with the trivial action; a
category by `EquivariantFunctor.category`.
See more: gaitsgory-sheaves-of-categories, §10.2.2.
Catalogue: rt-def-rep-hom-g. -/
abbrev Rep (V : CommAlgCat.{u} k ⥤ Cat.{v, w}) : Type _ :=
  EquivariantFunctor (CategoryAction.trivial G V) (CategoryAction.trivial G V)

variable {B : Type u} [CommRing B]

/-- A strong action of `K` (`K = L⁺(G)_S`, `S = Spec B`) on a `QCoh(S)`-linear `C = F(B)`: a
`D-mod^rel_{/S}(K)`-comodule structure, `D-mod^rel_{/S}(K) = QCoh(K_dR ×_{S_dR} S)`, i.e. an
action of the group prestack `R ↦ K(R_red)` over `S`.
See more: glc-ii-kac-moody-fle, §B.14.9, unnumbered.
Catalogue: rt-def-strong-action-group-scheme-category. -/
abbrev StrongAction (K : CommAlgCat.{u} B ⥤ GrpCat.{u}) (F : CommAlgCat.{u} B ⥤ Cat.{v, w}) :=
  CategoryAction (CommAlgCat.nilradicalReduction B ⋙ K) F

/-- `L⁺(𝔤)-mod_S` by its universal property: `E` with a strong action of `K = L⁺(G)_S` and
`oblv : E → QCoh(S)` (`Q`, `R ↦ QCoh(Spec R)`, trivial action) equivariant for the weak action
(the strong one restricted along `K → K_dR`), terminal: each such `(E', o)` lifts strongly
equivariantly with `lift ⋙ oblv ≅ o` as weakly equivariant functors, and two strongly equivariant
`L₁, L₂` with `L₁ ⋙ oblv ≅ L₂ ⋙ oblv` as weakly equivariant functors are isomorphic as strongly
equivariant functors.
See more: glc-ii-kac-moody-fle, §B.14.12, unnumbered.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
structure ArcLieModCat (K : CommAlgCat.{u} B ⥤ GrpCat.{u})
    (Q : CommAlgCat.{u} B ⥤ Cat.{v, w}) where
  /-- The family of categories `R ↦ L⁺(𝔤)-mod_{Spec R}`. -/
  E : CommAlgCat.{u} B ⥤ Cat.{v, w}
  /-- The strong action of `K` on `E`. -/
  strong : StrongAction K E
  /-- `oblv : E → QCoh(S)`, equivariant from the weak action to the trivial one. -/
  oblv : EquivariantFunctor (CategoryAction.restrict ((Functor.leftUnitor K).inv ≫
    Functor.whiskerRight (CommAlgCat.toReduction B) K) strong) (CategoryAction.trivial K Q)
  /-- The strongly equivariant lift of a weakly equivariant `o : E' → QCoh(S)`. -/
  lift {E' : CommAlgCat.{u} B ⥤ Cat.{v, w}} (s : StrongAction K E')
    (o : EquivariantFunctor (CategoryAction.restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K) s) (CategoryAction.trivial K Q)) :
    EquivariantFunctor s strong
  /-- `lift ⋙ oblv ≅ o` as weakly equivariant functors. -/
  fac {E' : CommAlgCat.{u} B ⥤ Cat.{v, w}} (s : StrongAction K E')
    (o : EquivariantFunctor (CategoryAction.restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K) s) (CategoryAction.trivial K Q)) :
    ((lift s o).restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K)).comp oblv ≅ o
  /-- Lifts are unique up to isomorphism of strongly equivariant functors. -/
  uniq {E' : CommAlgCat.{u} B ⥤ Cat.{v, w}} (s : StrongAction K E')
    (L₁ L₂ : EquivariantFunctor s strong)
    (θ : (L₁.restrict ((Functor.leftUnitor K).inv ≫
        Functor.whiskerRight (CommAlgCat.toReduction B) K)).comp oblv ≅
      (L₂.restrict ((Functor.leftUnitor K).inv ≫
        Functor.whiskerRight (CommAlgCat.toReduction B) K)).comp oblv) :
    L₁ ≅ L₂

end AlgebraicGeometry.GroupPrestack

namespace AlgebraicGeometry.AffineGrassmannian

/-- The abstract category `M(GR) = lim→_Y M(Y)`: the colimit in `Cat` of the filtered diagram of the
categories `M(Y)` of D-modules on the closed subschemes `Y ⊂ GR`, along the direct images `i_*`.
See more: beilinson-drinfeld-hitchin, §5.2.10.
Catalogue: rt-def-abstract-category-m-d-modules-affine-grassmannian. -/
def abstractDModules {I : Type v} [Category.{v} I] [IsFiltered I] (M : I ⥤ Cat.{v, v}) :
    Cat.{v, v} :=
  Limits.colimit M

/-- The monodromic subcategory `D-mod(Gr)^{Ĝ(O)-mon}`: the full subcategory of `D-mod(Gr)`
generated under colimits by the essential image of `oblv : Sph(G)^{loc.c} → D-mod(Gr)`.
See more: arinkin-gaitsgory-singular-support, §12.6.1, unnumbered.
Catalogue: rt-def-monodromic-subcategory-d-mod-mon. -/
def monodromic {D : Type u} [Category.{v} D] {Sph : Type u'} [Category.{v'} Sph] (oblv : Sph ⥤ D) :
    ObjectProperty D :=
  ObjectProperty.colimitsClosure oblv.essImage (fun J : Cat.{v, v} => (J : Type v))

end AlgebraicGeometry.AffineGrassmannian

namespace AlgebraicGeometry.IndAffine

/-- The continuous vector fields `Der O_GR` on an ind-affine chart `O = lim O_Y` (`𝓘` the ideals
`I_Y` of the closed subschemes `Y`, a directed system: `I_{Y₁} ∩ I_{Y₂}` contains some `I_Y`): the
`k`-derivations `ξ` with `∀ I ∈ 𝓘, ∃ J ∈ 𝓘, ξ(J) ⊆ I`, a Lie subalgebra of `Der_k(O, O)`.
See more: beilinson-drinfeld-hitchin, §5.2.10-5.2.11.
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
def continuousDerivations (k : Type*) {O : Type*} [CommRing k] [CommRing O] [Algebra k O]
    (𝓘 : Set (Ideal O)) (h𝓘 : DirectedOn (· ≥ ·) 𝓘) : LieSubalgebra k (Derivation k O O) where
  carrier := {ξ | ∀ I ∈ 𝓘, ∃ J ∈ 𝓘, ∀ f ∈ J, ξ f ∈ I}
  zero_mem' I hI := ⟨I, hI, fun _ _ => by simp only [Derivation.zero_apply, Submodule.zero_mem]⟩
  add_mem' {ξ η} hξ hη I hI := by
    obtain ⟨J₁, hJ₁, h₁⟩ := hξ I hI
    obtain ⟨J₂, hJ₂, h₂⟩ := hη I hI
    obtain ⟨J, hJ, hJJ₁, hJJ₂⟩ := h𝓘 J₁ hJ₁ J₂ hJ₂
    exact ⟨J, hJ, fun f hf => by
      simpa only [Derivation.add_apply] using I.add_mem (h₁ f (hJJ₁ hf)) (h₂ f (hJJ₂ hf))⟩
  smul_mem' c {ξ} hξ I hI := by
    obtain ⟨J, hJ, h⟩ := hξ I hI
    exact ⟨J, hJ, fun f hf => by
      simpa only [Derivation.smul_apply, algebraMap_smul] using I.smul_of_tower_mem c (h f hf)⟩
  lie_mem' {ξ η} hξ hη I hI := by
    obtain ⟨J₁, hJ₁, h₁⟩ := hξ I hI
    obtain ⟨J₂, hJ₂, h₂⟩ := hη J₁ hJ₁
    obtain ⟨J₃, hJ₃, h₃⟩ := hη I hI
    obtain ⟨J₄, hJ₄, h₄⟩ := hξ J₃ hJ₃
    obtain ⟨J, hJ, hJJ₂, hJJ₄⟩ := h𝓘 J₂ hJ₂ J₄ hJ₄
    exact ⟨J, hJ, fun f hf => by
      rw [Derivation.commutator_apply]
      exact I.sub_mem (h₁ _ (h₂ f (hJJ₂ hf))) (h₃ _ (h₄ f (hJJ₄ hf)))⟩

/-- A D-module on `GR` as a sheaf, on an ind-affine chart `O = lim O_Y` (`𝓘` the ideals of the
closed subschemes `Y`, directed): an `O`-module `P`, each section supported on some `Y`, with a
right action of the continuous derivations `continuousDerivations k 𝓘 h𝓘`: `p·(fξ) = (fp)·ξ`,
`f(p·ξ) = (fp)·ξ + ξ(f)p`, `p·[ξ,η] = (p·ξ)·η - (p·η)·ξ`, and `p·ξ = 0` once `ξ(O) ⊆ I_Y` for
some `Y` depending on `p`.
See more: beilinson-drinfeld-hitchin, §5.2.10-5.2.11.
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
structure ContinuousRightDerAction (k O : Type*) [CommRing k] [CommRing O] [Algebra k O]
    (𝓘 : Set (Ideal O)) (h𝓘 : DirectedOn (· ≥ ·) 𝓘) (P : Type*) [AddCommGroup P]
    [Module O P] where
  /-- Each section `p` is supported on some closed subscheme `Y`: `I_Y · p = 0`. -/
  supported (p : P) : ∃ I ∈ 𝓘, ∀ a ∈ I, a • p = 0
  /-- `p ↦ ξ ↦ p · ξ`, for continuous vector fields `ξ`. -/
  act : P →+ continuousDerivations k 𝓘 h𝓘 →+ P
  /-- `p·(fξ) = (fp)·ξ`: the action is `O`-linear in the vector field (`fξ` is continuous). -/
  act_smul (p : P) (f : O) (ξ : continuousDerivations k 𝓘 h𝓘) :
    act p ⟨f • (ξ : Derivation k O O), fun I hI => (ξ.2 I hI).imp fun _ ⟨hJ, h⟩ =>
      ⟨hJ, fun g hg => I.mul_mem_left f (h g hg)⟩⟩ = act (f • p) ξ
  /-- The right Leibniz rule `f(p·ξ) = (fp)·ξ + ξ(f)p`. -/
  smul_act (p : P) (f : O) (ξ : continuousDerivations k 𝓘 h𝓘) :
    f • act p ξ = act (f • p) ξ + (ξ : Derivation k O O) f • p
  /-- `p·[ξ,η] = (p·ξ)·η - (p·η)·ξ`: a right action of the Lie algebra of continuous
  derivations. -/
  act_lie (p : P) (ξ η : continuousDerivations k 𝓘 h𝓘) :
    act p ⁅ξ, η⁆ = act (act p ξ) η - act (act p η) ξ
  /-- Continuity: for each `p` some `I_Y` with `p·ξ = 0` whenever `ξ(O) ⊆ I_Y`. -/
  continuous (p : P) : ∃ I ∈ 𝓘, ∀ ξ : continuousDerivations k 𝓘 h𝓘,
    (∀ f, (ξ : Derivation k O O) f ∈ I) → act p ξ = 0

end AlgebraicGeometry.IndAffine
