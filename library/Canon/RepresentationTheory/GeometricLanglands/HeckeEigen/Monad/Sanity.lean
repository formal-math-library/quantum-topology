import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Monad
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.CharP.Two
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace MonadSanity

/-- The symmetric group `S₃` as a monoid object of `Type`. -/
abbrev permMon : Mon Type := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Equiv.Perm (Fin 3)))

/-- `(ZMod 3, ·)` as a commutative monoid object of `Type`. -/
abbrev zmod3Alg : CommMon Type :=
  CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of (ZMod 3))

/-- Extensionality for morphisms of `Type`. -/
theorem typeHom_ext {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext (FC := TypeCat.Fun) f g h

/-- The group of order two. -/
abbrev G2 : Type := Multiplicative (ZMod 2)

/-- The trivial left action of `Discrete G2` on `Type`. -/
instance trivialLeftAction : MonoidalLeftAction (Discrete G2) Type where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

/-- The trivial right action of `Discrete G2` on `Type`. -/
instance trivialRightAction : MonoidalRightAction (Discrete G2) Type where
  actionObj X _ := X
  actionHomRight X _ _ _ := 𝟙 X
  actionHomLeft f _ := f
  actionAssocIso X _ _ := Iso.refl X
  actionUnitIso X := Iso.refl X

open MonoidalRightAction in
/-- The middle associator of the trivial bimodule. -/
def βG (V : Discrete G2) (n : Type) (W : Discrete G2) : (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W :=
  Iso.refl n

/-- The free `G`-set `G × X` as a Hecke eigen-object (`g` acts by left multiplication). -/
def freeEigen (X : Type) : HeckeEigen βG where
  obj := G2 × X
  eigen g := ((Equiv.mulLeft g.as).prodCongr (Equiv.refl X)).toIso
  eigen_naturality f := by
    cases Discrete.ext (Discrete.eq_of_hom f)
    exact typeHom_ext fun _ => rfl
  eigen_tensor V W := typeHom_ext fun (p : G2 × X) => Prod.ext (mul_assoc V.as W.as p.1) rfl
  eigen_unit := typeHom_ext fun (p : G2 × X) => Prod.ext (one_mul p.1) rfl

/-- `X ↦ G × X` as a functor to Hecke eigen-objects. -/
def freeFunctor : Type ⥤ HeckeEigen βG where
  obj := freeEigen
  map {X Y} f := ⟨TypeCat.ofHom fun (p : G2 × X) => ((p.1, f p.2) : G2 × Y), fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free `G`-set functor is left adjoint to `oblv_{Hecke}`. -/
def freeAdj : freeFunctor ⊣ HeckeEigen.oblv βG :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun φ := TypeCat.ofHom fun x => φ.hom ((1 : G2), x)
          invFun f := ⟨TypeCat.ofHom fun (p : G2 × X) => (Y.eigen (Discrete.mk p.1)).hom (f p.2),
            fun V => typeHom_ext fun (p : G2 × X) =>
              (ConcreteCategory.congr_hom (Y.eigen_tensor V (Discrete.mk p.1)) (f p.2)).symm⟩
          left_inv φ := HeckeEigen.Hom.ext (typeHom_ext fun (p : G2 × X) => by
            have h := ConcreteCategory.congr_hom (FC := TypeCat.Fun) (φ.comm (Discrete.mk p.1))
              (((1 : G2), p.2) : G2 × X)
            change (Y.eigen (Discrete.mk p.1)).hom (φ.hom ((1 : G2), p.2)) =
              φ.hom (p.1 * 1, p.2) at h
            change (Y.eigen (Discrete.mk p.1)).hom (φ.hom ((1 : G2), p.2)) = φ.hom p
            rw [h, mul_one])
          right_inv f := typeHom_ext fun x =>
            ConcreteCategory.congr_hom Y.eigen_unit (f x) }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : (HeckeEigen.oblv βG).IsRightAdjoint := ⟨_, ⟨freeAdj⟩⟩

/-- The group `G` of order two as a commutative monoid object of `Type`. -/
abbrev G2alg : CommMon Type := CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of G2)

/-- Two left adjoints of the same functor have isomorphic monads. -/
def toMonadIsoOfLeftAdjoint {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) : adj1.toMonad ≅ adj2.toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight (adj1.leftAdjointUniq adj2) G)
    (fun X => Adjunction.unit_leftAdjointUniq_hom_app adj1 adj2 X)
    (fun X => by
      change G.map (adj1.counit.app (F.obj X)) ≫ G.map ((adj1.leftAdjointUniq adj2).hom.app X) =
        (G.map (F.map (G.map ((adj1.leftAdjointUniq adj2).hom.app X))) ≫
          G.map ((adj1.leftAdjointUniq adj2).hom.app (G.obj (F'.obj X)))) ≫
          G.map (adj2.counit.app (F'.obj X))
      rw [← G.map_comp, ← G.map_comp, ← G.map_comp, Category.assoc,
        (adj1.leftAdjointUniq adj2).hom.naturality_assoc]
      rw [adj2.counit_naturality ((adj1.leftAdjointUniq adj2).hom.app X)]
      rw [Adjunction.leftAdjointUniq_hom_app_counit_assoc])

/-- The monad of `freeAdj` is the action monad of `G2alg` on `Type` (componentwise the
identity of `G2 × X`). -/
def freeAdjMonadIso :
    freeAdj.toMonad ≅ Mon.actionMonad Type (HeckeEigen.eigenAlgebra (𝟭 Type) G2alg).toMon :=
  MonadIso.mk (NatIso.ofComponents (fun X => Iso.refl (G2 × X))
      fun _ => typeHom_ext fun _ => rfl)
    (fun _ => typeHom_ext fun _ => rfl) (fun _ => typeHom_ext fun _ => rfl)

/-- `ModuleCat ℤ` over itself, `N ⊙ₗ - = N ⊗ -` is represented by Mathlib's internal
Hom. -/
def ihomRepresentableBy (N Y : ModuleCat.{0} ℤ) :
    ((actionLeft (ModuleCat.{0} ℤ) N).op ⋙ yoneda.obj Y).RepresentableBy ((ihom N).obj Y) :=
  (ihom.adjunction N).representableBy Y

instance (N Y : ModuleCat.{0} ℤ) :
    ((actionLeft (ModuleCat.{0} ℤ) N).op ⋙ yoneda.obj Y).IsRepresentable :=
  (ihomRepresentableBy N Y).isRepresentable

/-- Every `ℤ`-linear map `ZMod 2 ⊗ X → ℤ` vanishes (torsion to torsion-free). -/
theorem hom_zmodTwo_tensor_eq_zero (X : ModuleCat.{0} ℤ)
    (f : ModuleCat.of ℤ (ZMod 2) ⊗ X ⟶ ModuleCat.of ℤ ℤ) : f = 0 := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a x => ?_
  have key : f.hom (a ⊗ₜ x) + f.hom (a ⊗ₜ x) = 0 := by
    rw [← map_add, ← TensorProduct.add_tmul]
    have ha : a + a = 0 := CharTwo.add_self_eq_zero (R := ZMod 2) a
    rw [ha, TensorProduct.zero_tmul, map_zero]
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact add_self_eq_zero.mp key

/-- The monad of `S₃` acting on `Type` is the writer monad `X ↦ S₃ × X` with multiplication
`(g, (h, x)) ↦ (g h, x)` in this order (`S₃` is not commutative).
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem actionMonad_mu_apply (X : Type) (g h : Equiv.Perm (Fin 3)) (x : X) :
    (Mon.actionMonad Type permMon).μ.app X
        (show permMon.X ⊙ₗ permMon.X ⊙ₗ X from
          ((g, (h, x)) : Equiv.Perm (Fin 3) × (Equiv.Perm (Fin 3) × X))) =
      (show permMon.X ⊙ₗ X from ((g * h, x) : Equiv.Perm (Fin 3) × X)) :=
  rfl

/-- The unit of the `S₃`-action monad on `Type` is `x ↦ (1, x)`.
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem actionMonad_eta_apply (X : Type) (x : X) :
    (Mon.actionMonad Type permMon).η.app X x =
      (show permMon.X ⊙ₗ X from ((1, x) : Equiv.Perm (Fin 3) × X)) :=
  rfl

/-- Degenerate case: the action monad of the unit algebra `Mon.trivial C` is the identity monad,
for any monoidal `C` acting on any `D` (the components are the unitors `λₗ`).
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem nonempty_actionMonad_trivial_iso {C D : Type*} [Category C] [MonoidalCategory C]
    [Category D] [MonoidalLeftAction C D] :
    Nonempty (Mon.actionMonad D (Mon.trivial C) ≅ Monad.id D) :=
  ⟨MonadIso.mk (NatIso.ofComponents (fun n => λₗ[C] n)
      fun f => (actionUnitIso_hom_naturality f).symm)
    (fun n => by
      change ((λₗ[C] n).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ n) ≫ (λₗ[C] n).hom = 𝟙 n
      rw [id_actionHomLeft, Category.comp_id, Iso.inv_hom_id])
    (fun n => by
      change ((αₗ (𝟙_ C) (𝟙_ C) n).inv ≫ (λ_ (𝟙_ C)).hom ⊵ₗ n) ≫ (λₗ[C] n).hom =
        ((𝟙_ C) ⊴ₗ (λₗ[C] n).hom ≫ (λₗ[C] n).hom) ≫ 𝟙 n
      rw [leftUnitor_actionHom, Category.comp_id]
      simp only [Iso.inv_hom_id_assoc]
      exact actionUnitIso_hom_naturality (λₗ[C] n).hom)⟩

/-- `R_{Z,F}` for `Φ = 𝟭` and `R = (ZMod 3, ·)` has three points: it is `R`, not the unit
algebra.
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem card_eigenAlgebra_id : Nat.card (HeckeEigen.eigenAlgebra (𝟭 Type) zmod3Alg).X = 3 :=
  Nat.card_zmod 3

/-- The multiplication of `R_{Z,F}` for `Φ = 𝟭` is that of `R`: `μ(a, b) = a b` in `ZMod 3`.
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem eigenAlgebra_id_mul (a b : ZMod 3) :
    MonObj.mul (X := (HeckeEigen.eigenAlgebra (𝟭 Type) zmod3Alg).X)
        (show (HeckeEigen.eigenAlgebra (𝟭 Type) zmod3Alg).X ⊗
          (HeckeEigen.eigenAlgebra (𝟭 Type) zmod3Alg).X from ((a, b) : ZMod 3 × ZMod 3)) =
      (a * b : ZMod 3) :=
  rfl

/-- Example of the defining claim: for the trivial action of `G` (order two) on `Type` on both
sides, the monad of `ind_{Hecke} ⊣ oblv_{Hecke}` is the action monad of
`R_{Z,F} = eigenAlgebra 𝟭 G` (`G` as a commutative monoid object of `Type`, acting on `Type`).
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
theorem nonempty_heckeMonad_iso_actionMonad :
    Nonempty ((Adjunction.ofIsRightAdjoint (HeckeEigen.oblv βG)).toMonad ≅
      Mon.actionMonad Type (HeckeEigen.eigenAlgebra (𝟭 Type) G2alg).toMon) :=
  ⟨toMonadIsoOfLeftAdjoint _ freeAdj ≪≫ freeAdjMonadIso⟩

/-- Trivial action of `G` (order two) on `Type`: `ind_{Hecke}` of a point is the free `G`-set on
one point, with `|G| = 2` elements.
Catalogue: rt-con-induction-forgetful-adjunction-hecke-eigen-objects. -/
theorem card_ind_obj_punit : Nat.card ((HeckeEigen.ind βG).obj PUnit.{1}).obj = 2 := by
  let e := ((Adjunction.ofIsRightAdjoint (HeckeEigen.oblv βG)).leftAdjointUniq freeAdj).app
    PUnit.{1}
  exact (Nat.card_congr (((HeckeEigen.oblv βG).mapIso e).toEquiv.trans
    ((Equiv.prodPUnit G2).trans Multiplicative.toAdd))).trans (Nat.card_zmod 2)

/-- Degenerate case: trivial action of `G` (order two) on `Type`: `ind_{Hecke}` of the empty type
is empty (a left adjoint preserves the initial object; `G × ∅ = ∅`).
Catalogue: rt-con-induction-forgetful-adjunction-hecke-eigen-objects. -/
theorem isEmpty_ind_obj_pempty : IsEmpty ((HeckeEigen.ind βG).obj PEmpty.{1}).obj := by
  let e := ((Adjunction.ofIsRightAdjoint (HeckeEigen.oblv βG)).leftAdjointUniq freeAdj).app
    PEmpty.{1}
  exact ((HeckeEigen.oblv βG).mapIso e).toEquiv.isEmpty_congr.mpr
    (inferInstanceAs (IsEmpty (G2 × PEmpty.{1})))

/-- Trivial action of `G` (order two) on `Type`: the generator of `G` acts on `ind_{Hecke}(pt)`
without fixed points (it is the regular `G`-set, not a point with the trivial action).
Catalogue: rt-con-induction-forgetful-adjunction-hecke-eigen-objects. -/
theorem ind_obj_punit_eigen_ne (x : ((HeckeEigen.ind βG).obj PUnit.{1}).obj) :
    (((HeckeEigen.ind βG).obj PUnit.{1}).eigen (Discrete.mk (Multiplicative.ofAdd 1))).hom x ≠
      x := by
  intro hx
  let e := ((Adjunction.ofIsRightAdjoint (HeckeEigen.oblv βG)).leftAdjointUniq freeAdj).app
    PUnit.{1}
  have h := ConcreteCategory.congr_hom (e.hom.comm (Discrete.mk (Multiplicative.ofAdd 1))) x
  change (Multiplicative.ofAdd (1 : ZMod 2) * Prod.fst (e.hom.hom x : G2 × PUnit.{1}),
      Prod.snd (e.hom.hom x : G2 × PUnit.{1})) =
    e.hom.hom ((((HeckeEigen.ind βG).obj PUnit.{1}).eigen
      (Discrete.mk (Multiplicative.ofAdd 1))).hom x) at h
  rw [hx] at h
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) * Prod.fst (e.hom.hom x : G2 × PUnit.{1}) =
      1 * Prod.fst (e.hom.hom x : G2 × PUnit.{1}) :=
    (congrArg Prod.fst h).trans (one_mul _).symm
  exact absurd (mul_right_cancel h1) (by decide)

/-- `Hom_ℤ(ZMod 2, ℤ) = 0` (`ModuleCat ℤ` over itself): the internal Hom is not the tensor
product `ZMod 2 ⊗ ℤ = ZMod 2 ≠ 0`.
Catalogue: rt-con-internal-hom-z-z-module-n-y-c. -/
theorem isZero_internalHom_zmodTwo_int :
    Limits.IsZero
      (MonoidalLeftAction.actionRightAdjointObj (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply ((actionLeft (ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ZMod 2))).op ⋙
    yoneda.obj (ModuleCat.of ℤ ℤ)).representableBy.homEquiv.injective
  exact (hom_zmodTwo_tensor_eq_zero _ _).trans (hom_zmodTwo_tensor_eq_zero _ _).symm

/-- Agreement with Mathlib's internal Hom of `ℤ`-modules: `Hom_ℤ(N, Y) ≅ (ihom N).obj Y`.
Catalogue: rt-con-internal-hom-z-z-module-n-y-c. -/
theorem nonempty_internalHom_iso_ihom (N Y : ModuleCat.{0} ℤ) :
    Nonempty (MonoidalLeftAction.actionRightAdjointObj N Y ≅ (ihom N).obj Y) :=
  ⟨((actionLeft (ModuleCat.{0} ℤ) N).op ⋙ yoneda.obj Y).representableBy.uniqueUpToIso
    (ihomRepresentableBy N Y)⟩

/-- `Hom_Z(Z, Y) ≅ Y` for the unit `Z = 𝟙_ A`, for any monoidal `A` acting on `C`.
Catalogue: rt-con-internal-hom-z-z-module-n-y-c. -/
theorem nonempty_internalHom_unit_iso {A C : Type*} [Category A] [MonoidalCategory A]
    [Category C] [MonoidalLeftAction A C] (Y : C)
    [((actionLeft C (𝟙_ A)).op ⋙ yoneda.obj Y).IsRepresentable] :
    Nonempty (MonoidalLeftAction.actionRightAdjointObj (𝟙_ A) Y ≅ Y) :=
  ⟨((actionLeft C (𝟙_ A)).op ⋙ yoneda.obj Y).representableBy.uniqueUpToIso
    { homEquiv {X} := (λₗ[A] X).symm.homCongr (Iso.refl Y)
      homEquiv_comp f g := by
        change (λₗ[A] _).hom ≫ (f ≫ g) ≫ 𝟙 Y = (𝟙_ A) ⊴ₗ f ≫ (λₗ[A] _).hom ≫ g ≫ 𝟙 Y
        simp only [Category.comp_id]
        rw [MonoidalLeftAction.actionUnitIso_hom_naturality_assoc] }⟩

end MonadSanity
