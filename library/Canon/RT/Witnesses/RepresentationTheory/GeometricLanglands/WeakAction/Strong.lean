import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Derived
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Localization.Construction
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Strong.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.Algebra.Homology.Double

universe w v u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.Strong

/-- The base field `𝔽₂`. -/
abbrev K₂ : Type := ZMod 2

/-- The character group `ℤ/2` of `μ₂`. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

/-- `O(μ₂) = 𝔽₂[ℤ/2]`. -/
abbrev A₂ : Type := MonoidAlgebra K₂ G₂

example : HopfAlgebra K₂ A₂ := inferInstance
example : CommRing A₂ := inferInstance

/-- Free `R`-modules `R ⊗ V` (`V` an `𝔽₂`-vector space) with `R`-linear maps, recorded as
`V → R ⊗ W` (the Kleisli presentation, so that base change is strict). -/
structure KCat (R : Type) where
  /-- The underlying vector space `V`. -/
  obj : ModuleCat.{0} K₂

section KCat

variable (R : Type) [CommRing R] [Algebra K₂ R]

/-- The morphisms `V → R ⊗ W` of `KCat R`. -/
abbrev KHom (V W : KCat R) : Type := V.obj →ₗ[K₂] R ⊗[K₂] W.obj

instance : Category.{0} (KCat R) where
  Hom V W := KHom R V W
  id V := TensorProduct.mk K₂ R V.obj 1
  comp f g := ((g : _ →ₗ[K₂] _).liftBaseChange R).restrictScalars K₂ ∘ₗ f
  id_comp f := by ext v; simp
  comp_id f := by
    ext v
    change ((TensorProduct.mk K₂ R _ 1).liftBaseChange R) (f v) = f v
    induction f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  assoc f g h := by
    ext v
    change ((h : _ →ₗ[K₂] _).liftBaseChange R) (((g : _ →ₗ[K₂] _).liftBaseChange R) (f v)) =
      (((h : _ →ₗ[K₂] _).liftBaseChange R).restrictScalars K₂ ∘ₗ g).liftBaseChange R (f v)
    induction f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- A morphism of `KCat R` as a linear map `V → R ⊗ W`. -/
abbrev toL {V W : KCat R} (f : V ⟶ W) : KHom R V W := f

instance : Preadditive (KCat R) where
  homGroup V W := inferInstanceAs (AddCommGroup (KHom R V W))
  add_comp _ _ _ f f' g := LinearMap.comp_add (toL R f) (toL R f') _
  comp_add _ _ _ f g g' := by
    change ((toL R g + toL R g').liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f =
      ((toL R g).liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f +
        ((toL R g').liftBaseChange R).restrictScalars K₂ ∘ₗ toL R f
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply]
    induction toL R f v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

theorem kcat_comp_apply {U V W : KCat R} (f : U ⟶ V) (g : V ⟶ W) (x : U.obj) :
    toL R (f ≫ g) x = (toL R g).liftBaseChange R (toL R f x) := rfl

variable {R} {R' : Type} [CommRing R'] [Algebra K₂ R']

/-- Base change `f^*` along `f : R → R'`, `R ⊗ W ↦ R' ⊗ W`. -/
def kMap (f : R →ₐ[K₂] R') : KCat R ⥤ KCat R' where
  obj V := ⟨V.obj⟩
  map {V W} φ := show KHom R' ⟨V.obj⟩ ⟨W.obj⟩ from f.toLinearMap.rTensor _ ∘ₗ (toL R φ)
  map_id V := LinearMap.ext fun v => by
    change f.toLinearMap.rTensor _ ((1 : R) ⊗ₜ v) = (1 : R') ⊗ₜ v
    simp
  map_comp φ ψ := LinearMap.ext fun v => by
    change f.toLinearMap.rTensor _ ((toL R ψ).liftBaseChange R ((toL R φ) v)) =
      (f.toLinearMap.rTensor _ ∘ₗ (toL R ψ)).liftBaseChange R'
        (f.toLinearMap.rTensor _ ((toL R φ) v))
    induction (toL R φ) v using TensorProduct.induction_on with
    | zero => simp
    | tmul r w =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      induction (toL R ψ) w using TensorProduct.induction_on with
      | zero => simp
      | tmul s u => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]

instance (f : R →ₐ[K₂] R') : (kMap f).Additive where
  map_add {V W} φ ψ := LinearMap.comp_add (toL R φ) (toL R ψ) _

theorem kMap_map_apply (f : R →ₐ[K₂] R') {V W : KCat R} (φ : V ⟶ W) (v : V.obj) :
    toL R' ((kMap f).map φ) v = f.toLinearMap.rTensor _ (toL R φ v) := rfl

end KCat

/-- The strict family `R ↦ KCat R` of free `R`-modules `R ⊗ V` (`QCoh_{Spec R} ⊗ Vect`
on extended modules), `f^*` applying `f` to the `R`-coordinate. -/
def kFamily : CommAlgCat.{0} K₂ ⥤ Cat.{0, 1} where
  obj R := Cat.of (KCat R)
  map f := (kMap f.hom).toCatHom
  map_id R := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ φ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine LinearMap.ext fun v => ?_
    change (LinearMap.rTensor _ (AlgHom.id K₂ R).toLinearMap) (toL R φ v) = toL R φ v
    simp))
  map_comp f g := Cat.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ φ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine LinearMap.ext fun v => ?_
    change LinearMap.rTensor _ (g.hom.comp f.hom).toLinearMap (toL _ φ v) =
      LinearMap.rTensor _ g.hom.toLinearMap (LinearMap.rTensor _ f.hom.toLinearMap (toL _ φ v))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    rfl))

instance : Preadditive (kFamily.obj (pt K₂)) := inferInstanceAs (Preadditive (KCat K₂))

section Trivial

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]

theorem projH_unitSection (R : CommAlgCat.{u} k) :
    projH k A R ≫ unitSection k A R = 𝟙 R := by
  ext r
  change Coalgebra.counit (R := k) (1 : A) • r = r
  rw [Bialgebra.counit_one, one_smul]

theorem projH_multH (R : CommAlgCat.{u} k) :
    projH k A R ≫ projH k A (prodH k A R) = projH k A R ≫ multH k A R := by
  ext r
  change (r ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) =
    (Algebra.TensorProduct.assoc k k k R A A).symm (r ⊗ₜ Coalgebra.comul (R := k) (1 : A))
  simp [Algebra.TensorProduct.one_def]

theorem projH_prodMapH {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    f ≫ projH k A R' = projH k A R ≫ prodMapH k A f := by
  ext r; simp

/-- The trivial weak action `act*_S = p*_S` of `H` on any family. -/
def trivialActionOn (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) : WeakAction k A F where
  act R := tautological k A F R
  baseChange f := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← F.map_comp, ← F.map_comp,
      projH_prodMapH])
  unitIso R := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← F.map_comp, projH_unitSection, F.map_id]; rfl)
  assocIso R := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← F.map_comp, ← F.map_comp,
      projH_multH])
  baseChange_id _ _ := by simp [eqToHom_app]
  baseChange_comp _ _ _ := by simp [eqToHom_app, eqToHom_map]
  unit_natural _ _ := by simp [eqToHom_app, eqToHom_map]
  assoc_natural _ _ := by simp [eqToHom_app, eqToHom_map]
  unit_right _ _ := by simp [eqToHom_app, eqToHom_map]
  unit_left _ _ := by simp [eqToHom_app, eqToHom_map]
  pentagon _ _ := by simp [eqToHom_app, eqToHom_map]

end Trivial

/-- The trivial weak action of `μ₂` on `kFamily`. -/
abbrev trivialAction : WeakAction K₂ A₂ kFamily := trivialActionOn K₂ A₂ kFamily

/-- `C^{w,μ₂}` for the trivial action. -/
abbrev Wμ : Type 1 := trivialAction.WeaklyEquivariant

/-- The coaction `V → O(μ₂) ⊗ V` of a weakly equivariant object (its structure map). -/
abbrev coact (X : Wμ) : X.obj.obj →ₗ[K₂] (K₂ ⊗[K₂] A₂) ⊗[K₂] X.obj.obj := X.iso.hom

/-- `B = O(pt × μ₂ × μ₂)`. -/
abbrev B₂ : Type := (K₂ ⊗[K₂] A₂) ⊗[K₂] A₂

theorem lBC_mk_one {R : Type} [CommRing R] [Algebra K₂ R] (V : Type) [AddCommGroup V]
    [Module K₂ V] (x : R ⊗[K₂] V) : (TensorProduct.mk K₂ R V 1).liftBaseChange R x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r w => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lBC_comp_mk_one {R : Type} [CommRing R] [Algebra K₂ R] {V W : Type} [AddCommGroup V]
    [Module K₂ V] [AddCommGroup W] [Module K₂ W] (P : V →ₗ[K₂] R ⊗[K₂] W) :
    (P.liftBaseChange R).restrictScalars K₂ ∘ₗ TensorProduct.mk K₂ R V 1 = P :=
  LinearMap.ext fun v => by simp

theorem kMap_kMap {R R' R'' : Type} [CommRing R] [Algebra K₂ R] [CommRing R'] [Algebra K₂ R']
    [CommRing R''] [Algebra K₂ R''] (f : R →ₐ[K₂] R') (g : R' →ₐ[K₂] R'') {V W : KCat R}
    (φ : V ⟶ W) : (kMap g).map ((kMap f).map φ) = (kMap (g.comp f)).map φ := by
  refine LinearMap.ext fun v => ?_
  change g.toLinearMap.rTensor _ (f.toLinearMap.rTensor _ (toL R φ v)) =
    (g.comp f).toLinearMap.rTensor _ (toL R φ v)
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl

theorem kFamily_map_map {R R' R'' : CommAlgCat.{0} K₂} (f : R ⟶ R') (g : R' ⟶ R'')
    {V W : kFamily.obj R} (φ : V ⟶ W) :
    (kFamily.map g).toFunctor.map ((kFamily.map f).toFunctor.map φ) =
      (kFamily.map (f ≫ g)).toFunctor.map φ :=
  kMap_kMap f.hom g.hom φ

theorem kFamily_map_congr {R R' : CommAlgCat.{0} K₂} {f g : R ⟶ R'} (h : f = g)
    {V W : kFamily.obj R} (φ : V ⟶ W) :
    (kFamily.map f).toFunctor.map φ = (kFamily.map g).toFunctor.map φ := by
  subst h; rfl

theorem kFamily_map_id' {R R' : CommAlgCat.{0} K₂} (f : R ⟶ R') (V : KCat R) :
    (kFamily.map f).toFunctor.map (𝟙 V) = 𝟙 ((kFamily.map f).toFunctor.obj V) :=
  (kMap f.hom).map_id V

theorem kFamily_map_eq_id {R : CommAlgCat.{0} K₂} {f : R ⟶ R} (h : f = 𝟙 R)
    {V W : kFamily.obj R} (φ : V ⟶ W) : (kFamily.map f).toFunctor.map φ = φ := by
  subst h
  refine LinearMap.ext fun v => ?_
  change LinearMap.rTensor _ (AlgHom.id K₂ R).toLinearMap (toL R φ v) = toL R φ v
  simp

/-- The trivial weak action of `μ₂` on `kFamily`, all constraints identities. -/
noncomputable def trivAct : WeakAction K₂ A₂ kFamily where
  act R := tautological K₂ A₂ kFamily R
  baseChange f :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_congr (projH_prodMapH K₂ A₂ f) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_congr (projH_prodMapH K₂ A₂ f) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  unitIso R :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map, Functor.id_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_eq_id (projH_unitSection K₂ A₂ R) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map, Functor.id_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_eq_id (projH_unitSection K₂ A₂ R) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  assocIso R :=
    { hom := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact kFamily_map_congr (projH_multH K₂ A₂ R) φ)
      inv := NatTrans.mk (fun _ => 𝟙 _) (fun _ _ φ => by
            simp only [Functor.comp_map, kFamily_map_map]
            erw [Category.comp_id, Category.id_comp]
            exact (kFamily_map_congr (projH_multH K₂ A₂ R) φ).symm)
      hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
      inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) }
  baseChange_id _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  baseChange_comp _ _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_natural _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  assoc_natural _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_right _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  unit_left _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
  pentagon _ _ := by
    dsimp only
    repeat erw [kFamily_map_id']
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    try first | rfl | exact (eqToHom_refl _ _).symm | exact eqToHom_refl _ _
abbrev TT : Type := prodH K₂ A₂ (pt K₂)
abbrev BB : Type := prodH K₂ A₂ (prodH K₂ A₂ (pt K₂))
/-- `C^{w,μ₂}`. -/
abbrev Wt : Type 1 := trivAct.WeaklyEquivariant
/-- The coaction. -/
abbrev co (X : Wt) : X.obj.obj →ₗ[K₂] TT ⊗[K₂] X.obj.obj := X.iso.hom
abbrev coi (X : Wt) : X.obj.obj →ₗ[K₂] TT ⊗[K₂] X.obj.obj := X.iso.inv

theorem cocycle_apply (X : Wt) (v : X.obj.obj) :
    (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (co X v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ co X).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (co X v)) := by
  have h := LinearMap.congr_fun X.cocycle v
  change (((TensorProduct.mk K₂ BB X.obj.obj 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
      ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ co X)).liftBaseChange BB
      ((1 : BB) ⊗ₜ v) =
    ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
      co X).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        TensorProduct.mk K₂ BB X.obj.obj 1).liftBaseChange BB
      ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (co X v)) at h
  rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul] at h
  simpa [lBC_mk_one] using h

theorem hom_inv_apply (X : Wt) (v : X.obj.obj) :
    (coi X).liftBaseChange TT (co X v) = 1 ⊗ₜ v :=
  LinearMap.congr_fun X.iso.hom_inv_id v

theorem inv_hom_apply (X : Wt) (v : X.obj.obj) :
    (co X).liftBaseChange TT (coi X v) = 1 ⊗ₜ v :=
  LinearMap.congr_fun X.iso.inv_hom_id v

theorem hom_comm_apply {X Y : Wt} (f : X ⟶ Y) (v : X.obj.obj) :
    (co Y).liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (toL _ f.hom v)) =
    ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ toL _ f.hom).liftBaseChange TT (co X v) :=
  LinearMap.congr_fun f.comm v

instance : Fintype G₂ := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq G₂ := inferInstanceAs (DecidableEq (ZMod 2))

/-- The basis vector `1 ⊗ [h]` of `O(pt × μ₂)`. -/
abbrev eb (h : G₂) : TT := (1 : K₂) ⊗ₜ MonoidAlgebra.single h (1 : K₂)

/-- The coefficient functional of `O(pt × μ₂)` at `h`. -/
def ev (h : G₂) : TT →ₗ[K₂] K₂ :=
  Finsupp.lapply h ∘ₗ (MonoidAlgebra.coeffLinearEquiv K₂).toLinearMap ∘ₗ
    (TensorProduct.lid K₂ A₂).toLinearMap

theorem ev_tmul (h : G₂) (c : K₂) (a : A₂) : ev h (c ⊗ₜ a) = c * a.coeff h := by
  simp [ev]

theorem ev_eb (h h' : G₂) : ev h (eb h') = if h' = h then 1 else 0 := by
  rw [ev_tmul, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem a_expand (a : A₂) : a = ∑ h, a.coeff h • MonoidAlgebra.single h (1 : K₂) := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

theorem tt_expand (t : TT) : t = ∑ h, ev h t • eb h := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hs ht
  | tmul c a =>
    simp only [ev_tmul, eb]
    change (c : K₂) ⊗ₜ[K₂] (a : A₂) = ∑ h : G₂, ((c : K₂) * a.coeff h) •
      ((1 : K₂) ⊗ₜ[K₂] MonoidAlgebra.single h (1 : K₂))
    calc (c : K₂) ⊗ₜ[K₂] (a : A₂) = (1 : K₂) ⊗ₜ[K₂] ((c : K₂) • a) := by
          rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      _ = (1 : K₂) ⊗ₜ[K₂] ∑ h : G₂, ((c : K₂) * a.coeff h) • MonoidAlgebra.single h (1 : K₂) := by
          conv_lhs => rw [a_expand a]
          rw [Finset.smul_sum]; simp only [smul_smul]
      _ = _ := by rw [TensorProduct.tmul_sum]; simp only [TensorProduct.tmul_smul]

variable (V : Type) [AddCommGroup V] [Module K₂ V]

/-- The coefficient of `[h]` in `O(pt × μ₂) ⊗ V`. -/
def cf (h : G₂) : TT ⊗[K₂] V →ₗ[K₂] V := TensorProduct.lid K₂ V ∘ₗ (ev h).rTensor V

theorem cf_tmul (h : G₂) (t : TT) (v : V) : cf V h (t ⊗ₜ v) = ev h t • v := by
  simp [cf]

theorem expand (x : TT ⊗[K₂] V) : x = ∑ h, eb h ⊗ₜ cf V h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | tmul t v =>
    simp only [cf_tmul]
    conv_lhs => rw [tt_expand t]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun h _ => (TensorProduct.smul_tmul _ _ _)

theorem multH_eb (h : G₂) :
    (multH K₂ A₂ (pt K₂)).hom (eb h) = (eb h ⊗ₜ MonoidAlgebra.single h (1 : K₂) : BB) := by
  simp [multH, eb, MonoidAlgebra.comul_single]

theorem projH_eb (h : G₂) :
    (projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom (eb h) = (eb h ⊗ₜ (1 : A₂) : BB) := by
  simp [eb]

theorem prodMapH_eb (h : G₂) :
    (prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom (eb h) =
      ((1 : TT) ⊗ₜ MonoidAlgebra.single h (1 : K₂) : BB) := by
  simp [eb, prodMapH]
  rfl

/-- The coefficient functional of `O(pt × μ₂ × μ₂)` at `(a, b)`. -/
def evB (a b : G₂) : BB →ₗ[K₂] K₂ :=
  TensorProduct.lift ((LinearMap.mul K₂ K₂).compl₁₂ (ev a)
    (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv K₂).toLinearMap))

theorem evB_tmul (a b : G₂) (t : TT) (x : A₂) : evB a b (t ⊗ₜ x : BB) = ev a t * x.coeff b := by
  simp [evB]

/-- The coefficient of `[a] ⊗ [b]` in `O(pt × μ₂ × μ₂) ⊗ V`. -/
def cfB (a b : G₂) : BB ⊗[K₂] V →ₗ[K₂] V := TensorProduct.lid K₂ V ∘ₗ (evB a b).rTensor V

theorem cfB_tmul (a b : G₂) (t : TT) (x : A₂) (w : V) :
    cfB V a b ((t ⊗ₜ x : BB) ⊗ₜ w) = (ev a t * x.coeff b) • w := by
  simp only [cfB, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact congrArg (· • w) (evB_tmul a b t x)

theorem E_mul (h h' : G₂) :
    ((eb h ⊗ₜ (1 : A₂) : BB) * ((1 : TT) ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB)) =
      (eb h ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem cfB_E (a b h h' : G₂) (w : V) :
    cfB V a b ((eb h ⊗ₜ MonoidAlgebra.single h' (1 : K₂) : BB) ⊗ₜ w) =
      if h = a ∧ h' = b then w else 0 := by
  rw [cfB_tmul, ev_eb, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h1 : h = a <;> by_cases h2 : h' = b <;> simp [h1, h2]

section Gen

variable {V : Type} [AddCommGroup V] [Module K₂ V] (φ : V →ₗ[K₂] TT ⊗[K₂] V)

/-- The weight projectors `P_h = (ev_h ⊗ id) ∘ φ` of a coaction `φ`. -/
def Pφ (h : G₂) : V →ₗ[K₂] V := cf V h ∘ₗ φ

theorem φ_expand (v : V) : φ v = ∑ h, eb h ⊗ₜ Pφ φ h v := expand V (φ v)

theorem Pφ_Pφ (hφ : ∀ v, (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φ v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φ).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φ v)))
    (a b : G₂) (v : V) : Pφ φ b (Pφ φ a v) = if a = b then Pφ φ a v else 0 := by
  have h := congrArg (cfB V a b) (hφ v)
  rw [φ_expand φ v] at h
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, multH_eb, projH_eb,
    LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, φ_expand φ (Pφ φ _ v),
    prodMapH_eb, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul] at h
  have h2 : (∑ x, cfB V a b ((eb x ⊗ₜ MonoidAlgebra.single x (1 : K₂) : BB) ⊗ₜ Pφ φ x v)) =
      ∑ x, ∑ x₁, cfB V a b (((eb x ⊗ₜ (1 : A₂) : BB) *
        ((1 : TT) ⊗ₜ MonoidAlgebra.single x₁ (1 : K₂) : BB)) ⊗ₜ Pφ φ x₁ (Pφ φ x v)) := h
  have h3 : ∀ x x₁, cfB V a b (((eb x ⊗ₜ (1 : A₂) : BB) *
      ((1 : TT) ⊗ₜ MonoidAlgebra.single x₁ (1 : K₂) : BB)) ⊗ₜ Pφ φ x₁ (Pφ φ x v)) =
      if x = a ∧ x₁ = b then Pφ φ x₁ (Pφ φ x v) else 0 := fun x x₁ => by rw [E_mul, cfB_E]
  rw [Finset.sum_congr rfl fun x _ => cfB_E V a b x x (Pφ φ x v),
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => h3 x x₁] at h2
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)] at h2
  simp only [if_pos rfl, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact h2.symm

theorem one_TT : (1 : TT) = eb 1 := rfl

theorem Pφ_sum (hφ : ∀ v, (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φ v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φ).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φ v)))
    (ψ : V →ₗ[K₂] TT ⊗[K₂] V) (hinv : ∀ v, ψ.liftBaseChange TT (φ v) = 1 ⊗ₜ v) (v : V) :
    ∑ h, Pφ φ h v = v := by
  have hS : φ (∑ h, Pφ φ h v) = φ v := by
    rw [φ_expand φ (∑ h, Pφ φ h v), φ_expand φ v]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    simp only [Pφ_Pφ φ hφ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h1 := hinv (∑ h, Pφ φ h v)
  rw [hS, hinv v] at h1
  have h2 := congrArg (cf V 1) h1
  rw [cf_tmul, cf_tmul, one_TT, ev_eb, if_pos rfl, one_smul, one_smul] at h2
  exact h2.symm

end Gen

theorem lid_expand {W : Type} [AddCommGroup W] [Module K₂ W] (x : K₂ ⊗[K₂] W) :
    x = (1 : K₂) ⊗ₜ TensorProduct.lid K₂ W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w => simp [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, ← hx, ← hy]

theorem Pφ_comm {V W : Type} [AddCommGroup V] [Module K₂ V] [AddCommGroup W] [Module K₂ W]
    (φ : V →ₗ[K₂] TT ⊗[K₂] V) (φ' : W →ₗ[K₂] TT ⊗[K₂] W) (f : V →ₗ[K₂] K₂ ⊗[K₂] W)
    (hf : ∀ v, φ'.liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ (f v)) =
      ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ f).liftBaseChange TT (φ v))
    (b : G₂) (v : V) :
    Pφ φ' b (TensorProduct.lid K₂ W (f v)) = TensorProduct.lid K₂ W (f (Pφ φ b v)) := by
  have hp : ∀ w : W, (projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor W ((1 : K₂) ⊗ₜ w) =
      (1 : TT) ⊗ₜ w := fun w => by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  have h := hf v
  rw [lid_expand (f v), hp, LinearMap.liftBaseChange_tmul, one_smul, φ_expand φ v, map_sum] at h
  simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply] at h
  have h' : φ' (TensorProduct.lid K₂ W (f v)) =
      ∑ h, eb h ⊗ₜ TensorProduct.lid K₂ W (f (Pφ φ h v)) := by
    rw [h]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [lid_expand (f _), hp, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp
  have h2 := congrArg (cf W b) h'
  rw [map_sum] at h2
  simp only [cf_tmul, ev_eb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h2
  exact h2

/-- The weight projectors of `X ∈ C^{w,μ₂}`. -/
abbrev P (X : Wt) (h : G₂) : X.obj.obj →ₗ[K₂] X.obj.obj := Pφ (co X) h

theorem P_P (X : Wt) (a b : G₂) (v : X.obj.obj) :
    P X b (P X a v) = if a = b then P X a v else 0 :=
  Pφ_Pφ (co X) (cocycle_apply X) a b v

theorem P_sum (X : Wt) (v : X.obj.obj) : ∑ h, P X h v = v :=
  Pφ_sum (co X) (cocycle_apply X) (coi X) (hom_inv_apply X) v

/-- The underlying `𝔽₂`-linear map of a morphism of `C^{w,μ₂}`. -/
def homK {X Y : Wt} (f : X ⟶ Y) : X.obj.obj →ₗ[K₂] Y.obj.obj :=
  (TensorProduct.lid K₂ _).toLinearMap ∘ₗ toL _ f.hom

theorem P_homK {X Y : Wt} (f : X ⟶ Y) (h : G₂) (v : X.obj.obj) :
    P Y h (homK f v) = homK f (P X h v) :=
  Pφ_comm (co X) (co Y) (toL _ f.hom) (hom_comm_apply f) h v

theorem comm_of_apply {X Y : Wt} (f : X.obj ⟶ Y.obj)
    (hf : ∀ v, (co Y).liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _
      (toL _ f v)) = ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ toL _ f).liftBaseChange TT
        (co X v)) :
    (trivAct.act (pt K₂)).map f ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological K₂ A₂ kFamily (pt K₂)).map f :=
  LinearMap.ext hf

/-- The ring `𝔽₂^{ℤ/2}` of functions on the character group. -/
abbrev R₂ : Type := G₂ → K₂

section GenMod

variable {V : Type} [AddCommGroup V] [Module K₂ V] (P : G₂ → V →ₗ[K₂] V)

theorem gm_mul (hPP : ∀ a b v, P b (P a v) = if a = b then P a v else 0) (r s : R₂) (v : V) :
    (∑ h, (r * s) h • P h v) = ∑ h, r h • P h (∑ h', s h' • P h' v) := by
  simp only [map_sum, map_smul, hPP, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.mul_apply, mul_smul]

theorem gm_add (r : R₂) (v w : V) :
    (∑ h, r h • P h (v + w)) = (∑ h, r h • P h v) + ∑ h, r h • P h w := by
  simp [Finset.sum_add_distrib]

end GenMod

/-- The underlying type of `X`, as a module over `𝔽₂^{ℤ/2}`. -/
def Carrier (X : Wt) : Type := X.obj.obj

instance (X : Wt) : AddCommGroup (Carrier X) := inferInstanceAs (AddCommGroup X.obj.obj)

instance (X : Wt) : Module R₂ (Carrier X) where
  smul r v := (∑ h, r h • P X h v : X.obj.obj)
  one_smul v := by
    change (∑ h, (1 : R₂) h • P X h v : X.obj.obj) = v
    simp only [Pi.one_apply, one_smul]
    exact P_sum X v
  mul_smul r s v := by
    change (∑ h, (r * s) h • P X h v : X.obj.obj) =
      ∑ h, r h • P X h (∑ h', s h' • P X h' v : X.obj.obj)
    exact gm_mul (P X) (P_P X) r s v
  smul_zero r := by
    change (∑ h, r h • P X h 0 : X.obj.obj) = 0
    simp
  smul_add r v w := by
    change (∑ h, r h • P X h (v + w : X.obj.obj) : X.obj.obj) =
      (∑ h, r h • P X h v : X.obj.obj) + ∑ h, r h • P X h w
    exact gm_add (P X) r v w
  add_smul r s v := by
    change (∑ h, (r + s) h • P X h v : X.obj.obj) =
      (∑ h, r h • P X h v : X.obj.obj) + ∑ h, s h • P X h v
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul v := by
    change (∑ h, (0 : R₂) h • P X h v : X.obj.obj) = 0
    simp

theorem smul_def (X : Wt) (r : R₂) (v : Carrier X) :
    r • v = (∑ h, r h • P X h v : X.obj.obj) := rfl

theorem const_smul (X : Wt) (c : K₂) (v : X.obj.obj) :
    ((fun _ => c) : R₂) • (show Carrier X from v) = (c • v : X.obj.obj) := by
  rw [smul_def, ← Finset.smul_sum]
  exact congrArg (c • ·) (P_sum X v)

theorem single_smul (X : Wt) (h : G₂) (v : Carrier X) :
    (Pi.single h 1 : R₂) • v = P X h v := by
  rw [smul_def]
  simp [Pi.single_apply]
  rfl

/-- A morphism of `C^{w,μ₂}` as an `𝔽₂^{ℤ/2}`-linear map. -/
def homLin {X Y : Wt} (f : X ⟶ Y) : Carrier X →ₗ[R₂] Carrier Y where
  toFun := homK f
  map_add' := map_add (homK f)
  map_smul' r v := by
    change homK f (∑ h, r h • P X h v) = (∑ h, r h • P Y h (homK f v) : Y.obj.obj)
    rw [map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [map_smul]; exact congrArg _ (P_homK f h v).symm

theorem homK_id (X : Wt) (v : X.obj.obj) : homK (𝟙 X) v = v := by
  change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ v) = v
  simp

theorem homK_comp {X Y Z : Wt} (f : X ⟶ Y) (g : Y ⟶ Z) (v : X.obj.obj) :
    homK (f ≫ g) v = homK g (homK f v) := by
  change TensorProduct.lid K₂ _ ((toL _ g.hom).liftBaseChange _ (toL _ f.hom v)) = _
  rw [lid_expand (toL _ f.hom v), LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- `C^{w,μ₂} → Mod(𝔽₂^{ℤ/2})`, the weight decomposition. -/
def Φ : Wt ⥤ ModuleCat.{0} R₂ where
  obj X := ModuleCat.of R₂ (Carrier X)
  map f := ModuleCat.ofHom (homLin f)
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun v => homK_id X v)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v => homK_comp f g v)

theorem toL_eq {X Y : Wt} (f : X ⟶ Y) (v : X.obj.obj) : toL _ f.hom v = (1 : K₂) ⊗ₜ homK f v :=
  lid_expand _

instance : Φ.Faithful where
  map_injective {X Y} f g hfg := by
    refine WeakAction.WeaklyEquivariant.Hom.ext (LinearMap.ext fun v => ?_)
    have := congrArg (fun u => u.hom v) hfg
    change toL _ f.hom v = toL _ g.hom v
    rw [toL_eq, toL_eq]
    exact congrArg _ this

/-- An `𝔽₂^{ℤ/2}`-linear map is `𝔽₂`-linear. -/
def linK {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) : X.obj.obj →ₗ[K₂] Y.obj.obj where
  toFun := g
  map_add' := g.map_add
  map_smul' c v := by
    change g (c • v : X.obj.obj) = (c • (show Y.obj.obj from g v) : Y.obj.obj)
    rw [← const_smul, ← const_smul, map_smul]

theorem comm_gen {V W : Type} [AddCommGroup V] [Module K₂ V] [AddCommGroup W] [Module K₂ W]
    (φ : V →ₗ[K₂] TT ⊗[K₂] V) (φ' : W →ₗ[K₂] TT ⊗[K₂] W) (F : V →ₗ[K₂] W)
    (hF : ∀ h v, Pφ φ' h (F v) = F (Pφ φ h v)) (v : V) :
    φ'.liftBaseChange TT ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _
      ((TensorProduct.mk K₂ K₂ W 1 ∘ₗ F) v)) =
      ((projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ
        (TensorProduct.mk K₂ K₂ W 1 ∘ₗ F)).liftBaseChange TT (φ v) := by
  have hp : ∀ w : W, (projH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor W ((1 : K₂) ⊗ₜ w) =
      (1 : TT) ⊗ₜ w := fun w => by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [hp, LinearMap.liftBaseChange_tmul, one_smul, φ_expand φ v, map_sum, φ_expand φ']
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, hp, TensorProduct.smul_tmul', smul_eq_mul, mul_one, hF]

/-- The Kleisli morphism of an `𝔽₂^{ℤ/2}`-linear map. -/
def kleisliOf {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) : X.obj ⟶ Y.obj :=
  (TensorProduct.mk K₂ K₂ _ 1 ∘ₗ linK g : X.obj.obj →ₗ[K₂] K₂ ⊗[K₂] Y.obj.obj)

theorem P_lin {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) (h : G₂) (v : X.obj.obj) :
    P Y h (linK g v) = linK g (P X h v) :=
  (single_smul Y h (g v)).symm.trans
    ((map_smul g (Pi.single h 1 : R₂) (show Carrier X from v)).symm.trans
      (congrArg g (single_smul X h v)))

theorem kleisliOf_comm {X Y : Wt} (g : Carrier X →ₗ[R₂] Carrier Y) :
    (trivAct.act (pt K₂)).map (kleisliOf g) ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological K₂ A₂ kFamily (pt K₂)).map (kleisliOf g) :=
  comm_of_apply _ (comm_gen (co X) (co Y) (linK g) (P_lin g))

instance : Φ.Full where
  map_surjective {X Y} g := ⟨⟨kleisliOf g.hom, kleisliOf_comm g.hom⟩,
    ModuleCat.hom_ext (LinearMap.ext fun v => by
      change TensorProduct.lid K₂ _ ((1 : K₂) ⊗ₜ (show Y.obj.obj from g.hom v)) = g.hom v
      exact (TensorProduct.lid_tmul _ _).trans (one_smul _ _))⟩

theorem sq_G₂ : ∀ h : G₂, h * h = 1 := by decide

theorem eb_mul (h h' : G₂) : eb h * eb h' = eb (h * h') := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.single_mul_single, mul_one]

section GenQ

variable {V : Type} [AddCommGroup V] [Module K₂ V] (Q : G₂ → V →ₗ[K₂] V)

/-- The coaction `v ↦ Σ_h [h] ⊗ Q_h v` of a family of weight projectors. -/
def φQ : V →ₗ[K₂] TT ⊗[K₂] V := ∑ h, TensorProduct.mk K₂ TT V (eb h) ∘ₗ Q h

theorem φQ_apply (v : V) : φQ Q v = ∑ h, eb h ⊗ₜ Q h v := by
  simp [φQ, LinearMap.sum_apply]

variable (hQQ : ∀ a b v, Q b (Q a v) = if a = b then Q a v else 0)
include hQQ

theorem Pφ_φQ (h : G₂) (v : V) : Pφ (φQ Q) h v = Q h v := by
  change cf V h (φQ Q v) = _
  rw [φQ_apply, map_sum]
  simp only [cf_tmul, ev_eb, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem φQ_inv (hsum : ∀ v, ∑ h, Q h v = v) (v : V) :
    (φQ Q).liftBaseChange TT (φQ Q v) = 1 ⊗ₜ v := by
  rw [φQ_apply, map_sum]
  simp only [LinearMap.liftBaseChange_tmul, φQ_apply, Finset.smul_sum, TensorProduct.smul_tmul',
    smul_eq_mul, eb_mul, hQQ, TensorProduct.tmul_ite, TensorProduct.tmul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, sq_G₂]
  rw [← TensorProduct.tmul_sum, hsum, one_TT]

theorem φQ_cocycle (v : V) : (multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor V (φQ Q v) =
      ((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V ∘ₗ φQ Q).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor V (φQ Q v)) := by
  rw [φQ_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, multH_eb, projH_eb,
    LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, φQ_apply, prodMapH_eb, Finset.smul_sum,
    TensorProduct.smul_tmul', smul_eq_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single h (fun h' _ hh' => by
    rw [hQQ, if_neg (Ne.symm hh'), TensorProduct.tmul_zero]) (by simp), hQQ, if_pos rfl]
  exact (congrArg (· ⊗ₜ[K₂] Q h v) (E_mul h h)).symm

end GenQ

variable (M : ModuleCat.{0} R₂)

/-- `M` as an `𝔽₂`-vector space. -/
abbrev MK : ModuleCat.{0} K₂ := (ModuleCat.restrictScalars (algebraMap K₂ R₂)).obj M

/-- The weight projectors `m ↦ δ_h m` of an `𝔽₂^{ℤ/2}`-module. -/
def QM (h : G₂) : MK M →ₗ[K₂] MK M where
  toFun m := (show M from (Pi.single h 1 : R₂) • (show M from m))
  map_add' _ _ := smul_add _ _ _
  map_smul' c m := by
    simp only [RingHom.id_apply, ModuleCat.restrictScalars.smul_def]
    change (Pi.single h 1 : R₂) • (algebraMap K₂ R₂ c • (show M from m)) =
      algebraMap K₂ R₂ c • ((Pi.single h 1 : R₂) • (show M from m))
    rw [smul_smul, smul_smul, mul_comm]

theorem QM_QM (a b : G₂) (m : MK M) : QM M b (QM M a m) = if a = b then QM M a m else 0 := by
  change (Pi.single b 1 : R₂) • (Pi.single a 1 : R₂) • (show M from m) = _
  rw [smul_smul]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, ← Pi.single_mul, mul_one]; rfl
  · rw [if_neg hab, ← Pi.single_mul_left, Pi.single_apply, if_neg (Ne.symm hab), mul_zero,
      Pi.single_zero, zero_smul]
    rfl

theorem QM_sum (m : MK M) : ∑ h, QM M h m = m := by
  change ∑ h, (Pi.single h 1 : R₂) • (show M from m) = m
  rw [← Finset.sum_smul, Finset.univ_sum_single (fun _ => (1 : K₂))]
  exact one_smul _ _

/-- The weakly `μ₂`-equivariant object of an `𝔽₂^{ℤ/2}`-module. -/
def objM : Wt where
  obj := ⟨MK M⟩
  iso :=
    { hom := φQ (QM M)
      inv := φQ (QM M)
      hom_inv_id := LinearMap.ext fun m => φQ_inv (QM M) (QM_QM M) (QM_sum M) m
      inv_hom_id := LinearMap.ext fun m => φQ_inv (QM M) (QM_QM M) (QM_sum M) m }
  cocycle := LinearMap.ext fun (v : MK M) => by
    change (((TensorProduct.mk K₂ BB (MK M) 1).liftBaseChange BB).restrictScalars K₂ ∘ₗ
        ((multH K₂ A₂ (pt K₂)).hom.toLinearMap.rTensor _ ∘ₗ φQ (QM M))).liftBaseChange BB
        ((1 : BB) ⊗ₜ v) =
      ((((prodMapH K₂ A₂ (projH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ ∘ₗ
        φQ (QM M)).liftBaseChange BB).restrictScalars K₂ ∘ₗ
          TensorProduct.mk K₂ BB (MK M) 1).liftBaseChange BB
        ((projH K₂ A₂ (prodH K₂ A₂ (pt K₂))).hom.toLinearMap.rTensor _ (φQ (QM M) v))
    rw [lBC_comp_mk_one, LinearMap.liftBaseChange_tmul, one_smul]
    simpa [lBC_mk_one] using φQ_cocycle (QM M) (QM_QM M) v

theorem P_objM (h : G₂) (m : MK M) : P (objM M) h m = QM M h m :=
  Pφ_φQ (QM M) (QM_QM M) h m

/-- `Φ (objM M) ≅ M`. -/
def objMIso : Φ.obj (objM M) ≅ M :=
  LinearEquiv.toModuleIso
    { toFun := fun m => (show M from m)
      invFun := fun m => (show Carrier (objM M) from m)
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => by
        rw [smul_def]
        refine (Finset.sum_congr rfl fun h _ => congrArg (r h • ·) (P_objM M h m)).trans ?_
        change (∑ h, algebraMap K₂ R₂ (r h) • (Pi.single h 1 : R₂) • (show M from m)) = _
        rw [← Finset.sum_congr rfl fun h _ => (smul_smul _ _ _).symm, ← Finset.sum_smul]
        congr 1
        funext x
        simp [Finset.sum_apply, Pi.single_apply]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Φ.EssSurj where
  mem_essImage M := ⟨objM M, ⟨objMIso M⟩⟩

instance : Preadditive (kFamily.obj (prodH K₂ A₂ (pt K₂))) :=
  inferInstanceAs (Preadditive (KCat (prodH K₂ A₂ (pt K₂))))

instance : (trivAct.act (pt K₂)).Additive :=
  inferInstanceAs (kMap (projH K₂ A₂ (pt K₂)).hom).Additive

instance : (tautological K₂ A₂ kFamily (pt K₂)).Additive :=
  inferInstanceAs (kMap (projH K₂ A₂ (pt K₂)).hom).Additive

section Hom

variable {X Y : Wt}

instance : Zero (X ⟶ Y) := ⟨⟨0, by
  rw [Functor.map_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]⟩⟩

instance : Add (X ⟶ Y) := ⟨fun f g => ⟨f.hom + g.hom, by
  rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, f.comm,
    g.comm]⟩⟩

instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, by
  rw [Functor.map_neg, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, f.comm]⟩⟩

instance : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.hom - g.hom, by
  rw [Functor.map_sub, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, f.comm,
    g.comm]⟩⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, by
  rw [Functor.map_nsmul, Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    f.comm]⟩⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨n • f.hom, by
  rw [Functor.map_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    f.comm]⟩⟩

end Hom

instance : Preadditive Wt where
  homGroup X Y := Function.Injective.addCommGroup (fun f : X ⟶ Y => f.hom)
    (fun _ _ h => WeakAction.WeaklyEquivariant.Hom.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f f' g :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : Φ.IsEquivalence where

instance : HasFiniteProducts Wt :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence Φ⟩

instance : Abelian Wt := abelianOfEquivalence Φ

instance : trivAct.forget.Additive where
  map_add := rfl

/-- The non-trivial character `g ∈ ℤ/2`. -/
abbrev gen : G₂ := Multiplicative.ofAdd 1

/-- `a♯_X`, the action of the generator of `Lie(μ₂)`: the odd-weight projector `P_g`,
read through `C^{w,μ₂} ≌ Mod(𝔽₂^{ℤ/2})` as multiplication by `δ_g`. -/
def obstr : 𝟭 Wt ⟶ 𝟭 Wt where
  app X := Φ.preimage ((Pi.single gen 1 : R₂) • 𝟙 (Φ.obj X))
  naturality X Y f := Φ.map_injective (by
    simp only [Functor.id_map, Functor.map_comp, Functor.map_preimage, Linear.smul_comp,
      Linear.comp_smul]
    erw [Category.comp_id]
    try rfl)

/-- The trivial character `𝔽₂` as an `𝔽₂^{ℤ/2}`-module (evaluation at `1`). -/
def Triv : Type := K₂

instance : AddCommGroup Triv := inferInstanceAs (AddCommGroup K₂)

instance : Module R₂ Triv := Module.compHom K₂ (Pi.evalRingHom (fun _ : G₂ => K₂) 1)

/-- The trivial representation of `μ₂` (weight `0`), as an object of `C^{w,μ₂}`. -/
abbrev trivRep : Wt := objM (ModuleCat.of R₂ Triv)

section Koszul

open CochainComplex.HomComplex

/-- The sign character `𝔽₂` of `μ₂` (weight `1`) as an `𝔽₂^{ℤ/2}`-module. -/
def Sgn : Type := K₂

instance : AddCommGroup Sgn := inferInstanceAs (AddCommGroup K₂)

instance : Module R₂ Sgn := Module.compHom K₂ (Pi.evalRingHom (fun _ : G₂ => K₂) gen)

/-- The sign representation of `μ₂` (weight `1`), as an object of `C^{w,μ₂}`. -/
abbrev sgnRep : Wt := objM (ModuleCat.of R₂ Sgn)

/-- `a♯` is the identity on the sign representation (weight `1`). -/
theorem obstr_sgnRep : obstr.app sgnRep = 𝟙 _ := Φ.map_injective (by
  erw [CategoryTheory.Functor.map_id]
  show Φ.map (Φ.preimage ((Pi.single gen 1 : R₂) • 𝟙 (Φ.obj sgnRep))) = _
  rw [Functor.map_preimage]
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  change (Pi.single gen 1 : R₂) • (show Carrier sgnRep from m) = m
  refine (single_smul sgnRep gen m).trans ((P_objM (ModuleCat.of R₂ Sgn) gen m).trans ?_)
  change (Pi.single gen 1 : R₂) gen • (show K₂ from m) = m
  rw [Pi.single_eq_same, one_smul])

/-- `a♯` is the identity on any object isomorphic to `sgn`. -/
theorem obstr_of_iso {Y : Wt} (e : Y ≅ sgnRep) : obstr.app Y = 𝟙 _ := by
  have h : e.hom = obstr.app Y ≫ e.hom := by
    have n : e.hom ≫ obstr.app sgnRep = obstr.app Y ≫ e.hom := obstr.naturality e.hom
    rw [← n, obstr_sgnRep]
    exact (Category.comp_id _).symm
  rw [← cancel_mono e.hom, ← h]
  exact (Category.id_comp _).symm

/-- `-1 → 0` in `ComplexShape.up ℤ`. -/
theorem rel_m1_0 : (ComplexShape.up ℤ).Rel (-1) 0 := by simp

/-- The complex `sgn → sgn` (identity) in degrees `-1, 0`. -/
abbrev koszulX : CochainComplex Wt ℤ := HomologicalComplex.double (𝟙 sgnRep) rel_m1_0

/-- `X⁻¹ ≅ sgn`. -/
abbrev e₀ : koszulX.X (-1) ≅ sgnRep := HomologicalComplex.doubleXIso₀ _ _

/-- `X⁰ ≅ sgn`. -/
abbrev e₁ : koszulX.X 0 ≅ sgnRep := HomologicalComplex.doubleXIso₁ _ _ (by decide)

/-- The differential of `koszulX` is the identity of `sgn`. -/
theorem koszul_d : koszulX.d (-1) 0 = e₀.hom ≫ e₁.inv := by
  rw [HomologicalComplex.double_d, Category.id_comp]

/-- `i♯ : X⁰ → X⁻¹`, the identity of `sgn`. -/
def koszulI : Cochain koszulX koszulX (-1) := Cochain.single (e₁.hom ≫ e₀.inv) (-1)

/-- `[d, i♯] = a♯` on `koszulX`. -/
theorem koszul_δ : δ (-1) 0 koszulI = Cochain.ofHoms (fun p => obstr.app (koszulX.X p)) := by
  ext p
  rw [Cochain.ofHoms_v]
  by_cases h0 : p = 0
  · subst h0
    rw [δ_v (-1) 0 (by norm_num) _ 0 0 (by norm_num) (-1) 1 (by norm_num) (by norm_num),
      koszulI, Cochain.single_v, Cochain.single_v_eq_zero _ _ _ _ _ (by norm_num), comp_zero,
      smul_zero, add_zero, obstr_of_iso e₁, koszul_d]
    simp
  by_cases h1 : p = -1
  · subst h1
    rw [δ_v (-1) 0 (by norm_num) _ (-1) (-1) (by norm_num) (-2) 0 (by norm_num) (by norm_num),
      koszulI, Cochain.single_v, Cochain.single_v_eq_zero _ _ _ _ _ (by norm_num), zero_comp,
      zero_add, Int.negOnePow_zero, one_smul, obstr_of_iso e₀, koszul_d]
    simp
  · exact (HomologicalComplex.isZero_double_X _ _ p h1 h0).eq_of_src _ _

end Koszul

section Recovery

open MonoidalCategory MonoidalLeftAction MonoidalRightAction

/-- The group `G = ℤ/2`. -/
abbrev Gμ : Type := Multiplicative (ZMod 2)
/-- `Vect = Vect_ℚ`. -/
abbrev VectQ : Type 1 := ModuleCat.{0} ℚ
/-- `Rep(G)`, the `ℚ`-linear representations of `G = ℤ/2` (as `G`-objects of `Vect`). -/
abbrev RepQ : Type 1 := Action VectQ Gμ
/-- The monoidal forgetful functor `oblv_G : Rep(G) → Vect`. -/
abbrev oblv : RepQ ⥤ VectQ := Action.forget VectQ Gμ

/-- `Rep(G)` acts on `Vect` on the right through `oblv_G`, `v ⊙ V = v ⊗ oblv V`. -/
instance repRightAction : MonoidalRightAction RepQ VectQ :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (oblv ⋙ MonoidalRightAction.curriedAction VectQ VectQ)

/-- `Rep(G)` acts on `Vect` on the left through `oblv_G`, `V ⊙ v = oblv V ⊗ v`. -/
instance repLeftAction : MonoidalLeftAction RepQ VectQ :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (oblv ⋙ MonoidalLeftAction.curriedActionMop VectQ VectQ)

/-- The associator `(p ⊗ m) ⊗ a ≅ p ⊗ (m ⊗ a)` as a natural iso of trifunctors. -/
def assocTri :
    bifunctorComp₁₂ (MonoidalLeftAction.curriedAction RepQ VectQ)
        (MonoidalRightAction.curriedAction RepQ VectQ).flip ≅
      bifunctorComp₂₃ (MonoidalLeftAction.curriedAction RepQ VectQ)
        (MonoidalRightAction.curriedAction RepQ VectQ).flip :=
  NatIso.ofComponents (fun p => NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun a => α_ (oblv.obj p) m (oblv.obj a)) (fun {a b} f =>
      associator_naturality_right (oblv.obj p) m (oblv.map f)))
    (fun {m m'} f => by
      refine NatTrans.ext (funext fun a => ?_)
      exact associator_naturality_middle (oblv.obj p) f (oblv.obj a)))
    (fun {p p'} f => by
      refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun a => ?_))
      exact associator_naturality_left (oblv.map f) m (oblv.obj a))

/-- `oblv_G ≅ (𝟙 ⊙ -)`, `V ≅ 𝟙 ⊗ V`, the augmentation `V ↦ 𝟙 ⊙ V` of the right action of
`Rep(G)` on `Vect` being written out through `curriedAction`. -/
def oblvIsoAug :
    oblv ≅ (MonoidalRightAction.curriedAction RepQ VectQ).flip.obj (𝟙_ VectQ) :=
  NatIso.ofComponents (fun a => (λ_ (oblv.obj a)).symm) (fun {a b} f => by
    change oblv.map f ≫ (λ_ (oblv.obj b)).inv = (λ_ (oblv.obj a)).inv ≫ 𝟙_ VectQ ◁ oblv.map f
    exact leftUnitor_inv_naturality _)

/-- The monoidal structure on the augmentation `V ↦ 𝟙 ⊙ V`, transported from `oblv_G` by
`oblvIsoAug`. -/
instance augMonoidal :
    ((MonoidalRightAction.curriedAction RepQ VectQ).flip.obj (𝟙_ VectQ)).Monoidal :=
  Functor.Monoidal.transport oblvIsoAug

end Recovery

end RT.Witnesses.RepresentationTheory.GeometricLanglands.WeakAction.Strong
