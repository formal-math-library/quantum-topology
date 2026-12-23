import Canon.RepresentationTheory.GeometricLanglands.Whittaker.Glued
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

open CategoryTheory Bicategory
open scoped TensorProduct ChangeOfRings

noncomputable section
namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.Glued

/-- An `eqToIso` between functors into `B M` has identity components. -/
theorem toNatIso_eqToIso_app_singleObj {C : Cat.{0, 0}} {M : Type} [Monoid M]
    {F G : C ⟶ Cat.of (SingleObj M)} (h : F = G) (X : C) :
    ((Cat.Hom.toNatIso (eqToIso h)).app X).hom = (1 : M) := by
  subst h; rfl

/-- The functor `R ↦ B(Rˣ)` (the one-object groupoid of units) on `CommAlgCat ℚ`. -/
def unitsCat : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} where
  obj R := Cat.of (SingleObj Rˣ)
  map f := (SingleObj.mapHom _ _ (Units.map f.hom.toRingHom.toMonoidHom)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointed prestack `B𝔾ₘ`: `R ↦ B(Rˣ)`, pointed by its object, so `A = Aut(1) = 𝔾ₘ`. -/
def bGm : PointedPrestack.{0, 0} ℚ where
  toPseudofunctor := unitsCat.toPseudofunctor'
  one R := (SingleObj.star Rˣ : SingleObj Rˣ)
  mapOne _ := Iso.refl _
  mapOne_id _ := Iso.ext (toNatIso_eqToIso_app_singleObj _ _).symm
  mapOne_comp {_ _ T} f g := by
    apply Iso.ext
    change (1 : Tˣ) = (1 * Units.map g.hom.toRingHom.toMonoidHom 1) * _
    rw [one_mul, map_one]
    exact (mul_one (1 : Tˣ)).symm

/-- For `B𝔾ₘ` the pull-back `A(R) → A(S)` is `Units.map f`. -/
theorem unitAutMap_bGm {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (bGm.one R)) :
    (bGm.unitAutMap f a).hom =
      (Units.map f.hom.toRingHom.toMonoidHom (show Rˣ from a.hom) : Sˣ) := by
  change (1 * (Units.map f.hom.toRingHom.toMonoidHom (show Rˣ from a.hom)) * 1 : Sˣ) = _
  rw [one_mul, mul_one]

attribute [local instance] uliftCategory

/-- `Bℤ`, lifted to `Type 1`. -/
abbrev BZ : Type 1 := ULift.{1} (SingleObj (Multiplicative ℤ))

/-- The constant prestack `Bℤ` over `CommAlgCat ℚ`, with values in `Cat.{0, 1}`. -/
abbrev bZ : LocallyDiscrete (CommAlgCat.{0} ℚ) ⥤ᵖ Cat.{0, 1} :=
  ((Functor.const _).obj (Cat.of BZ)).toPseudofunctor'

/-- `Rˣ` acting on the free module `R` by multiplication. -/
def unitsEnd (R : CommAlgCat.{0} ℚ) : Rˣ →* End (ModuleCat.of R R) where
  toFun u := ModuleCat.ofHom ((u : R) • LinearMap.id)
  map_one' := ModuleCat.hom_ext (LinearMap.ext fun _ => by simp [End.one_def])
  map_mul' u v := ModuleCat.hom_ext (LinearMap.ext fun _ => by
    simp only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.smul_apply, LinearMap.id_apply, Units.val_mul, smul_eq_mul]
    ring)

/-- The trivial line `R` with monodromy: `B(Rˣ) ⥤ pt/𝔾ₘ(R)`, `u ↦ (u · -)`. -/
def lineAct (R : CommAlgCat.{0} ℚ) : SingleObj Rˣ ⥤ (lineBundlePrestack ℚ).obj (.mk R) :=
  Core.functorToCore (ObjectProperty.lift _ (SingleObj.functor (unitsEnd R))
    (fun _ => (inferInstance : Module.Invertible R R)))

/-- `Bℤ ⥤ B(Rˣ)`, `n ↦ uⁿ`. -/
def zpowF (R : CommAlgCat.{0} ℚ) (u : Rˣ) : BZ ⥤ SingleObj Rˣ :=
  ULift.downFunctor ⋙ SingleObj.mapHom _ _ (zpowersHom Rˣ u)

/-- The looped Poincaré pairing at `R`: `L_u` on `Bℤ` is the line `R` with monodromy `u`. -/
def pair (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) :
    bZ.obj (.mk R) ⟶ (lineBundlePrestack ℚ).obj (.mk R) :=
  (zpowF R (show Rˣ from a.hom) ⋙ lineAct R).toCatHom

/-- The generator-power `n` acts on `L_u` by `uⁿ`. -/
theorem pair_map_apply (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) {x y : BZ} (n : x ⟶ y)
    (m : R) : ((pair R a).toFunctor ⋙ lineBundleInclusion R).map n m =
      ((show Rˣ from a.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) : Rˣ) • m := rfl

/-- `L_{uv} ≅ L_u ⊗ L_v`, by `R ≅ R ⊗_R R`. -/
def pairMul (R : CommAlgCat.{0} ℚ) (a b : Aut (bGm.one R)) :
    (pair R (a * b)).toFunctor ⋙ lineBundleInclusion R ≅
      ((pair R a).toFunctor ⋙ lineBundleInclusion R).prod'
        ((pair R b).toFunctor ⋙ lineBundleInclusion R) ⋙ MonoidalCategory.tensor _ :=
  NatIso.ofComponents (fun _ => (MonoidalCategory.leftUnitor (ModuleCat.of R R)).symm)
    (fun {x y} n => by
    ext
    change ((1 : R) ⊗ₜ[R] (((show Rˣ from a.hom) * (show Rˣ from b.hom)) ^
        Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R)) : R ⊗[R] R) =
      ((show Rˣ from a.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R)) ⊗ₜ[R]
        ((show Rˣ from b.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R))
    rw [mul_zpow, mul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul])

/-- The underlying commutative ring of a `ℚ`-algebra. -/
abbrev RC (R : CommAlgCat.{0} ℚ) : CommRingCat.{0} := (forget₂ (CommAlgCat.{0} ℚ) CommRingCat).obj R

/-- The underlying ring map of a `ℚ`-algebra map. -/
abbrev φ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) : RC R →+* RC S :=
  ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat).map f).hom

/-- Maps out of the free module of rank one agree if they agree at `1`. -/
theorem ext_one {S : CommAlgCat.{0} ℚ} {N : ModuleCat (RC S)}
    {g h : ModuleCat.of (RC S) (RC S) ⟶ N} (e : g (1 : RC S) = h (1 : RC S)) : g = h :=
  ModuleCat.hom_ext (LinearMap.ext_ring e)

/-- The unit `S → S ⊗_R R` of base change sends `s` to `s ⊗ 1`. -/
theorem ε_apply {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (s : RC S) :
    (Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f))) s =
      (s ⊗ₜ[RC R, φ f] (1 : RC R) :
        (ModuleCat.extendScalars (φ f)).obj (ModuleCat.of (RC R) (RC R))) :=
  rfl

/-- `f^* L_a ≅ L_{f^* a}`, by `S ≅ S ⊗_R R`. -/
def natIso {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (bGm.one R)) (b : Aut (bGm.one S))
    (h : bGm.unitAutMap f a = b) :
    bZ.map f.toLoc ≫ pair S b ≅ pair R a ≫ (lineBundlePrestack ℚ).map f.toLoc :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Core.isoMk (ObjectProperty.isoMk _
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))))) (fun {x y} n => by
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply ext_one
      change (Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f)))
          (((show Sˣ from b.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) : Sˣ) •
            (1 : RC S)) =
        (ModuleCat.extendScalars (φ f)).map ((unitsEnd R)
          ((show Rˣ from a.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n)))
          ((Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f))) (1 : RC S))
      rw [ε_apply, ε_apply]
      erw [ModuleCat.ExtendScalars.map_tmul]
      subst h
      change (((show Sˣ from (bGm.unitAutMap f a).hom) ^ Multiplicative.toAdd
          (show Multiplicative ℤ from n) : Sˣ) • (1 : RC S)) ⊗ₜ[RC R, φ f] (1 : RC R) =
        (1 : RC S) ⊗ₜ[RC R, φ f] ((((show Rˣ from a.hom) ^ Multiplicative.toAdd
          (show Multiplicative ℤ from n) : Rˣ) : RC R) • (1 : RC R))
      rw [unitAutMap_bGm, ← map_zpow]
      exact TensorProduct.smul_tmul (R := RC R) (R' := RC R)
        (M := (ModuleCat.restrictScalars (φ f)).obj (ModuleCat.of (RC S) (RC S)))
        (N := RC R) _ (1 : RC S) (1 : RC R)))

/-- An `eqToHom` endomorphism of a module acts as the identity. -/
theorem eqToHom_apply_self {A : CommRingCat.{0}} {M : ModuleCat.{0} A} (h : M = M) (x : M) :
    eqToHom h x = x := by
  simp

/-- The underlying module of a point of `pt/𝔾ₘ`. -/
abbrev und {R : CommAlgCat.{0} ℚ} (y : (lineBundlePrestack ℚ).obj (.mk R)) : ModuleCat (RC R) :=
  y.of.obj

/-- The unitor of `pt/𝔾ₘ` sends `1 ⊗ m` to `m`. -/
theorem lb_mapId_apply (R : CommAlgCat.{0} ℚ) (y : (lineBundlePrestack ℚ).obj (.mk R))
    (m : und y) :
    (show (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y) ⟶ und y from
      (((lineBundlePrestack ℚ).mapId (.mk R)).hom.toNatTrans.app y).iso.hom.hom)
      ((1 : RC R) ⊗ₜ[RC R, φ (𝟙 R)] m : (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y)) = m := by
  change ((ModuleCat.extendScalarsId (RC R)).hom.app (und y))
    ((show (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y) ⟶
        (ModuleCat.extendScalars (RingHom.id (RC R))).obj (und y) from
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.map₂
      ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat.{0}).toPseudofunctor.mapId
        (.mk R)).hom).toNatTrans.app
        (und y)) ((1 : RC R) ⊗ₜ[RC R, φ (𝟙 R)] m)) = m
  rw [Pseudofunctor.map₂_app_locallyDiscrete]
  erw [eqToHom_apply_self]
  exact ModuleCat.extendScalarsId_hom_app_one_tmul _ _

/-- The right side of `naturality_id` is the identity, objectwise. -/
theorem rhs_id (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) (x : bZ.obj (.mk R)) :
    (((bZ.mapId (.mk R)).hom ▷ pair R a ≫ (λ_ (pair R a)).hom ≫ (ρ_ (pair R a)).inv).toNatTrans.app
      x) = 𝟙 _ := by
  change (pair R a).toFunctor.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- Extension of scalars along a `ℚ`-algebra map. -/
def ext' {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (M : ModuleCat (RC R)) : ModuleCat (RC S) :=
  (ModuleCat.extendScalars (φ f)).obj M

/-- The element `s ⊗ m` of an extension of scalars. -/
def tm {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) {M : ModuleCat (RC R)} (s : RC S) (m : M) :
    ext' f M :=
  (s ⊗ₜ[RC R, φ f] m : (ModuleCat.extendScalars (φ f)).obj M)

/-- The compositor of `pt/𝔾ₘ` sends `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem lb_mapComp_apply {R S T : CommAlgCat.{0} ℚ} (f : R ⟶ S) (g : S ⟶ T)
    (y : (lineBundlePrestack ℚ).obj (.mk R)) (m : und y) :
    (show (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y) ⟶
        (ModuleCat.extendScalars (φ g)).obj ((ModuleCat.extendScalars (φ f)).obj (und y)) from
      (((lineBundlePrestack ℚ).mapComp f.toLoc g.toLoc).hom.toNatTrans.app y).iso.hom.hom)
      ((1 : RC T) ⊗ₜ[RC R, φ (f ≫ g)] m : (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y)) =
      tm g (1 : RC T) (tm f (1 : RC S) m) := by
  change ((ModuleCat.extendScalarsComp (φ f) (φ g)).hom.app (und y))
    ((show (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y) ⟶
        (ModuleCat.extendScalars ((φ g).comp (φ f))).obj (und y) from
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.map₂
      ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat.{0}).toPseudofunctor.mapComp f.toLoc
        g.toLoc).hom).toNatTrans.app (und y)) ((1 : RC T) ⊗ₜ[RC R, φ (f ≫ g)] m)) = _
  rw [Pseudofunctor.map₂_app_locallyDiscrete]
  erw [eqToHom_apply_self]
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ _ _

/-- The right side of `naturality_comp`, objectwise. -/
theorem rhs_comp {R S T : CommAlgCat.{0} ℚ} (f : R ⟶ S) (g : S ⟶ T) (a : Aut (bGm.one R))
    (b : Aut (bGm.one S)) (c : Aut (bGm.one T)) (hab : bGm.unitAutMap f a = b)
    (hbc : bGm.unitAutMap g b = c) (x : bZ.obj (.mk R)) :
    ((bZ.mapComp f.toLoc g.toLoc).hom ▷ pair T c ≫ (α_ _ _ _).hom ≫
        bZ.map f.toLoc ◁ (natIso g b c hbc).hom ≫ (α_ _ _ _).inv ≫
        (natIso f a b hab).hom ▷ (lineBundlePrestack ℚ).map g.toLoc ≫
          (α_ _ _ _).hom).toNatTrans.app x =
      (natIso g b c hbc).hom.toNatTrans.app x ≫
        ((lineBundlePrestack ℚ).map g.toLoc).toFunctor.map
          ((natIso f a b hab).hom.toNatTrans.app x) := by
  change (pair T c).toFunctor.map (𝟙 x) ≫ 𝟙 _ ≫ (natIso g b c hbc).hom.toNatTrans.app x ≫ 𝟙 _ ≫
    ((lineBundlePrestack ℚ).map g.toLoc).toFunctor.map ((natIso f a b hab).hom.toNatTrans.app x) ≫
      𝟙 _ = _
  erw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Category.comp_id]
  rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.Glued
