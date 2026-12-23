import Canon.Lemmas.ComplementaryLemmas.HeckeBimodule
import Canon.RepresentationTheory.GeometricLanglands.Hecke.Eigensheaf
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ShriekSheafFormalism.EigensheafSanity

/-- `ℚ`-vector spaces, as functors from the point (objects and morphisms in `Type 1`). -/
abbrev Vect1 : Type 1 := Discrete PUnit.{2} ⥤ ModuleCat.{0} ℚ

/-- The identity shift on `Vect1`. -/
def trivialShift : ShiftMkCore Vect1 ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- The point formalism, `D(X) = Vect_ℚ` for every `X`, `f^* = f_! = id`. -/
abbrev ptModel : ShriekSheafFormalism.{1} (Type) where
  D _ := Vect1
  hasShift _ := hasShiftMk _ _ trivialShift
  pull _ := 𝟭 _
  pushShriek _ := 𝟭 _
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm
  pushShriekId _ := Iso.refl _

/-- The characters `n ∈ ℤ` of `𝔾_m`, `⊗` their sum. -/
abbrev Chars : Type := Discrete ℤ

/-- The Hecke functors `H_n = id` on `D(pt)`. -/
def hecke : Chars ⥤ ptModel.D PUnit ⥤ ptModel.D (PUnit ⊗ PUnit) :=
  Discrete.functor fun _ => 𝟭 Vect1

/-- The characters act on the point by the identity. -/
def pointFixed : Chars ⥤ Discrete PUnit.{2} ⥤ Discrete PUnit.{2} :=
  Discrete.functor fun _ => 𝟭 _

open ComplementaryLemmas.HeckeFusion in
/-- The fusion data of `hecke`, with identities as structure maps. -/
def heckeFusion : ptModel.HeckeFusion hecke where
  action := reindexAction pointFixed (Iso.refl _) fun _ _ => Iso.refl _
  bimodule := reindexBimodule (V := ModuleCat.{0} ℚ) pointFixed (Iso.refl _) (fun _ _ => Iso.refl _)
    (𝟭 _) fun _ => Iso.refl _
  iso := Discrete.natIso fun _ => Iso.refl _

/-- The trivial local system, `V_n^σ = ℚ` for every character `n`. -/
def unitLocSys : Chars ⥤ ptModel.D PUnit :=
  (Functor.const Chars).obj (𝟙_ Vect1)

/-- `V ↦ V^σ` is monoidal for the trivial local system, `ℚ ⊗ ℚ ≅ ℚ` by the unitor. -/
instance unitLocSysMonoidal : unitLocSys.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := λ_ (𝟙_ (ptModel.D PUnit))
      μIso_hom_natural_left _ _ := by
        change 𝟙 (𝟙_ (ptModel.D PUnit)) ▷ 𝟙_ (ptModel.D PUnit) ≫ (λ_ (𝟙_ (ptModel.D PUnit))).hom =
          (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫ 𝟙 _
        simp
      μIso_hom_natural_right _ _ := by
        change 𝟙_ (ptModel.D PUnit) ◁ 𝟙 (𝟙_ (ptModel.D PUnit)) ≫ (λ_ (𝟙_ (ptModel.D PUnit))).hom =
          (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫ 𝟙 _
        simp
      associativity _ _ _ := by
        change (λ_ (𝟙_ (ptModel.D PUnit))).hom ▷ 𝟙_ (ptModel.D PUnit) ≫
            (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫ 𝟙 _ ≫ 𝟙 _ =
          (α_ (𝟙_ (ptModel.D PUnit)) (𝟙_ (ptModel.D PUnit)) (𝟙_ (ptModel.D PUnit))).hom ≫
            𝟙_ (ptModel.D PUnit) ◁ (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫
              (λ_ (𝟙_ (ptModel.D PUnit))).hom
        monoidal
      left_unitality _ := by
        change (λ_ (𝟙_ (ptModel.D PUnit))).hom =
          𝟙 (𝟙_ (ptModel.D PUnit)) ▷ 𝟙_ (ptModel.D PUnit) ≫ (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫ 𝟙 _
        simp
      right_unitality _ := by
        change (ρ_ (𝟙_ (ptModel.D PUnit))).hom =
          𝟙_ (ptModel.D PUnit) ◁ 𝟙 (𝟙_ (ptModel.D PUnit)) ≫ (λ_ (𝟙_ (ptModel.D PUnit))).hom ≫ 𝟙 _
        simp [unitors_equal] }

set_option quotPrecheck false in
/-- The unit `ℚ` of `ModuleCat ℚ`. -/
local notation "𝐐" => 𝟙_ (ModuleCat.{0} ℚ)

/-- Multiplication by a unit `u` on `X`. -/
def unitSmulIso (u : ℚˣ) (X : ModuleCat.{0} ℚ) : X ≅ X where
  hom := (u : ℚ) • 𝟙 X
  inv := ((u⁻¹ : ℚˣ) : ℚ) • 𝟙 X
  hom_inv_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul, one_smul]
  inv_hom_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv, one_smul]

/-- The constant sheaf `ℚ` with `ı_n = c_n λ⁻¹ : H_n(ℚ) = ℚ ≅ ℚ ⊠ ℚ`, for a character
`c : ℤ → ℚˣ` (the condition `iso_tensor` is `c_{m+n} = c_m c_n`). -/
def twist (c : ℤ → ℚˣ) (hc : ∀ m n, c (m + n) = c m * c n) :
    HeckeSigma ptModel hecke unitLocSys heckeFusion where
  obj := 𝟙_ Vect1
  iso := Discrete.natIso fun n => Discrete.natIso fun _ =>
    unitSmulIso (c n.as) _ ≪≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm
  iso_tensor V W := by
    refine NatTrans.ext (funext fun _ => ?_)
    change ((c (V.as + W.as) : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv =
      𝟙 _ ≫ (((c V.as : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ 𝟙 _ ≫
        𝐐 ◁ (((c W.as : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ (α_ 𝐐 𝐐 𝐐).inv ≫ (𝟙 _ ≫ (λ_ 𝐐).hom) ▷ 𝐐
    have hlam : (λ_ 𝐐).inv ≫ 𝐐 ◁ (λ_ 𝐐).inv ≫ (α_ 𝐐 𝐐 𝐐).inv ≫ (λ_ 𝐐).hom ▷ 𝐐 = (λ_ 𝐐).inv := by
      monoidal
    simp only [Category.id_comp, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, smul_smul, hlam, hc, Units.val_mul, mul_comm]

/-- The trivial character `c = 1`. -/
abbrev twistOne : HeckeSigma ptModel hecke unitLocSys heckeFusion :=
  twist (fun _ => 1) fun _ _ => (mul_one 1).symm

/-- The character `c_n = 2ⁿ`. -/
abbrev twistTwo : HeckeSigma ptModel hecke unitLocSys heckeFusion :=
  twist (fun n => Units.mk0 (2 : ℚ) two_ne_zero ^ n) fun m n => zpow_add _ m n

/-- Multiplication by `2` on the constant sheaf `ℚ`, an endomorphism of every `twist c`. -/
def twiceHom (c : ℤ → ℚˣ) (hc : ∀ m n, c (m + n) = c m * c n) : twist c hc ⟶ twist c hc :=
  AutE.Hom.mk (Discrete.natTrans fun _ => (2 : ℚ) • 𝟙 𝐐) fun V => by
    refine NatTrans.ext (funext fun _ => ?_)
    change ((2 : ℚ) • 𝟙 𝐐) ≫ (((c V.as : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) =
      (((c V.as : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ 𝐐 ◁ ((2 : ℚ) • 𝟙 𝐐)
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, smul_smul, mul_comm]

/-- An endomorphism `u` of `ℚ` with `u ≫ a λ⁻¹ = b λ⁻¹ ≫ (ℚ ◁ u)` has `a u = b u`. -/
theorem smul_eq_of_comp_leftUnitor {u : 𝐐 ⟶ 𝐐} {a b : ℚ}
    (h : u ≫ ((a • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) = ((b • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ 𝐐 ◁ u) : a • u = b • u :=
  calc a • u = (u ≫ ((a • 𝟙 𝐐) ≫ (λ_ 𝐐).inv)) ≫ (λ_ 𝐐).hom := by simp
    _ = (((b • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ 𝐐 ◁ u) ≫ (λ_ 𝐐).hom := by rw [h]
    _ = b • u := by simp

/-- An endomorphism `u` of `ℚ` with `a u = b u` for `a ≠ b` is `0`. -/
theorem eq_zero_of_smul_eq_smul {u : 𝐐 ⟶ 𝐐} {a b : ℚ} (hab : a ≠ b) (h : a • u = b • u) :
    u = 0 :=
  calc u = (a - b)⁻¹ • ((a - b) • u) := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hab), one_smul]
    _ = 0 := by rw [sub_smul, h, sub_self, smul_zero]

/-- The eigen-isomorphisms are data: `(ℚ, ı_n = λ⁻¹)` and its twist `(ℚ, ı_n = 2ⁿ λ⁻¹)` by the
automorphism `2 ∈ 𝔾_m = Aut(σ)` have the same underlying sheaf and are not isomorphic in
`Hecke_σ` (Bun a point: a morphism is a scalar `u` with `2u = u`).
Catalogue: rt-def-category-hecke-eigensheaves. -/
theorem isEmpty_iso_twist :
    (oblvHeckeSigma ptModel hecke unitLocSys heckeFusion).obj twistOne =
      (oblvHeckeSigma ptModel hecke unitLocSys heckeFusion).obj twistTwo ∧
    IsEmpty (twistOne ≅ twistTwo) := by
  refine ⟨rfl, ⟨fun e => ?_⟩⟩
  have h := NatTrans.congr_app (AutE.Hom.comm e.hom (⟨1⟩ : Chars)) ⟨⟨⟩⟩
  change (AutE.Hom.hom e.hom).app ⟨⟨⟩⟩ ≫
      ((((Units.mk0 (2 : ℚ) two_ne_zero ^ (1 : ℤ) : ℚˣ) : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) =
    ((((1 : ℚˣ) : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ 𝐐 ◁ (AutE.Hom.hom e.hom).app ⟨⟨⟩⟩ at h
  have h0 : (AutE.Hom.hom e.hom).app ⟨⟨⟩⟩ = 0 :=
    eq_zero_of_smul_eq_smul (by norm_num) (smul_eq_of_comp_leftUnitor h)
  have hid := NatTrans.congr_app (congrArg AutE.Hom.hom e.hom_inv_id) ⟨⟨⟩⟩
  change (AutE.Hom.hom e.hom).app ⟨⟨⟩⟩ ≫ (AutE.Hom.hom e.inv).app ⟨⟨⟩⟩ = 𝟙 𝐐 at hid
  rw [h0, Limits.zero_comp] at hid
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun f : 𝐐 ⟶ 𝐐 => f.hom (1 : ℚ)) hid).symm

/-- The forgetful functor `oblvHeckeSigma` is faithful: a morphism of `Hecke_σ` is its
underlying map of sheaves.
Catalogue: rt-def-category-hecke-eigensheaves. -/
theorem oblvHeckeSigma_faithful {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {R : Type*} [Category R] [MonoidalCategory R] {Bun X : C}
    (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (σ : R ⥤ F.D X) [σ.Monoidal] (Φ : F.HeckeFusion H) :
    (oblvHeckeSigma F H σ Φ).Faithful :=
  ⟨fun h => AutE.Hom.ext h⟩

/-- The forgetful functor `oblvHeckeSigma` is the forgetful functor `AutE.forget` of `Aut_σ`.
Catalogue: rt-def-category-hecke-eigensheaves. -/
theorem oblvHeckeSigma_eq_forget {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {R : Type*} [Category R] [MonoidalCategory R] {Bun X : C}
    (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (σ : R ⥤ F.D X) [σ.Monoidal] (Φ : F.HeckeFusion H) :
    oblvHeckeSigma F H σ Φ = AutE.forget F H σ Φ :=
  rfl

/-- The functor `oblvHeckeSigma` sends multiplication by `2` on the eigensheaf
`(ℚ, ı_n = 2ⁿ λ⁻¹)` to multiplication by `2` on `ℚ` (not the identity, not `0`).
Catalogue: rt-def-category-hecke-eigensheaves. -/
theorem oblvHeckeSigma_map_twice :
    ((oblvHeckeSigma ptModel hecke unitLocSys heckeFusion).map
      (twiceHom (fun n => Units.mk0 (2 : ℚ) two_ne_zero ^ n) fun m n => zpow_add _ m n)).app
        ⟨⟨⟩⟩ = (2 : ℚ) • 𝟙 𝐐 :=
  rfl

/-- The monodromic part, the sheaves isomorphic to the constant sheaf. -/
def isoUnit : ObjectProperty (ptModel.D PUnit) := fun M => Nonempty (M ≅ 𝟙_ Vect1)

/-- With no monodromic objects (`mono = ⊥`) there are no monodromic eigensheaves, although the
model has eigensheaves (`twistOne`): the monodromy condition is imposed.
Catalogue: rt-def-category-monodromic-hecke-eigensheaves-aut-i-y-m-e. -/
theorem isEmpty_monodromic_bot :
    IsEmpty (MonodromicHeckeEigensheaf ptModel hecke unitLocSys heckeFusion ⊥) :=
  ⟨fun A => A.property⟩

/-- `Aut^{I_y,m}_E` keeps the eigen-structure: the monodromic eigensheaves `(ℚ, λ⁻¹)` and
`(ℚ, 2ⁿ λ⁻¹)` (both with `ℚ` monodromic) are not isomorphic.
Catalogue: rt-def-category-monodromic-hecke-eigensheaves-aut-i-y-m-e. -/
theorem isEmpty_iso_monodromic_twist :
    IsEmpty ((⟨twistOne, ⟨Iso.refl _⟩⟩ :
        MonodromicHeckeEigensheaf ptModel hecke unitLocSys heckeFusion isoUnit) ≅
      ⟨twistTwo, ⟨Iso.refl _⟩⟩) :=
  ⟨fun e => isEmpty_iso_twist.2.false ((ObjectProperty.ι _).mapIso e)⟩

/-- `Aut^{I_y,m}_E` is Mathlib's full subcategory on the inverse image of `mono` under the
forgetful functor of the eigensheaf category.
Catalogue: rt-def-category-monodromic-hecke-eigensheaves-aut-i-y-m-e. -/
theorem monodromicHeckeEigensheaf_eq_inverseImage {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C) {R : Type*} [Category R]
    [MonoidalCategory R] {Bun Xo : C} (H : R ⥤ F.D Bun ⥤ F.D (Xo ⊗ Bun)) (E : R ⥤ F.D Xo)
    [E.Monoidal] (Φ : F.HeckeFusion H) (mono : ObjectProperty (F.D Bun)) :
    MonodromicHeckeEigensheaf F H E Φ mono =
      (mono.inverseImage (AutE.forget F H E Φ)).FullSubcategory :=
  rfl

/-- A toy sheaf formalism on types, `D(X) = Discrete (X → Multiplicative ℕ)` (`⊗` the
pointwise product), `f^*` precomposition, `f_!` the supremum over the fibre, trivial shift. -/
abbrev toyModel : ShriekSheafFormalism.{0} (Type) where
  D X := Discrete (X → Multiplicative ℕ)
  monoidal X := Discrete.monoidal (X → Multiplicative ℕ)
  hasShift _ := hasShiftMk _ ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => (Functor.leftUnitor _).symm
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }
  pull f := Discrete.monoidalFunctor ⟨⟨fun φ x => φ (f x), rfl⟩, fun _ _ => rfl⟩
  pushShriek f := Discrete.functor fun φ =>
    ⟨fun y => Multiplicative.ofAdd (⨆ x : {x // f x = y}, Multiplicative.toAdd (φ x.1))⟩
  pullMonoidal _ := Discrete.monoidalFunctorMonoidal _
  pullId _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pullComp _ _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pushShriekId X := NatIso.ofComponents
    (fun φ => eqToIso (Discrete.ext (funext fun y => by
      show Multiplicative.ofAdd (⨆ x : {x // (𝟙 X : X ⟶ X) x = y}, Multiplicative.toAdd (φ.as x.1))
        = φ.as y
      have : Unique {x // (𝟙 X : X ⟶ X) x = y} := Unique.subtypeEq y
      rw [ciSup_unique, ofAdd_toAdd]
      exact congrArg φ.as (default : {x // (𝟙 X : X ⟶ X) x = y}).2)))
    fun _ => Subsingleton.elim _ _

/-- The shift Hecke functors on `Bun = ℤ`, `X = pt`: `(H_n M)(x, d) = M(d + n)`. -/
def shiftHecke : Discrete ℕ ⥤ toyModel.D ℤ ⥤ toyModel.D (PUnit ⊗ ℤ) :=
  Discrete.functor fun n => Discrete.functor fun φ => ⟨fun p => φ (p.2 + (n : ℤ))⟩

/-- The skyscraper at `0` on `ℤ`. -/
def sky0 : toyModel.D ℤ := ⟨fun d => if d = 0 then Multiplicative.ofAdd 1 else 1⟩

/-- For the shift Hecke functors, the constant sheaf is a loose eigensheaf (`E_n = 1`) and
the skyscraper at `0` is not (`H_1` moves it to `-1`, which no `E ⊠ M` does).
Catalogue: rt-def-loose-hecke-eigensheaf. -/
theorem isLoose_const_and_not_sky :
    toyModel.IsLooseHeckeEigensheaf shiftHecke ⊤ ⊤ ⟨fun _ => Multiplicative.ofAdd 1⟩ ∧
      ¬ toyModel.IsLooseHeckeEigensheaf shiftHecke ⊤ ⊤ sky0 := by
  refine ⟨fun V _ => ⟨⟨fun _ => 1⟩, trivial, ⟨eqToIso (Discrete.ext (funext fun _ => ?_))⟩⟩,
    fun h => ?_⟩
  · change Multiplicative.ofAdd 1 = 1 * Multiplicative.ofAdd 1
    exact (one_mul _).symm
  · obtain ⟨E, -, ⟨e⟩⟩ := h ⟨1⟩ trivial
    have h' := Discrete.eq_of_hom e.hom
    have h1 := congrFun h' (⟨⟩, -1)
    have h2 := congrFun h' (⟨⟩, 0)
    change sky0.as 0 = E.as ⟨⟩ * sky0.as (-1) at h1
    change sky0.as 1 = E.as ⟨⟩ * sky0.as 0 at h2
    have a0 : sky0.as 0 = Multiplicative.ofAdd 1 := by simp [sky0]
    have a1 : sky0.as (-1) = 1 := by simp [sky0]
    have a2 : sky0.as 1 = 1 := by simp [sky0]
    rw [a0, a1, mul_one] at h1
    rw [a2, a0, ← h1] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- Hecke functors on `Bun = pt`, `X = {false, true}` with `(H_n M)(x) = w_n(x) M`,
`w_n(true) = n`, `w_n(false) = 0` (additively): `H_0` has a lisse eigenvalue, `H_1` not. -/
def weightHecke : Discrete ℕ ⥤ toyModel.D PUnit ⥤ toyModel.D (Bool ⊗ PUnit) :=
  Discrete.functor fun n => Discrete.functor fun φ =>
    ⟨fun p => Multiplicative.ofAdd (if p.1 then n else 0) * φ p.2⟩

/-- The lisse objects on `X = {false, true}`, the constant ones. -/
def constOnBool : ObjectProperty (toyModel.D Bool) := fun E => E.as false = E.as true

/-- The heart, the character `0` only. -/
def heartZero : ObjectProperty (Discrete ℕ) := fun V => V.as = 0

/-- `E_V` must be lisse, and only `V` in the heart are tested: for `weightHecke` the constant
sheaf is loose when the heart is `{0}` and not when it contains `1`, whose `E_1 = w_1` is not
constant on `X`.
Catalogue: rt-def-loose-hecke-eigensheaf. -/
theorem isLoose_weight_heartZero_and_not_top :
    toyModel.IsLooseHeckeEigensheaf weightHecke heartZero constOnBool ⟨fun _ => 1⟩ ∧
      ¬ toyModel.IsLooseHeckeEigensheaf weightHecke ⊤ constOnBool ⟨fun _ => 1⟩ := by
  refine ⟨fun V hV => ⟨⟨fun _ => 1⟩, rfl, ⟨eqToIso (Discrete.ext (funext fun p => ?_))⟩⟩,
    fun h => ?_⟩
  · change Multiplicative.ofAdd (if p.1 then V.as else 0) * 1 = 1 * 1
    rw [show V.as = 0 from hV, ite_self]
    rfl
  · obtain ⟨E, hE, ⟨e⟩⟩ := h ⟨1⟩ trivial
    have h' := Discrete.eq_of_hom e.hom
    have hf := congrFun h' (false, ⟨⟩)
    have ht := congrFun h' (true, ⟨⟩)
    change Multiplicative.ofAdd (if false = true then 1 else 0) * 1 = E.as false * 1 at hf
    change Multiplicative.ofAdd (if true = true then 1 else 0) * 1 = E.as true * 1 at ht
    have hc : E.as false = E.as true := hE
    rw [← hc, ← hf] at ht
    exact absurd (congrArg Multiplicative.toAdd ht) (by decide)

/-- Hecke functors on `Bun = pt`, `X = {false, true}` with `(H_n M)(x) = n M` (additively):
each `E_n` is lisse, but they differ with `n`. -/
def scalarHecke : Discrete ℕ ⥤ toyModel.D PUnit ⥤ toyModel.D (Bool ⊗ PUnit) :=
  Discrete.functor fun n => Discrete.functor fun φ =>
    ⟨fun p => Multiplicative.ofAdd n * φ p.2⟩

/-- `E_V` depends on `V`: for `scalarHecke` the constant sheaf is loose with `E_n = n`, and no
single `E` serves two characters.
Catalogue: rt-def-loose-hecke-eigensheaf. -/
theorem isLoose_scalar :
    toyModel.IsLooseHeckeEigensheaf scalarHecke ⊤ constOnBool ⟨fun _ => 1⟩ :=
  fun V _ => ⟨⟨fun _ => Multiplicative.ofAdd V.as⟩, rfl, ⟨Iso.refl _⟩⟩

/-- A Hecke eigensheaf in the strict sense (an object of `Aut_E`) whose eigenvalue `V ↦ V^E` lands
in `QLisse(X)` is loose, with `E_V = V^E`.
Catalogue: rt-def-loose-hecke-eigensheaf. -/
theorem isLoose_of_autE {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {R : Type*} [Category R] [MonoidalCategory R] {Bun X : C}
    {H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)} {VE : R ⥤ F.D X} [VE.Monoidal] {Φ : F.HeckeFusion H}
    (heart : ObjectProperty R) (lisse : ObjectProperty (F.D X)) (hl : ∀ V, lisse (VE.obj V))
    (A : AutE F H VE Φ) : F.IsLooseHeckeEigensheaf H heart lisse A.obj :=
  fun V _ => ⟨VE.obj V, hl V, ⟨A.iso.app V⟩⟩

end CategoryTheory.ShriekSheafFormalism.EigensheafSanity

