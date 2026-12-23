import Canon.RepresentationTheory.GeometricLanglands.Relative.Shearing
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Polynomial

namespace GeometricLanglands.ShearingSanity

section Sheared

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {Gm : CommMon C}

/-- On generalized points `t : Z → 𝔾_m`, `x : Z → A¹[-1]`, the squaring action of `𝔾_m` on
`A¹[-1]` is `t · x = t² x` for the weight-one scaling action.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem squareRestrict_smul (A1 : Mod C Gm.X) {Z : C} (t : Z ⟶ Gm.X) (x : Z ⟶ A1.X) :
    lift t x ≫ ((Mod.squareRestrict Gm).obj A1).mod.smul =
      lift (lift t t ≫ MonObj.mul) x ≫ A1.mod.smul := by
  change lift t x ≫ ((lift (𝟙 Gm.X) (𝟙 Gm.X) ≫ MonObj.mul) ▷ A1.X ≫ A1.mod.smul) = _
  rw [lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id]

/-- An equivariant map `q : Loc^X̌ → Loc_Ǧ` to a space with the trivial `𝔾_m`-action (as in
(11.28)) is `𝔾_m`-invariant: `q(t · x) = q(x)`.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem trivialAction_invariant {LocX : Mod C Gm.X} {LocG : C}
    (q : LocX ⟶ Mod.trivialAction ⟨Gm.X⟩ LocG) {Z : C} (t : Z ⟶ Gm.X) (x : Z ⟶ LocX.X) :
    lift t x ≫ LocX.mod.smul ≫ q.hom = x ≫ q.hom := by
  rw [IsModHom.smul_hom]
  change lift t x ≫ (Gm.X ◁ q.hom) ≫ snd _ _ = _
  simp

/-- The sheared pullback along `Ψ_C = τ ∘ ψ` is `ψ^!_♮ ∘ τ^!_♮` (functoriality of shearing).
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem shearedPullback_iso (S : ShearingFormalism C Gm) {LocX LocGa A1 : Mod C Gm.X}
    (ψ : LocX ⟶ LocGa) (τ : LocGa ⟶ (Mod.squareRestrict Gm).obj A1) :
    Nonempty (shearedPullback S ψ τ ≅ S.upperShriek τ ⋙ S.upperShriek ψ) :=
  ⟨S.upperShriekComp ψ τ⟩

end Sheared

section Eigensheaf

/-- The 1-form `dX` on `𝔸¹_ℚ = Spec ℚ[X]`: `ξ ↦ ξ(X)`. -/
def dX : Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A model of `ν ↦ ν̃`: `c ↦ c dX`. -/
def toPicA1 : ℚ →ₗ[ℚ] Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] :=
  LinearMap.toSpanSingleton ℚ _ dX

/-- `c dX` is closed: `ξ(c ζ X) - ζ(c ξ X) - c [ξ, ζ] X = 0`. -/
theorem toPicA1_closed (c : ℚ) (ξ ζ : Derivation ℚ ℚ[X] ℚ[X]) :
    ξ (toPicA1 c ζ) - ζ (toPicA1 c ξ) - toPicA1 c ⁅ξ, ζ⁆ = 0 := by
  simp only [toPicA1, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, dX,
    LinearMap.coe_mk, AddHom.coe_mk, Derivation.commutator_apply, Derivation.map_smul, smul_sub]
  abel

/-- For `ν̃ = dX` on `𝔸¹_ℚ`, `∇_{d/dX}(X) = 1 + X` (not `1 - X`, `X` or `1`).
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
theorem gmOperEigensheaf_X :
    gmOperEigensheaf toPicA1 toPicA1_closed 1 derivative' X = 1 + X := by
  simp [gmOperEigensheaf, Derivation.twistedConnection, toPicA1, dX]

variable {k R Ω : Type*} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup Ω] [Module k Ω]

/-- The trivial oper `ν = 0` gives the trivial line bundle with `∇ = d`.
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
theorem gmOperEigensheaf_zero (toPic : Ω →ₗ[k] Derivation k R R →ₗ[R] R)
    (hclosed : ∀ (ν : Ω) (ξ ζ : Derivation k R R),
      ξ (toPic ν ζ) - ζ (toPic ν ξ) - toPic ν ⁅ξ, ζ⁆ = 0)
    (ξ : Derivation k R R) : gmOperEigensheaf toPic hclosed 0 ξ = (ξ : R →ₗ[k] R) := by
  ext f; simp [gmOperEigensheaf, Derivation.twistedConnection]

/-- The curvature of `d + ω` is `dω`:
`∇_ξ ∇_ζ f - ∇_ζ ∇_ξ f - ∇_{[ξ, ζ]} f = (ξ(ω ζ) - ζ(ω ξ) - ω [ξ, ζ]) f`.
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
theorem twistedConnection_curvature (ω : Derivation k R R →ₗ[R] R) (ξ ζ : Derivation k R R)
    (f : R) :
    Derivation.twistedConnection ω ξ (Derivation.twistedConnection ω ζ f) -
        Derivation.twistedConnection ω ζ (Derivation.twistedConnection ω ξ f) -
        Derivation.twistedConnection ω ⁅ξ, ζ⁆ f =
      (ξ (ω ζ) - ζ (ω ξ) - ω ⁅ξ, ζ⁆) * f := by
  simp only [Derivation.twistedConnection, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    Derivation.coeFn_coe, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_add,
    Derivation.leibniz, Derivation.commutator_apply]
  ring

/-- `F_E` is flat: `∇_ξ ∇_ζ - ∇_ζ ∇_ξ - ∇_{[ξ, ζ]} = 0`, since `ν̃` is closed.
Catalogue: rt-con-hecke-eigensheaf-oper-g-m-invariant-1-form. -/
theorem gmOperEigensheaf_flat (toPic : Ω →ₗ[k] Derivation k R R →ₗ[R] R)
    (hclosed : ∀ (ν : Ω) (ξ ζ : Derivation k R R),
      ξ (toPic ν ζ) - ζ (toPic ν ξ) - toPic ν ⁅ξ, ζ⁆ = 0)
    (ν : Ω) (ξ ζ : Derivation k R R) (f : R) :
    gmOperEigensheaf toPic hclosed ν ξ (gmOperEigensheaf toPic hclosed ν ζ f) -
        gmOperEigensheaf toPic hclosed ν ζ (gmOperEigensheaf toPic hclosed ν ξ f) -
        gmOperEigensheaf toPic hclosed ν ⁅ξ, ζ⁆ f = 0 := by
  rw [gmOperEigensheaf, twistedConnection_curvature, hclosed, zero_mul]

end Eigensheaf

section Whittaker

variable {Shv QC QCN : Type*} [Category Shv] [Category QC] [MonoidalCategory QC] [Category QCN]
  (nilp : ObjectProperty Shv) (Ξ : QC ⥤ QCN) (L : nilp.FullSubcategory ≌ QCN)

/-- `F_O` co-represents `M ↦ Hom(O, 𝕃 M) = Γ(Loc, 𝕃 M)`: `Hom(F_O, M) ≃ Hom(Ξ 𝒪, 𝕃 M)`.
Catalogue: rt-def-f-o-nilpotent-whittaker-sheaf. -/
theorem nilpotentWhittakerSheaf_homEquiv (M : nilp.FullSubcategory) :
    Nonempty ((nilpotentWhittakerSheaf nilp Ξ L ⟶ M) ≃ (Ξ.obj (𝟙_ QC) ⟶ L.functor.obj M)) :=
  ⟨L.symm.toAdjunction.homEquiv _ _⟩

/-- The spectral image of `F_O` is the structure sheaf: `𝕃(F_O) ≅ Ξ 𝒪`.
Catalogue: rt-def-f-o-nilpotent-whittaker-sheaf. -/
theorem nilpotentWhittakerSheaf_spectral :
    Nonempty (L.functor.obj (nilpotentWhittakerSheaf nilp Ξ L) ≅ Ξ.obj (𝟙_ QC)) :=
  ⟨L.counitIso.app _⟩

/-- Degenerate case: if the structure sheaf `Ξ 𝒪` is zero, so is `F_O`.
Catalogue: rt-def-f-o-nilpotent-whittaker-sheaf. -/
theorem nilpotentWhittakerSheaf_isZero (h : Limits.IsZero (Ξ.obj (𝟙_ QC))) :
    Limits.IsZero (nilpotentWhittakerSheaf nilp Ξ L) :=
  Limits.IsZero.of_full_of_faithful_of_isZero L.functor _ (h.of_iso (L.counitIso.app _))

end Whittaker

/-- Concrete case: for `Shv = QC = QCN = ModuleCat k`, `Ξ = 𝟭`, `nilp = ⊤` and `𝕃` the
equivalence of the full subcategory `⊤` with `ModuleCat k`, `F_O` is `k`.
Catalogue: rt-def-f-o-nilpotent-whittaker-sheaf. -/
theorem nilpotentWhittakerSheaf_moduleCat (k : Type) [CommRing k] :
    Nonempty ((nilpotentWhittakerSheaf (⊤ : ObjectProperty (ModuleCat.{0} k)) (𝟭 _)
      (ObjectProperty.topEquivalence _)).obj ≅ ModuleCat.of k k) :=
  ⟨Iso.refl _⟩

section Families

/-- Families of `ℚ`-vector spaces on the discrete space `Y`. -/
abbrev Fam (Y : Type) : Type 1 := Discrete Y ⥤ ModuleCat.{0} ℚ

/-- The map of discrete categories induced by a map of sets. -/
def incl {Y Z : Type} (f : Y ⟶ Z) : Discrete Y ⥤ Discrete Z :=
  Discrete.functor fun y => Discrete.mk (f y)

/-- `incl (𝟙 Y) ≅ 𝟭`. -/
def inclId (Y : Type) : incl (𝟙 Y) ≅ 𝟭 (Discrete Y) :=
  Discrete.natIso fun _ => Iso.refl _

/-- `incl (f ≫ g) ≅ incl f ⋙ incl g`. -/
def inclComp {Y Z W : Type} (f : Y ⟶ Z) (g : Z ⟶ W) : incl (f ≫ g) ≅ incl f ⋙ incl g :=
  Discrete.natIso fun _ => Iso.refl _

/-- Restriction `f^* = f^!` of families along `f`. -/
def pb {Y Z : Type} (f : Y ⟶ Z) : Fam Z ⥤ Fam Y :=
  (Functor.whiskeringLeft _ _ _).obj (incl f)

/-- Pushforward `f_*` of families: the right Kan extension, `(f_* M)_z = ∏_{f y = z} M_y`. -/
def pf {Y Z : Type} (f : Y ⟶ Z) : Fam Y ⥤ Fam Z :=
  (incl f).ran

/-- `f^* ⊣ f_*`. -/
def pbAdj {Y Z : Type} (f : Y ⟶ Z) : pb f ⊣ pf f :=
  (incl f).ranAdjunction _

/-- `(𝟙 Y)^* ≅ 𝟭`. -/
def pbId (Y : Type) : pb (𝟙 Y) ≅ 𝟭 (Fam Y) :=
  (Functor.whiskeringLeft _ _ _).mapIso (inclId Y) ≪≫ Functor.whiskeringLeftObjIdIso

/-- `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
def pbComp {Y Z W : Type} (f : Y ⟶ Z) (g : Z ⟶ W) : pb (f ≫ g) ≅ pb g ⋙ pb f :=
  (Functor.whiskeringLeft _ _ _).mapIso (inclComp f g) ≪≫
    Functor.whiskeringLeftObjCompIso _ _

/-- `(𝟙 Y)_* ≅ 𝟭`, by uniqueness of right adjoints. -/
def pfId (Y : Type) : pf (𝟙 Y) ≅ 𝟭 (Fam Y) :=
  ((pbAdj (𝟙 Y)).ofNatIsoLeft (pbId Y)).rightAdjointUniq Adjunction.id

/-- `(f ≫ g)_* ≅ f_* ⋙ g_*`, by uniqueness of right adjoints. -/
def pfComp {Y Z W : Type} (f : Y ⟶ Z) (g : Z ⟶ W) : pf (f ≫ g) ≅ pf f ⋙ pf g :=
  ((pbAdj (f ≫ g)).ofNatIsoLeft (pbComp f g)).rightAdjointUniq ((pbAdj g).comp (pbAdj f))

/-- `QC(Y)`: families of `ℚ`-vector spaces on `Y`, with hom-universe lifted to `1`. -/
abbrev QCFam (Y : Type) : Type 1 := ULiftHom.{1} (Fam Y)

/-- A functor of families, transported to the hom-lifted categories. -/
def famLift {Y Z : Type} (F : Fam Y ⥤ Fam Z) : QCFam Y ⥤ QCFam Z :=
  ULiftHom.down ⋙ F ⋙ ULiftHom.up

/-- `famLift` on natural isomorphisms. -/
def famLiftIso {Y Z : Type} {F G : Fam Y ⥤ Fam Z} (e : F ≅ G) : famLift F ≅ famLift G :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight e _)

/-- `famLift 𝟭 ≅ 𝟭`. -/
def famLiftId (Y : Type) : famLift (𝟭 (Fam Y)) ≅ 𝟭 (QCFam Y) :=
  NatIso.ofComponents (fun _ => Iso.refl _)

/-- `famLift (F ⋙ G) ≅ famLift F ⋙ famLift G`. -/
def famLiftComp {Y Z W : Type} (F : Fam Y ⥤ Fam Z) (G : Fam Z ⥤ Fam W) :
    famLift (F ⋙ G) ≅ famLift F ⋙ famLift G :=
  NatIso.ofComponents (fun _ => Iso.refl _)

/-- `𝔾_m = ℚˣ`, as a commutative monoid object of `Type`. -/
def gmRat : CommMon (Type) :=
  CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℚˣ)

/-- The shearing formalism of families of `ℚ`-vector spaces on discrete spaces, `𝔾_m = ℚˣ`:
`QC(Y) = ∏_{y ∈ Y} Vect_ℚ`, `f^!` restriction, `f_*` fibrewise product (right adjoint of `f^!`),
`ω_Y` the constant family `ℚ`, sheared categories those of the underlying sets (the classical,
underived model, in which the shear is invisible), and Example 6.3.8's `QC(Y)^♮ ≃ QC(Y)` the
identity for the trivial action.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.6.4, eq. (11.27)-(11.28); Example 6.3.8.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
def familiesShearing : ShearingFormalism.{1} (Type) gmRat where
  D Y := QCFam Y.X
  upperShriek f := famLift (pb f.hom)
  pushStar f := famLift (pf f.hom)
  dualizing _ := ULiftHom.objUp ((Functor.const _).obj (ModuleCat.of ℚ ℚ))
  upperShriekId Y := famLiftIso (pbId Y.X) ≪≫ famLiftId Y.X
  upperShriekComp f g := famLiftIso (pbComp f.hom g.hom) ≪≫ famLiftComp _ _
  pushStarId Y := famLiftIso (pfId Y.X) ≪≫ famLiftId Y.X
  pushStarComp f g := famLiftIso (pfComp f.hom g.hom) ≪≫ famLiftComp _ _
  upperShriekDualizing _ := Iso.refl _
  QC Y := QCFam Y
  trivialEquiv _ := CategoryTheory.Equivalence.refl

/-- The model is not degenerate: `f^!` of a family is its restriction, `(f^! M)_y = M_{f y}`. -/
theorem familiesShearing_upperShriek_obj {Y Z : Mod (Type) gmRat.X} (f : Y ⟶ Z)
    (M : familiesShearing.D Z) (y : Y.X) :
    (((familiesShearing.upperShriek f).obj M : Fam Y.X).obj ⟨y⟩) =
      (M : Fam Z.X).obj ⟨f.hom y⟩ :=
  rfl

/-- `ℚˣ` acting on itself by multiplication. -/
abbrev gmReg : Mod (Type) gmRat.X :=
  Mod.regular gmRat.X

/-- The squaring `ℚˣ → ℚˣ`, `t ↦ t²`, equivariant from the regular action to the squaring
action: `(s t)² = s² t²`. -/
def squaring : gmReg ⟶ (Mod.squareRestrict gmRat).obj gmReg where
  hom := MonObj.square gmRat.X
  isModHom := ⟨by ext ⟨s, t⟩; exact mul_mul_mul_comm s t s t⟩

/-- `2 ∈ ℚˣ`. -/
def two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- Concrete value of the sheared pullback: for `Ψ_C = τ ∘ ψ` with `ψ = 𝟙` and `τ` the squaring
of `ℚˣ`, `((Ψ_C)^!_♮ M)_2 = M_4`.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem shearedPullback_familiesShearing_two (M : familiesShearing.D ((Mod.squareRestrict
    gmRat).obj gmReg)) :
    ((shearedPullback familiesShearing (𝟙 gmReg) squaring).obj M : Fam ℚˣ).obj ⟨two⟩ =
      (M : Fam ℚˣ).obj ⟨Units.mk0 4 four_ne_zero⟩ :=
  congrArg (fun t => (M : Fam ℚˣ).obj ⟨t⟩)
    (Units.ext (show ((two * two : ℚˣ) : ℚ) = 4 by norm_num [two]))

/-- The point `true : pt → {true, false}`, equivariant for the trivial actions. -/
def ptTrue : Mod.trivialAction ⟨gmRat.X⟩ PUnit ⟶ Mod.trivialAction ⟨gmRat.X⟩ Bool where
  hom := TypeCat.ofHom fun _ => true
  isModHom := ⟨rfl⟩

/-- The object `(pt, 𝟙)` of the index category of `(ptTrue_* M)_true`. -/
abbrev ptTrueArrow : StructuredArrow (⟨true⟩ : Discrete Bool) (incl ptTrue.hom) :=
  StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (𝟙 _)

/-- The index category of `(ptTrue_* M)_true` has the initial object `(pt, 𝟙)`. -/
def ptTrueIsInitial : Limits.IsInitial ptTrueArrow :=
  Limits.IsInitial.ofUniqueHom
    (fun _ => StructuredArrow.homMk (Discrete.eqToHom rfl)
      (Subsingleton.elim _ _))
    (fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _))

/-- Concrete value of the sheared pushforward: along `q : pt → {true, false}` with value `true`
(trivial actions), `(q_{*,♮} M)_true` is the product over the one-point fibre, `M_pt`.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem shearedPushforward_familiesShearing_true (M : Fam PUnit) :
    Nonempty ((((shearedPushforward familiesShearing ptTrue).obj M : QCFam Bool) :
      Fam Bool).obj ⟨true⟩ ≅ M.obj ⟨PUnit.unit⟩) := by
  let F := StructuredArrow.proj (⟨true⟩ : Discrete Bool) (incl ptTrue.hom) ⋙ M
  exact ⟨(incl ptTrue.hom).ranObjObjIsoLimit M ⟨true⟩ ≪≫
    @asIso _ _ _ _ (Limits.limit.π F ptTrueArrow) (Limits.isIso_π_of_isInitial ptTrueIsInitial F)⟩

/-- Degenerate case: for `q = 𝟙` on a space with the trivial action, the sheared pushforward is
the identification `QC^!(Y)^♮ ≃ QC^!(Y)` of Example 6.3.8.
Catalogue: rt-con-composite-map-c-loc-x-1-1-induced-sheared-functors. -/
theorem shearedPushforward_familiesShearing_id (Y : Type) :
    Nonempty (shearedPushforward familiesShearing (𝟙 (Mod.trivialAction ⟨gmRat.X⟩ Y)) ≅
      (familiesShearing.trivialEquiv Y).functor) :=
  ⟨Functor.isoWhiskerRight (familiesShearing.pushStarId _) _ ≪≫ Functor.leftUnitor _⟩

end Families

end GeometricLanglands.ShearingSanity
