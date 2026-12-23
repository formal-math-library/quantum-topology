import Canon.RepresentationTheory.GeometricLanglands.BunG.DeterminantLine
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry Pseudofunctor

attribute [-instance]
  CoGrothendieck.categoryStruct

namespace RT.Witnesses.RepresentationTheory
namespace GeometricLanglands.BunG.DeterminantLine

section Const

variable {B : Type*} [Category B]
  (P : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, w})
  {o : B} (s : 𝟭 B ⟶ (Functor.const B).obj o)
  (A : P.obj ⟨op o⟩)

/-- Naturality of `s`, read in the locally discrete bicategory on `Bᵒᵖ`. -/
lemma toLoc_comp_eq {x y : B} (g : x ⟶ y) :
    (s.app y).op.toLoc ≫ g.op.toLoc = (s.app x).op.toLoc := by
  have tri : g ≫ s.app y = s.app x := by simpa using s.naturality g
  rw [← Quiver.Hom.comp_toLoc]
  exact congrArg (fun k : x ⟶ o => k.op.toLoc) tri

/-- The section `x ↦ (x, s_x^* A)` of `∫ᶜ P` obtained by pulling `A` back along every
`s_x`; its action on morphisms is the coherence isomorphism `s_x^* A ≅ g^* s_y^* A` of `P`. -/
def constSection :
    B ⥤ CoGrothendieck P where
  obj x := ⟨x, (P.map (s.app x).op.toLoc).toFunctor.obj A⟩
  map {x y} g :=
    ⟨g, (P.mapComp' (s.app y).op.toLoc g.op.toLoc (s.app x).op.toLoc
      (toLoc_comp_eq s g)).hom.toNatTrans.app A⟩
  map_id x := by
    ext
    · rfl
    simp [CategoryTheory.Pseudofunctor.mapComp'_comp_id_hom_app]
  map_comp g k := by
    ext
    · rfl
    simp only [eqToHom_refl, CoGrothendieck.categoryStruct_comp_fiber]
    rw [P.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc (s.app _).op.toLoc
      k.op.toLoc g.op.toLoc (s.app _).op.toLoc (k.op.toLoc ≫ g.op.toLoc) (s.app _).op.toLoc
      (toLoc_comp_eq s k) rfl (toLoc_comp_eq s g) A]
    simp [CategoryTheory.Pseudofunctor.mapComp'_eq_mapComp]

/-- The fibre component of every morphism in the image of `constSection` is
invertible. -/
instance isIso_constSection_fiber {x y : B} (g : x ⟶ y) :
    IsIso ((constSection P s A).map g).fiber :=
  inferInstanceAs (IsIso ((P.mapComp' (s.app y).op.toLoc g.op.toLoc (s.app x).op.toLoc
    (toLoc_comp_eq s g)).hom.toNatTrans.app A))

/-- The tautological morphism `(x, s_x^* A) → (o, A)` over `s_x`; its fibre component is
an identity. -/
def toVertex (x : B) : (constSection P s A).obj x ⟶ (⟨o, A⟩ : CoGrothendieck P) :=
  ⟨s.app x, 𝟙 _⟩

instance isIso_toVertex_fiber (x : B) : IsIso (toVertex P s A x).fiber :=
  inferInstanceAs (IsIso (𝟙 _))

@[reassoc]
lemma map_toVertex {x y : B} (g : x ⟶ y) :
    (constSection P s A).map g ≫ toVertex P s A y = toVertex P s A x := by
  ext
  · have tri : g ≫ s.app y = s.app x := by simpa using s.naturality g
    exact tri
  · simp only [toVertex, constSection, CoGrothendieck.categoryStruct_comp_fiber,
      Pseudofunctor.mapComp']
    simp only [Category.assoc, Cat.Hom₂.comp_app, Iso.trans_hom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp,
      Cat.Hom.hom_inv_id_toNatTrans_app]
    simp only [eqToIso.hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_eqToHom]
    erw [Category.id_comp]
    simp only [Category.comp_id]
    exact Cat.eqToHom_app _ _ _ A

/-- Restricted along a functor `q : D ⥤ B`, the morphisms `toVertex` form a natural
transformation to the constant functor at `(o, A)`. -/
def toVertexNat {D : Type*} [Category D] (q : D ⥤ B) :
    q ⋙ constSection P s A ⟶ (Functor.const D).obj (⟨o, A⟩ : CoGrothendieck P) where
  app d := toVertex P s A (q.obj d)
  naturality _ _ g := (map_toVertex P s A (q.map g)).trans (Category.comp_id _).symm

/-- A morphism `k : A ⟶ A'` in the fibre at `o`, seen in the total category as a morphism
`(o, A) → (o, A')` over `𝟙 o`. -/
def vertexHom {A' : P.obj ⟨op o⟩} (k : A ⟶ A') :
    (⟨o, A⟩ : CoGrothendieck P) ⟶ ⟨o, A'⟩ :=
  ⟨𝟙 o, k ≫ (P.mapId ⟨op o⟩).inv.toNatTrans.app _⟩

/-- `toVertex` is strongly cartesian over `s_x`. -/
instance isStronglyCartesian_toVertex (x : B) :
    (CoGrothendieck.forget P).IsStronglyCartesian (s.app x) (toVertex P s A x) :=
  CoGrothendieck.isStronglyCartesian_homCartesianLift A (s.app x)

instance isHomLift_toVertex_vertexHom {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    (CoGrothendieck.forget P).IsHomLift (s.app x) (toVertex P s A x ≫ vertexHom P A k) :=
  IsHomLift.of_fac _ _ _ rfl rfl (by
    erw [eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm)

/-- The pullback `s_x^* k`, as a morphism `(x, s_x^* A) → (x, s_x^* A')` over `𝟙 x`: the
factorisation of `toVertex ≫ k` through the cartesian morphism `toVertex` for `A'`. -/
def fibreHom {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    (constSection P s A).obj x ⟶ (constSection P s A').obj x :=
  Functor.IsCartesian.map (CoGrothendieck.forget P) (s.app x) (toVertex P s A' x)
    (toVertex P s A x ≫ vertexHom P A k)

instance isHomLift_fibreHom {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    (CoGrothendieck.forget P).IsHomLift (𝟙 x) (fibreHom P s A k x) :=
  Functor.IsCartesian.map_isHomLift (CoGrothendieck.forget P) _ _ _

/-- The equation `s_x^* k ≫ toVertex = toVertex ≫ k`, which characterises `fibreHom`. -/
@[reassoc]
lemma fibreHom_toVertex {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    fibreHom P s A k x ≫ toVertex P s A' x = toVertex P s A x ≫ vertexHom P A k :=
  Functor.IsCartesian.fac _ _ _ _

/-- The base component of `fibreHom` is `𝟙 x`, so `fibreHom` is vertical. -/
lemma fibreHom_base {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    (fibreHom P s A k x).base = 𝟙 x := by
  have lifts := isHomLift_fibreHom P s A k x
  have onBase := IsHomLift.fac' (CoGrothendieck.forget P) (𝟙 x) (fibreHom P s A k x)
  simp only [Category.id_comp, eqToHom_trans] at onBase
  exact onBase.trans (eqToHom_refl _ _)

/-- Functoriality in `A` of the section `x ↦ (x, s_x^* A)`: each `k : A ⟶ A'` induces a
vertical transformation of sections. -/
def constSectionMap {A' : P.obj ⟨op o⟩} (k : A ⟶ A') :
    constSection P s A ⟶ constSection P s A' where
  app x := fibreHom P s A k x
  naturality x y g := by
    -- The two composites both lie over `g`; test them against the cartesian map `toVertex`.
    have liftA : Functor.IsHomLift (CoGrothendieck.forget P) g ((constSection P s A).map g) :=
      IsHomLift.map (p := CoGrothendieck.forget P) ((constSection P s A).map g)
    have liftA' : Functor.IsHomLift (CoGrothendieck.forget P) g ((constSection P s A').map g) :=
      IsHomLift.map (p := CoGrothendieck.forget P) ((constSection P s A').map g)
    have liftx := isHomLift_fibreHom P s A k x
    have lifty := isHomLift_fibreHom P s A k y
    have liftTop := IsHomLift.comp_lift_id_right' (CoGrothendieck.forget P) g
      ((constSection P s A).map g) y (fibreHom P s A k y)
    have liftBot := IsHomLift.comp_lift_id_left' (CoGrothendieck.forget P) x
      (fibreHom P s A k x) g ((constSection P s A').map g)
    refine Functor.IsStronglyCartesian.ext (CoGrothendieck.forget P) (s.app y)
      (toVertex P s A' y) g ?_
    rw [Category.assoc, fibreHom_toVertex, map_toVertex_assoc, Category.assoc, map_toVertex,
      fibreHom_toVertex]

@[simp]
lemma constSectionMap_app_base {A' : P.obj ⟨op o⟩} (k : A ⟶ A') (x : B) :
    ((constSectionMap P s A k).app x).base = 𝟙 x :=
  fibreHom_base P s A k x

end Const

section Unit

variable {K : Scheme.{u}}

/-- The structure morphisms `U → K`, as a natural transformation from the identity of
`Sch/K` to the constant functor at its terminal object `K`. -/
def toTerminal (K : Scheme.{u}) :
    𝟭 (Over K) ⟶ (Functor.const (Over K)).obj (Over.mk (𝟙 K)) where
  app U := Over.homMk U.hom
  naturality _ _ q := by ext; simp

/-- The structure sheaf of `K ×_K K`, as an object of the fibre of `relativeModules (𝟙 K)`
at the terminal object `K`. -/
abbrev unitOnS (K : Scheme.{u}) :
    (relativeModules (𝟙 K)).obj ⟨op (Over.mk (𝟙 K))⟩ :=
  SheafOfModules.unit
    ((Over.pullback (𝟙 K)).obj (Over.mk (𝟙 K))).left.ringCatSheaf

/-- For `q : D ⥤ Sch/K`, the cartesian module sending `d` to the pullback of `𝒪_K` along
the structure map `q d → K`. -/
def unitModule {D : Type*} [Category D] (q : D ⥤ Over K) : CartesianModule q where
  functor := q ⋙ constSection (relativeModules (𝟙 K)) (toTerminal K) (unitOnS K)
  functor_forget := rfl
  cartesian g := isIso_constSection_fiber _ _ _ (q.map g)

/-- The cartesian maps `(q d → K)^* 𝒪_K → 𝒪_K` exhibit `unitModule q` as constant with
value `𝒪_K`. -/
def unitConstant {D : Type*} [Category D] (q : D ⥤ Over K) : (unitModule q).Constant where
  line := unitOnS K
  toConst := toVertexNat (relativeModules (𝟙 K)) (toTerminal K) (unitOnS K) q
  cartesian d := isIso_toVertex_fiber _ _ _ (q.obj d)

section Quasicoherent

variable {V W : Scheme.{u}}

/-- The preimage functor on opens is final, since the whole space `⊤` gives a terminal
object in each of the categories of structured arrows involved. -/
instance opensMap_final (j : V ⟶ W) :
    (TopologicalSpace.Opens.map j.base).Final :=
  ⟨fun _ => isConnected_of_isTerminal _ <|
    IsTerminal.ofUniqueHom
      (Y := StructuredArrow.mk (Y := ⊤) (homOfLE le_top))
      (fun _ => StructuredArrow.homMk (homOfLE le_top)
        (Subsingleton.elim _ _))
      fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩

instance pushforward_isRightAdjoint (j : V ⟶ W) :
    (SheafOfModules.pushforward.{u} j.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).isRightAdjoint

/-- The structure sheaf of a scheme is free of rank one, hence quasi-coherent. -/
theorem isQuasicoherent_unit (V : Scheme.{u}) :
    SheafOfModules.IsQuasicoherent (R := V.ringCatSheaf) (SheafOfModules.unit V.ringCatSheaf) := by
  have freeCase : SheafOfModules.IsQuasicoherent (R := V.ringCatSheaf)
      (SheafOfModules.free (R := V.ringCatSheaf) PUnit.{u + 1}) := inferInstance
  exact (SheafOfModules.isQuasicoherent V.ringCatSheaf).prop_of_iso
    (coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit V.ringCatSheaf)) freeCase

/-- The canonical map `j^* 𝒪_W ⟶ 𝒪_V`, which the next instance proves invertible. -/
def pullbackUnitHom (j : V ⟶ W) :
    (Scheme.Modules.pullback j).obj (SheafOfModules.unit W.ringCatSheaf) ⟶
      SheafOfModules.unit V.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit j.toRingCatSheafHom

instance (j : V ⟶ W) : IsIso (pullbackUnitHom j) := by
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- The isomorphism `j^* 𝒪_W ≅ 𝒪_V` between the pulled back structure sheaf and the
structure sheaf. -/
def pullbackUnitIso (j : V ⟶ W) :
    (Scheme.Modules.pullback j).obj (SheafOfModules.unit W.ringCatSheaf) ≅
      SheafOfModules.unit V.ringCatSheaf :=
  asIso (pullbackUnitHom j)

end Quasicoherent

/-- The value `(U → K)^* 𝒪_K` of `unitModule` over an object `U` of `Sch/K` is
quasi-coherent. -/
theorem isQuasicoherent_unitFibre (U : Over K) :
    SheafOfModules.IsQuasicoherent (R := ((Over.pullback (𝟙 K)).obj U).left.ringCatSheaf)
      (((relativeModules (𝟙 K)).map ((toTerminal K).app U).op.toLoc).toFunctor.obj
        (unitOnS K)) := by
  have e := pullbackUnitIso ((Over.pullback (𝟙 K)).map (Over.homMk U.hom :
    U ⟶ Over.mk (𝟙 K))).left
  refine (SheafOfModules.isQuasicoherent
    ((Over.pullback (𝟙 K)).obj U).left.ringCatSheaf).prop_of_iso e.symm ?_
  exact isQuasicoherent_unit _

/-- The structure sheaf as a crystal on `Bun_Γ`, that is, as a module on `Bun_Γ^dR`. -/
def unitCrystal {E : Scheme.{u}} (r : E ⟶ K) (Γ : Over E) [GrpObj Γ] : Bun.Crystal r Γ where
  toCartesianModule :=
    unitModule Bun.DeRham.toBase
  isQuasicoherent d := isQuasicoherent_unitFibre d.base

/-- An endomorphism `k` of `𝒪_K` induces an endomorphism of the crystal `𝒪` on `Bun_Γ`,
given on the fibre `𝒪_{E_U}` by the pullback `(U → K)^* k`. -/
def unitCrystalHom {E : Scheme.{u}} (r : E ⟶ K) (Γ : Over E) [GrpObj Γ]
    (k : unitOnS K ⟶ unitOnS K) : Bun.Crystal.Hom (unitCrystal r Γ) (unitCrystal r Γ) where
  hom :=
    Functor.whiskerLeft Bun.DeRham.toBase
      (constSectionMap (relativeModules (𝟙 K)) (toTerminal K) (unitOnS K) k)
  over := by
    refine NatTrans.ext (funext fun d => ?_)
    rw [eqToHom_app]
    have hd := constSectionMap_app_base (relativeModules (𝟙 K)) (toTerminal K) (unitOnS K) k d.base
    exact hd.trans (eqToHom_refl _ _).symm

end Unit

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
variable (G Y : C) [GrpObj G]

/-- `G` acts on `G ⊗ Y` by left multiplication on the first factor and trivially on the
second. -/
abbrev leftModObj :
    ModObj G (G ⊗ Y) where
  smul := (α_ G G Y).inv ≫ μ ▷ Y
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftUnitor_hom, MonObj.mul_eq_mul,
      MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul, MonObj.comp_mul,
      mul_assoc]

attribute [local instance]
  leftModObj

/-- The left action on `G ⊗ Y`, written out. -/
lemma left_smul :
    ModObj.smul (M := G) (X := G ⊗ Y) = (α_ G G Y).inv ≫ μ ▷ Y :=
  rfl

/-- The left action does not change the `Y`-coordinate. -/
lemma left_smul_snd : ModObj.smul (M := G) (X := G ⊗ Y) ≫ snd G Y =
    snd G (G ⊗ Y) ≫ snd G Y := by
  simp [left_smul]

/-- The map `(g, h, y) ↦ ((g h, y), (h, y))` to the fibre product over `Y` is an
isomorphism: one recovers `g` by dividing the first `G`-coordinate by the second. -/
lemma isIso_left_shear
    [HasPullbacks C] : IsIso (pullback.lift
      (ModObj.smul (M := G) (X := G ⊗ Y)) (snd G (G ⊗ Y)) (left_smul_snd G Y)) := by
  refine ⟨lift
      ((pullback.fst (snd G Y) (snd G Y) ≫ fst G Y)
        * (pullback.snd (snd G Y) (snd G Y) ≫ fst G Y)⁻¹)
      (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst,
      lift_snd, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
    simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, lift_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, left_smul]
    · simp [MonObj.mul_eq_mul, MonObj.comp_mul, left_smul]

variable {G Y}

/-- Right translation of `G ⊗ Y` by a morphism `m : Y → G`, that is, the map
`(g, y) ↦ (g m(y), y)`. -/
def rightMul (m : Y ⟶ G) : G ⊗ Y ⟶ G ⊗ Y :=
  lift (fst G Y * (snd G Y ≫ m)) (snd G Y)

@[reassoc (attr := simp)]
lemma rightMul_snd (m : Y ⟶ G) : rightMul m ≫ snd G Y = snd G Y :=
  lift_snd _ _

lemma rightMul_comp_inv (m : Y ⟶ G) : rightMul m ≫ rightMul m⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightMul, MonObj.comp_mul,
    GrpObj.comp_inv, mul_assoc]

instance (m : Y ⟶ G) : IsIso (rightMul m) := by
  refine ⟨rightMul m⁻¹, rightMul_comp_inv m, ?_⟩
  simpa using rightMul_comp_inv m⁻¹


/-- The left action of `G` on `G ⊗ Y` commutes with right multiplication. -/
lemma smul_rightMul (c : Y ⟶ G) :
    ModObj.smul (M := G) (X := G ⊗ Y) ≫ rightMul c =
      (G ◁ rightMul c) ≫ ModObj.smul (M := G) (X := G ⊗ Y) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [left_smul, rightMul,
    MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (c : Y ⟶ G) : IsModHom G (rightMul c) :=
  ⟨smul_rightMul c⟩

/-- The projection `Γ ×_S V → V` is surjective, being split by the unit section. -/
lemma surjective_snd {S : Scheme.{u}} (Γ V : Over S) [GrpObj Γ] :
    Surjective (snd Γ V).left := by
  rw [Over.snd_left]
  let unitSec : V.left ⟶ pullback Γ.hom V.hom :=
    pullback.lift (V.hom ≫ (η[Γ]).left) (𝟙 V.left)
      (by simp)
  have hsec : unitSec ≫ pullback.snd Γ.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have hsurj : Surjective (unitSec ≫ pullback.snd Γ.hom V.hom) := by
    rw [hsec]
    infer_instance
  exact Surjective.of_comp unitSec _

/-- For `Γ` flat and locally of finite presentation, the projection `Γ ×_S V → V` is a
`Γ`-torsor, the trivial one. -/
def trivialTorsor {S : Scheme.{u}} (Γ V : Over S) [GrpObj Γ]
    [Flat Γ.hom] [LocallyOfFinitePresentation Γ.hom] :
    Scheme.Torsor Γ V where
  tot := Γ ⊗ V
  proj := snd Γ V
  smul_proj := left_smul_snd Γ V
  isIso_act := isIso_left_shear Γ V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd Γ V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The field `ℚ`, as an object of commutative rings. -/
abbrev ringQ :
    CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The polynomial ring `ℚ[x]`, functions on the affine line. -/
abbrev ringA1 :
    CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ)

/-- The affine line `𝔸¹_ℚ` with its structure map to `Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the Hopf algebra of functions on `𝔾_m`. -/
abbrev ringGm :
    CommRingCat.{0} :=
  CommRingCat.of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ :
    Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance :
    GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have flatMap : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rw [Flat.SpecMap_iff]
    refine RingHom.flat_algebraMap_iff.mpr ?_
    infer_instance
  exact flatMap

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have fpMap : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (LaurentPolynomial ℚ)))) := by
    rewrite [LocallyOfFinitePresentation.SpecMap_iff]
    refine RingHom.finitePresentation_algebraMap.mpr ?_
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact fpMap

/-- `𝔾_m` base changed to the affine line, the group scheme `𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- Evaluation `ℚ[t, t⁻¹] → ℚ` at `t = 2`, that is, the rational point `2` of `𝔾_m`. -/
def evalTwo : ringGm ⟶ ringQ :=
  CommRingCat.ofHom <|
    LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)

/-- For `V` over `𝔸¹`, the `V`-point of `𝔾_m × 𝔸¹ → 𝔸¹` with constant value `2`. -/
def constTwo (V : Over (Spec ringA1)) :
    V ⟶ gmA1 :=
  Over.homMk
    (pullback.lift (V.hom ≫ affineLine ≫ Spec.map evalTwo) V.hom (by
      have hpt : Spec.map evalTwo ≫ gmQ.hom = 𝟙 _ := by
        change Spec.map evalTwo ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ _)) = _
        rewrite [← Spec.map_comp,
          ← Spec.map_id]
        congr 1
        ext q
        exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) q
      have hline : (affineLine ≫ Spec.map evalTwo) ≫ gmQ.hom = affineLine :=
        (Category.assoc _ _ _).trans
          ((congrArg (affineLine ≫ ·) hpt).trans (Category.comp_id _))
      exact (Category.assoc _ _ _).trans (congrArg (V.hom ≫ ·) hline)))
    (pullback.lift_snd _ _ _)

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT :
    Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The curve over the reduced test scheme, `X ×_S T_red = 𝔸¹_ℚ ×_ℚ (Spec ℚ)_red`. -/
abbrev curveRed :
    Over (Spec ringA1) :=
  (Over.pullback affineLine).obj (reductionOver baseT)

/-- The trivial torsor under `𝔾_m` over `X ×_S T_red`. -/
abbrev trivialGmRed :
    Scheme.Torsor gmA1 curveRed :=
  trivialTorsor gmA1 curveRed

/-- A point of the de Rham stack `Bun_{𝔾_m}^dR = Pic(X)^dR` over `T = Spec ℚ`, where `S = Spec ℚ`
and `X = 𝔸¹_ℚ`: the trivial `𝔾_m`-bundle `𝔾_m × 𝔸¹ → 𝔸¹`, given as the torsor
`𝔾_m × (X ×_S T_red) → X ×_S T_red` with `T_red = T`. -/
def gmDeRhamA1 :
    Bun.DeRham affineLine gmA1 where
  base := baseT
  torsor := trivialGmRed

attribute [local instance]
  leftModObj in
/-- The self-map of the trivial `𝔾_m`-torsor over `X ×_S T_red` that multiplies by `2`. -/
abbrev mulTwoRed :
    trivialGmRed.tot ⟶ trivialGmRed.tot :=
  rightMul (constTwo curveRed)

attribute [local instance]
  leftModObj in
/-- Scaling by `2`, `(g, x) ↦ (2g, x)`, on the trivial `𝔾_m`-bundle over `𝔸¹_ℚ`: an automorphism
in `Bun_{𝔾_m}^dR` lying over the identities of `T` and `T_red`. -/
def gmDeRhamA1MulTwo :
    Bun.DeRham.Hom gmDeRhamA1 gmDeRhamA1 where
  base := 𝟙 _
  red := 𝟙 _
  red_comm := by simp
  tot := mulTwoRed
  isModHom :=
    inferInstanceAs (IsModHom gmA1
      (rightMul (constTwo curveRed)))
  isPullback := by
    have scaleIso : IsIso (X := gmDeRhamA1.torsor.tot)
        (Y := gmDeRhamA1.torsor.tot) mulTwoRed :=
      inferInstanceAs (IsIso
        (rightMul (constTwo curveRed)))
    rw [CategoryTheory.Functor.map_id]
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    simp [gmDeRhamA1, trivialGmRed, trivialTorsor]

/-- For the curve `𝔸¹_ℚ → Spec ℚ`, the cartesian module `𝒪` on `Bun_{𝔾_m}^dR`: its value at
`(T, P)` is `𝒪_{X ×_S T}`, and its transition maps are `𝒪_{X_{T'}} ≅ f^* 𝒪_{X_T}`. -/
def unitModuleDeRhamA1 :
    CartesianModule
      (Bun.DeRham.toBase (p := affineLine) (𝒢 := gmA1)) :=
  unitModule _

/-- For the curve `𝔸¹_ℚ → Spec ℚ`, the structure sheaf of `Bun_{𝔾_m}` as a crystal, i.e. the
D-module `𝒪_{Pic(X)}`: the fibres `𝒪_{X ×_S T}` are quasi-coherent and the transition maps
cartesian. -/
def unitCrystalA1 :
    Bun.Crystal affineLine gmA1 :=
  unitCrystal affineLine gmA1

/-- The structure sheaf on `Bun_{𝔾_m}^dR` (for `𝔸¹_ℚ → Spec ℚ`) is constant with value `𝒪_S`,
through the cartesian maps `𝒪_{X_T} = (T → S)^* 𝒪_S → 𝒪_S`. -/
def unitConstantDeRhamA1 :
    unitModuleDeRhamA1.Constant :=
  unitConstant _

/-- Multiplication by `2` as an endomorphism of the crystal `𝒪` on `Bun_{𝔾_m}`, for the curve
`𝔸¹_ℚ → Spec ℚ`; on the fibre `𝒪_{X ×_S T}` it is the pullback `(T → S)^* (2 : 𝒪_S → 𝒪_S)`. -/
def unitCrystalA1MulTwo :
    Bun.Crystal.Hom unitCrystalA1 unitCrystalA1 :=
  unitCrystalHom affineLine gmA1 <|
    𝟙 _ + 𝟙 _

end GeometricLanglands.BunG.DeterminantLine
end RT.Witnesses.RepresentationTheory
