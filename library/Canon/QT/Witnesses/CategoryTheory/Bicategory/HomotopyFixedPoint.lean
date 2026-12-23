import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.Sanity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Instances.ZMod

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
open CategoryTheory.Bicategory.HomotopyFixedPointSanity

namespace QT.Witnesses.CategoryTheory.Bicategory.HomotopyFixedPoint

section Models

/-- The point `1` of the circle group `SO(2) = U(1)` as an object of `Π₂(SO(2))` (Definition 3.5;
`SO(2)` is the group of Section 4; Mathlib's `Circle`, the unit circle of `ℂ`, is `SO(2)`). -/
noncomputable def circleBasepoint : FundamentalTwoGroupoid Circle := ⟨1⟩

/-- The cyclic group of order two, discrete. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The trivial action of the discrete group `ℤ/2` on the bicategory `Cat` of small categories,
functors and natural transformations (Example 3.16 with `G = ℤ/2`, `C = Cat`). -/
def z2ActionCat : GroupAction Cat.{0, 0} Z2 := trivActionG Cat.{0, 0} Z2

/-- The one-object category `B(ℤ/2)`. -/
abbrev BZ2 : Cat.{0, 0} := Cat.of (SingleObj Z2)

/-- The homotopy fixed point of `z2ActionCat` on the category `B(ℤ/2)` (with the trivial action):
the constant functor `B(ℤ/2) ⥤ Cat` at `B(ℤ/2)` under (3.27) of Example 3.16. -/
def bz2FixedPoint : z2ActionCat.HomotopyFixedPoint := trivHfp Z2 BZ2

/-- The endofunctor of `B(ℤ/2)` collapsing every morphism to the identity. -/
def bz2Collapse : BZ2 ⟶ BZ2 := (SingleObj.mapHom Z2 Z2 1).toCatHom

/-- The 1-morphism of homotopy fixed points `B(ℤ/2) ⟶ B(ℤ/2)` over the collapsing functor (not an
identity 1-cell): Example 3.16 with `G = ℤ/2` non-trivial discrete, `C = Cat`, `ρ` trivial. -/
def bz2CollapseHom : GroupAction.HomotopyFixedPoint.Hom bz2FixedPoint bz2FixedPoint :=
  trivHom bz2Collapse

/-- The natural endo-transformation of `𝟭 B(ℤ/2)` with component the generator of `ℤ/2`
(natural because `ℤ/2` is commutative). -/
def centre : 𝟙 BZ2 ⟶ 𝟙 BZ2 :=
  NatTrans.toCatHom₂
    { app := fun _ => (Multiplicative.ofAdd 1 : Z2)
      naturality := fun _ _ f => mul_comm (Multiplicative.ofAdd (1 : ZMod 2)) f }

/-- The 2-morphism of homotopy fixed points on the identity 1-morphism of `B(ℤ/2)` given by the
central element of `ℤ/2` (a modification of `Fun(B(ℤ/2), Cat)` under (3.27)): Example 3.16 with
`G = ℤ/2` discrete, `C = Cat`, `ρ` trivial; its 2-cell is not an identity (`bz2Centre_ne`). -/
def bz2Centre : GroupAction.HomotopyFixedPoint.Hom₂
    (trivHom (G := Z2) (𝟙 BZ2) : GroupAction.HomotopyFixedPoint.Hom bz2FixedPoint bz2FixedPoint)
    (trivHom (𝟙 BZ2)) :=
  trivHom₂ centre

/-- The 2-morphism `bz2Centre` is not the identity 2-cell of `C`. -/
theorem bz2Centre_ne : bz2Centre.α ≠ 𝟙 _ := fun h => by
  have := congrArg (fun a : 𝟙 BZ2 ⟶ 𝟙 BZ2 => a.toNatTrans.app (SingleObj.star Z2)) h
  change (Multiplicative.ofAdd 1 : Z2) = 1 at this
  exact absurd this (by decide)

end Models

section SwapModels

/-- `ℤ/2` acting on `Bool`, the generator by negation. -/
def z2ActBool (g : Z2) (b : Bool) : Bool := if g = 1 then b else !b

lemma z2ActBool_mul (g h : Z2) (b : Bool) : z2ActBool h (z2ActBool g b) = z2ActBool (g * h) b := by
  revert g h b; decide

lemma z2ActBool_one (b : Bool) : z2ActBool 1 b = b := by
  revert b; decide

lemma z2ActBool_invol (g : Z2) (b : Bool) : z2ActBool g (z2ActBool g b) = b := by
  revert g b; decide

/-- Every element of `ℤ/2` is `1` or the generator. -/
lemma z2_cases (g : Z2) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g; decide

/-- The generator of `ℤ/2`. -/
abbrev z2Gen : Z2 := Multiplicative.ofAdd 1

/-- The discrete category on `Bool` as an object of `Cat`. -/
abbrev DBool : Cat.{0, 0} := Cat.of (Discrete Bool)

/-- The endofunctor of `Discrete Bool` by which `g : ℤ/2` acts. -/
def boolθ (g : Z2) : DBool ⟶ DBool :=
  (Discrete.functor fun b : Bool => (⟨z2ActBool g b⟩ : Discrete Bool)).toCatHom

lemma dBool_hom_eq {X Y : DBool} (f f' : X ⟶ Y) : f = f' :=
  (Discrete.instSubsingletonDiscreteHom (α := Bool) X Y).elim f f'

/-- 2-cells into `Discrete Bool` are unique. -/
lemma dBool_hom₂_eq {A : Cat.{0, 0}} {F G : A ⟶ DBool} (η η' : F ⟶ G) : η = η' := by
  ext X; exact dBool_hom_eq _ _

/-- Functors into `Discrete Bool` agreeing on objects are isomorphic. -/
def dBoolIso {A : Cat.{0, 0}} {F G : A ⟶ DBool}
    (h : ∀ a, F.toFunctor.obj a = G.toFunctor.obj a) : F ≅ G where
  hom := ⟨{ app := fun a => eqToHom (h a), naturality := fun _ _ _ => dBool_hom_eq _ _ }⟩
  inv := ⟨{ app := fun a => eqToHom (h a).symm, naturality := fun _ _ _ => dBool_hom_eq _ _ }⟩
  hom_inv_id := dBool_hom₂_eq _ _
  inv_hom_id := dBool_hom₂_eq _ _

/-- A path in the discrete group `ℤ/2` is constant. -/
lemma eq_of_path_z2 {g h : Z2} (γ : Path g h) : g = h := by
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rwa [γ.source, γ.target] at this

/-- The homotopy fixed point of the trivial `ℤ/2`-action on `Cat` at `Discrete Bool` with
`Θ_gen` the swap: the non-constant functor `B(ℤ/2) ⥤ Cat` at `Discrete Bool` (Example 3.16). The
laws hold because 2-cells into `Discrete Bool` are unique. -/
noncomputable def boolSwapFixedPoint : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint where
  obj := DBool
  θ := boolθ
  θ_mem g := ⟨boolθ g, ⟨dBoolIso fun b => by
      change (⟨b.as⟩ : Discrete Bool) = ⟨z2ActBool g (z2ActBool g b.as)⟩
      rw [z2ActBool_invol]⟩,
    ⟨dBoolIso fun b => by
      change (⟨z2ActBool g (z2ActBool g b.as)⟩ : Discrete Bool) = ⟨b.as⟩
      rw [z2ActBool_invol]⟩⟩
  θPath {g h} γ := dBoolIso fun b => by
    obtain rfl := eq_of_path_z2 γ; rfl
  θPath_track _ := dBool_hom₂_eq _ _
  θPath_refl _ := dBool_hom₂_eq _ _
  θPath_trans _ _ := dBool_hom₂_eq _ _
  θMul g h := dBoolIso fun b => by
    change (⟨z2ActBool h (z2ActBool g b.as)⟩ : Discrete Bool) = ⟨z2ActBool (g * h) b.as⟩
    rw [z2ActBool_mul]
  θOne := dBoolIso fun b => by
    change (⟨z2ActBool 1 b.as⟩ : Discrete Bool) = ⟨b.as⟩
    rw [z2ActBool_one]
  θMul_path _ _ := dBool_hom₂_eq _ _
  θMul_assoc _ _ _ := dBool_hom₂_eq _ _
  θMul_one_left _ := dBool_hom₂_eq _ _
  θMul_one_right _ := dBool_hom₂_eq _ _

/-- The fixed point `boolSwapFixedPoint` is not constant: `Θ_gen` (the swap) is not isomorphic to
`Θ_e`. -/
theorem boolSwapFixedPoint_θ_not_iso :
    ¬ Nonempty (boolSwapFixedPoint.θ z2Gen ≅ boolSwapFixedPoint.θ 1) := fun ⟨e⟩ => by
  have := Discrete.eq_of_hom (e.hom.toNatTrans.app (⟨true⟩ : Discrete Bool))
  exact absurd this (by decide)

/-- The constant functor `Discrete Bool ⥤ B(ℤ/2)`. -/
def boolToStar : DBool ⟶ BZ2 :=
  ((Functor.const (Discrete Bool)).obj (SingleObj.star Z2)).toCatHom

/-- The isomorphism of functors `Discrete Bool ⥤ B(ℤ/2)` sending every morphism to `1`,
with component `c b` at `b`. -/
def bz2Iso {F G : DBool ⟶ BZ2} (hF : ∀ {a a'} (φ : a ⟶ a'), F.toFunctor.map φ = 𝟙 _)
    (hG : ∀ {a a'} (φ : a ⟶ a'), G.toFunctor.map φ = 𝟙 _) (c : Bool → Z2) : F ≅ G where
  hom := ⟨{ app := fun a => (c a.as : Z2)
            naturality := fun a a' φ => by
              obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ)
              erw [hF, hG, Category.id_comp, Category.comp_id] }⟩
  inv := ⟨{ app := fun a => ((c a.as)⁻¹ : Z2)
            naturality := fun a a' φ => by
              obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ)
              erw [hF, hG, Category.id_comp, Category.comp_id] }⟩
  hom_inv_id := by
    ext a; exact inv_mul_cancel (c a.as)
  inv_hom_id := by
    ext a; exact mul_inv_cancel (c a.as)

/-- The 1-morphism of homotopy fixed points `boolSwapFixedPoint ⟶ B(ℤ/2)` (the constant fixed
point) over the constant functor, with `m_g` of component `g` at both objects (not a unitor); the
conditions (3.23)–(3.25) are checked by computation in `ℤ/2`. -/
noncomputable def boolParityHom :
    GroupAction.HomotopyFixedPoint.Hom boolSwapFixedPoint (trivHfp Z2 BZ2) where
  f := boolToStar
  m g := bz2Iso (fun _ => rfl) (fun _ => rfl) (fun _ => g)
  m_path {g h} γ := by
    obtain rfl := eq_of_path_z2 γ
    rcases z2_cases g with rfl | rfl <;> ext ⟨_ | _⟩ <;> rfl
  m_one := by
    ext ⟨_ | _⟩ <;> rfl
  m_mul g h := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      ext ⟨_ | _⟩ <;> rfl

/-- The condition (3.23) (the field `Hom.m_mul`) on data `(f, m)` between homotopy fixed points of
the trivial `ℤ/2`-action on `Cat`. -/
def HomMulLaw {x y : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint} (f : x.obj ⟶ y.obj)
    (m : ∀ g : Z2, f ≫ y.θ g ≅
      x.θ g ≫ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map f) : Prop :=
  ∀ g h : Z2, f ◁ (y.θMul g h).hom ≫ (m (g * h)).hom =
    (α_ _ _ _).inv ≫ (m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫
        ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp f (y.θ h)).inv ▷ _ ≫
        (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map₂ (m h).hom ▷ _ ≫
        ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫
        (α_ _ _ _).hom ≫
        (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map (x.θ h) ◁
          (((trivActionG Cat.{0, 0} Z2).tensorator g h).naturality f).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫
        (x.θMul g h).hom ▷ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor (g * h)).map f

/-- `HomMulLaw` is the field `m_mul` of every 1-morphism. -/
theorem homMulLaw_of_hom {x y : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint}
    (φ : GroupAction.HomotopyFixedPoint.Hom x y) : HomMulLaw φ.f φ.m :=
  φ.m_mul

/-- Data over `boolToStar` with `m_gen` of component the generator at `true` and `1` at
`false`. -/
noncomputable def boolBadM (g : Z2) : boolToStar ≫ (trivHfp Z2 BZ2).θ g ≅
    boolSwapFixedPoint.θ g ≫
      (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map boolToStar :=
  bz2Iso (fun _ => rfl) (fun _ => rfl) (fun b => if g = 1 then 1 else if b then z2Gen else 1)

/-- The component at `b` of a 2-cell between functors `Discrete Bool ⥤ B(ℤ/2)`, as an
element of `ℤ/2`. -/
def bz2Comp {F G : DBool ⟶ BZ2} (η : F ⟶ G) (b : Bool) : Z2 := η.toNatTrans.app ⟨b⟩

/-- (3.23) constrains the data of `boolParityHom`: over the same functor, `m_gen` with components
the generator and `1` violates it. -/
theorem not_homMulLaw_boolBadM :
    ¬ HomMulLaw (x := boolSwapFixedPoint) (y := trivHfp Z2 BZ2) boolToStar boolBadM := fun h => by
  have := congrArg (fun η => bz2Comp η true) (h z2Gen z2Gen)
  change (1 : Z2) = z2Gen at this
  exact absurd this (by decide)

/-- The 2-cell of `Cat` with component the generator at both objects. -/
def boolConstGen : boolToStar ⟶ boolToStar :=
  ⟨{ app := fun _ => (z2Gen : Z2), naturality := fun a a' φ => by
      obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ); rfl }⟩

/-- The 2-morphism of homotopy fixed points on `boolParityHom` with 2-cell the generator at both
objects (not an identity, `boolParityCentre_ne`); (3.26) is checked by computation in `ℤ/2`. -/
def boolParityCentre : GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom where
  α := boolConstGen
  comm g := by rcases z2_cases g with rfl | rfl <;> ext ⟨_ | _⟩ <;> rfl

/-- The 2-morphism `boolParityCentre` is not the identity 2-cell of `C`. -/
theorem boolParityCentre_ne : boolParityCentre.α ≠ 𝟙 _ := fun h => by
  have := congrArg (fun a : boolToStar ⟶ boolToStar => a.toNatTrans.app (⟨true⟩ : Discrete Bool)) h
  change (z2Gen : Z2) = 1 at this
  exact absurd this (by decide)

/-- (3.26) constrains the 2-cell: every 2-morphism `boolParityHom ⟶ boolParityHom` has the same
component at both objects, so a 2-cell of `Cat` with components the generator and `1` lifts to
none. -/
theorem hom₂_boolParity_α_const
    (a : GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom) :
    bz2Comp a.α true = bz2Comp a.α false := by
  have h : z2Gen * bz2Comp a.α true = bz2Comp a.α false * z2Gen :=
    congrArg (fun η => η.toNatTrans.app (⟨true⟩ : Discrete Bool)) (a.comm z2Gen)
  rw [mul_comm] at h
  exact mul_right_cancel h

end SwapModels

section SwapAction

/-- `g` acting on `F_h(b)` is `gh` acting on `b` (a left action). -/
lemma z2ActBool_comp (g h : Z2) (b : Bool) :
    z2ActBool g (z2ActBool h b) = z2ActBool (g * h) b := by
  revert g h b; decide

/-- The locally discrete bicategory on the discrete category `Bool`. -/
abbrev LBool : Type := LocallyDiscrete (Discrete Bool)

instance lBool_subsingleton_hom (a b : LBool) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ => rfl⟩

/-- 2-cells of `LBool` are unique. -/
lemma lBool_hom₂_eq {a b : LBool} {f g : a ⟶ b} (η η' : f ⟶ g) : η = η' :=
  (LocallyDiscrete.subsingleton2Hom f g).elim η η'

/-- The 1-cell `a ⟶ b` of `LBool` between objects with the same label. -/
def lBoolHom {a b : LBool} (h : a.as.as = b.as.as) : a ⟶ b := ⟨⟨⟨h⟩⟩⟩

/-- Parallel 1-cells of `LBool` are isomorphic. -/
def lBoolIso {a b : LBool} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- The pseudofunctor `LBool ⥤ᵖ LBool` relabelling the objects by `o`. -/
def lBoolRelabel (o : Bool → Bool) : LBool ⥤ᵖ LBool where
  obj a := ⟨⟨o a.as.as⟩⟩
  map f := lBoolHom (congrArg o (Discrete.eq_of_hom f.as))
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  map₂_id := by intros; exact lBool_hom₂_eq _ _
  map₂_comp := by intros; exact lBool_hom₂_eq _ _
  mapId _ := lBoolIso _ _
  mapComp _ _ := lBoolIso _ _
  map₂_whisker_left := by intros; exact lBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact lBool_hom₂_eq _ _
  map₂_associator := by intros; exact lBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact lBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact lBool_hom₂_eq _ _

variable {B : Type*} [Bicategory B]

/-- The strong transformation between pseudofunctors into `LBool` agreeing on labels. -/
def lBoolTrans {P Q : B ⥤ᵖ LBool} (h : ∀ a, (P.obj a).as.as = (Q.obj a).as.as) : P ⟶ Q where
  app a := lBoolHom (h a)
  naturality _ := lBoolIso _ _
  naturality_naturality := by intros; exact lBool_hom₂_eq _ _
  naturality_id := by intros; exact lBool_hom₂_eq _ _
  naturality_comp := by intros; exact lBool_hom₂_eq _ _

/-- Parallel strong transformations into `LBool` are isomorphic. -/
def lBoolModIso {P Q : B ⥤ᵖ LBool} (σ τ : P ⟶ Q) : σ ≅ τ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => lBoolIso _ _) (fun _ => lBool_hom₂_eq _ _)

/-- Every strong transformation into `LBool` is a pseudo-natural equivalence. -/
lemma lBool_mem_equivalenceClass {P Q : B ⥤ᵖ LBool} (σ : P ⟶ Q) :
    (equivalenceClass (B ⥤ᵖ LBool)).mem σ :=
  ⟨lBoolTrans fun a => (Discrete.eq_of_hom (σ.app a).as).symm, ⟨lBoolModIso _ _⟩,
    ⟨lBoolModIso _ _⟩⟩

/-- The relabelling by an involution is an equivalence of bicategories. -/
lemma lBoolRelabel_isEquivalence (o : Bool → Bool) (ho : ∀ b, o (o b) = b) :
    (lBoolRelabel o).IsEquivalence :=
  ⟨lBoolRelabel o,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩⟩

/-- 2-cells of `Aut(LBool)` are unique. -/
lemma autLBool_hom₂_eq {F F' : AutEquiv LBool} {σ τ : F ⟶ F'} (Γ Γ' : σ ⟶ τ) : Γ = Γ' := by
  apply InducedBicategory.Hom₂.ext
  apply Pith.hom₂_ext
  exact Pseudofunctor.StrongTrans.homCategory.ext fun _ => lBool_hom₂_eq _ _

/-- The 1-cell of `Aut(LBool)` given by a strong transformation. -/
def autLBoolHom {F F' : AutEquiv LBool} (σ : F.toPseudofunctor ⟶ F'.toPseudofunctor) :
    F ⟶ F' :=
  InducedBicategory.mkHom ⟨⟨σ, lBool_mem_equivalenceClass σ⟩⟩

/-- Parallel 1-cells of `Aut(LBool)` are isomorphic. -/
def autLBoolIso {F F' : AutEquiv LBool} (σ τ : F ⟶ F') : σ ≅ τ where
  hom := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  inv := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  hom_inv_id := autLBool_hom₂_eq _ _
  inv_hom_id := autLBool_hom₂_eq _ _

/-- `F_g`, the relabelling of `LBool` by `g : ℤ/2`, as an object of `Aut(LBool)`. -/
def swapAut (g : Z2) : AutEquiv LBool :=
  ⟨lBoolRelabel (z2ActBool g), lBoolRelabel_isEquivalence _ (z2ActBool_invol g)⟩

/-- The weak 2-functor `Π₂(ℤ/2) ⥤ᵖ Aut(LBool)`, `g ↦ F_g` (paths in the discrete group
`ℤ/2` are constant, so `ρ(γ)` is the unique transformation). -/
def swapRho : FundamentalTwoGroupoid Z2 ⥤ᵖ AutEquiv LBool where
  obj g := swapAut g.as
  map γ := autLBoolHom (lBoolTrans fun a => by
    change z2ActBool _ a.as.as = z2ActBool _ a.as.as
    rw [eq_of_path_z2 γ.as])
  map₂ _ := (autLBoolIso _ _).hom
  map₂_id := by intros; exact autLBool_hom₂_eq _ _
  map₂_comp := by intros; exact autLBool_hom₂_eq _ _
  mapId _ := autLBoolIso _ _
  mapComp _ _ := autLBoolIso _ _
  map₂_whisker_left := by intros; exact autLBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact autLBool_hom₂_eq _ _
  map₂_associator := by intros; exact autLBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact autLBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact autLBool_hom₂_eq _ _

/-- The action of the discrete group `ℤ/2` on the locally discrete bicategory on `Bool` in which
the generator swaps the two objects (`F_gen` is not the identity, `swapAction_gen`): `F_g` the
relabelling by `g`, and `χ`, `ι`, `tensoratorPath`, `ω`, `γ`, `δ` the unique cells; every law,
HTA1 and HTA2 included, holds because 2-cells of `LBool` are unique. The source has no
non-trivial example (its Example 3.16 is the trivial action). -/
def swapAction : GroupAction LBool Z2 where
  toPseudofunctor := swapRho
  tensorator g h := lBoolTrans fun a => z2ActBool_comp g h a.as.as
  tensorator_mem _ _ := lBool_mem_equivalenceClass _
  unitor := lBoolTrans fun a => (z2ActBool_one a.as.as).symm
  unitor_mem := lBool_mem_equivalenceClass _
  tensoratorPath _ _ := lBoolModIso _ _
  associativity _ _ _ _ := lBoolIso _ _
  leftUnitality _ _ := lBoolIso _ _
  rightUnitality _ _ := lBoolIso _ _
  tensoratorPath_track_left := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_track_right := by intros; exact lBool_hom₂_eq _ _
  associativity_naturality := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_trans := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_refl := by intros; exact lBool_hom₂_eq _ _
  associativity_path := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_path := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_path := by intros; exact lBool_hom₂_eq _ _
  associativity_assoc := by intros; exact lBool_hom₂_eq _ _
  associativity_unit := by intros; exact lBool_hom₂_eq _ _

/-- In `swapAction` the generator of `ℤ/2` sends the object `true` to `false`: `F_gen` is not the
identity. -/
theorem swapAction_gen :
    (actObj swapAction.toPseudofunctor z2Gen).obj ⟨⟨true⟩⟩ = ⟨⟨false⟩⟩ :=
  rfl

/-- A `ℤ/2`-action on `LocallyDiscrete (Discrete Bool)` whose generator moves an object. -/
theorem exists_groupAction_actObj_ne :
    ∃ ρ : GroupAction (LocallyDiscrete (Discrete Bool)) (Multiplicative (ZMod 2)),
      (actObj ρ.toPseudofunctor (Multiplicative.ofAdd 1)).obj ⟨⟨true⟩⟩ = ⟨⟨false⟩⟩ :=
  ⟨swapAction, swapAction_gen⟩

end SwapAction

noncomputable section CoherentAll

open unitInterval Path.Homotopy

variable {X : Type*} [TopologicalSpace X]

/-- The path in the path space underlying the 2-track of a homotopy (as in `toTrack`). -/
def trackPath {x y : X} {p q : Path x y} (H : p.Homotopy q) : Path p q where
  toFun t := ⟨H.toContinuousMap.curry t, H.source t, H.target t⟩
  continuous_toFun := continuous_induced_rng.2 H.toContinuousMap.curry.continuous
  source' := Path.ext (funext fun s => H.apply_zero s)
  target' := Path.ext (funext fun s => H.apply_one s)

theorem toTrack_eq {X : Type u} [TopologicalSpace X] {x y : X} {p q : Path x y}
    (H : p.Homotopy q) : H.toTrack = ⟦trackPath H⟧ := rfl

/-- Left whiskering `δ ↦ γ.trans δ` as a continuous map of path spaces. -/
def whL {x y z : X} (γ : Path x y) : C(Path y z, Path x z) :=
  ⟨fun δ => γ.trans δ, Path.continuous_trans.comp (continuous_const.prodMk continuous_id)⟩

/-- Right whiskering `γ ↦ γ.trans δ` as a continuous map of path spaces. -/
def whR {x y z : X} (δ : Path y z) : C(Path x y, Path x z) :=
  ⟨fun γ => γ.trans δ, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

/-- The reparametrisation of Mathlib's `Path.Homotopy.transAssoc`. -/
def assocParam (x : I × I) : I :=
  ⟨σ (σ x.1) * x.2 + σ x.1 * transAssocReparamAux x.2,
    show (σ (σ x.1) : ℝ) • (x.2 : ℝ) + (σ x.1 : ℝ) • transAssocReparamAux x.2 ∈ I from
      convex_Icc _ _ x.2.2 (transAssocReparamAux_mem_I x.2) (by unit_interval) (by unit_interval)
        (by simp)⟩

/-- The reparametrisation of Mathlib's `Path.Homotopy.transRefl`. -/
def transReflParam (x : I × I) : I :=
  ⟨σ (σ x.1) * x.2 + σ x.1 * transReflReparamAux x.2,
    show (σ (σ x.1) : ℝ) • (x.2 : ℝ) + (σ x.1 : ℝ) • transReflReparamAux x.2 ∈ I from
      convex_Icc _ _ x.2.2 (transReflReparamAux_mem_I x.2) (by unit_interval) (by unit_interval)
        (by simp)⟩

@[fun_prop]
theorem continuous_assocParam : Continuous assocParam :=
  Continuous.subtype_mk (by fun_prop) _

@[fun_prop]
theorem continuous_transReflParam : Continuous transReflParam :=
  Continuous.subtype_mk (by fun_prop) _

theorem transAssoc_apply' {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) (a : I × I) :
    transAssoc p q r a = p.trans (q.trans r) (assocParam a) := rfl

theorem transRefl_apply' {x y : X} (p : Path x y) (a : I × I) :
    transRefl p a = p (transReflParam a) := rfl

theorem reflTrans_apply' {x y : X} (p : Path x y) (a : I × I) :
    reflTrans p a = p (σ (transReflParam (a.1, σ a.2))) := rfl

/-- A continuous family of homotopies `f z ≃ g z` of paths is a homotopy `f ≃ g` of maps
into the path space. -/
def famHomotopy {Z : Type*} [TopologicalSpace Z] {a b : X} (f g : C(Z, Path a b))
    (H : ∀ z, (f z).Homotopy (g z))
    (hc : Continuous fun x : (I × Z) × I => H x.1.2 (x.1.1, x.2)) : f.Homotopy g where
  toFun x := trackPath (H x.2) x.1
  continuous_toFun := Path.continuous_uncurry_iff.1 hc
  map_zero_left z := (trackPath (H z)).source
  map_one_left z := (trackPath (H z)).target

/-- The class of a path as a morphism of the fundamental groupoid. -/
abbrev cls {Z : Type*} [TopologicalSpace Z] {p q : Z} (M : Path p q) :
    (⟨p⟩ : FundamentalGroupoid Z) ⟶ ⟨q⟩ :=
  ⟦M⟧

/-- The naturality square of the 2-tracks of a homotopy of maps. -/
theorem natSq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {f g : C(Z, W)}
    (H : f.Homotopy g) {p q : Z} (M : Path p q) :
    cls (M.map f.continuous) ≫ cls (H.evalAt q) = cls (H.evalAt p) ≫ cls (M.map g.continuous) :=
  Quotient.sound (Path.Homotopic.map_trans_evalAt H M)

/-- The homotopy `γ ↦ refl.trans γ ≃ γ` on the path space (the left unitors). -/
def reflTransFam (x y : X) : (whL (Path.refl x)).Homotopy (ContinuousMap.id (Path x y)) :=
  famHomotopy _ _ (fun γ => reflTrans γ) (by
    show Continuous fun a : (I × Path x y) × I => a.1.2 (σ (transReflParam (a.1.1, σ a.2)))
    fun_prop)

/-- The homotopy `γ ↦ γ.trans refl ≃ γ` on the path space (the right unitors). -/
def transReflFam (x y : X) : (whR (Path.refl y)).Homotopy (ContinuousMap.id (Path x y)) :=
  famHomotopy _ _ (fun γ => transRefl γ) (by
    show Continuous fun a : (I × Path x y) × I => a.1.2 (transReflParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the third path. -/
def assocFam₃ {w x y z : X} (γ : Path w x) (δ : Path x y) :
    (whL (z := z) (γ.trans δ)).Homotopy ((whL γ).comp (whL δ)) :=
  famHomotopy _ _ (fun ε => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path y z) × I => ((whL γ).comp (whL δ)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the second path. -/
def assocFam₂ {w x y z : X} (γ : Path w x) (ε : Path y z) :
    ((whR ε).comp (whL γ)).Homotopy ((whL γ).comp (whR (x := x) ε)) :=
  famHomotopy _ _ (fun δ => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path x y) × I => ((whL γ).comp (whR ε)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the first path. -/
def assocFam₁ {w x y z : X} (δ : Path x y) (ε : Path y z) :
    ((whR ε).comp (whR (x := w) δ)).Homotopy (whR (δ.trans ε)) :=
  famHomotopy _ _ (fun γ => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path w x) × I => (whR (δ.trans ε)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- A path `M : γ → γ'` of paths gives the homotopy `γ.trans - ≃ γ'.trans -`. -/
def whLFam {x y z : X} {γ γ' : Path x y} (M : Path γ γ') :
    (whL (z := z) γ).Homotopy (whL γ') where
  toFun a := (M a.1).trans a.2
  continuous_toFun := Path.continuous_trans.comp (M.continuous.prodMap continuous_id)
  map_zero_left δ := by simp [whL]
  map_one_left δ := by simp [whL]

/-- Two paths of paths in the interval with the same ends are homotopic (the path
spaces of `I` are convex). -/
theorem homotopic_unitInterval {a b : I} {A B : Path a b} (P Q : Path A B) : P.Homotopic Q :=
  ⟨{ toFun := fun u => ⟨⟨fun s => ⟨σ u.1 * P u.2 s + u.1 * Q u.2 s,
        show (σ u.1 : ℝ) • (P u.2 s : ℝ) + (u.1 : ℝ) • (Q u.2 s : ℝ) ∈ I from
          convex_Icc _ _ (P u.2 s).2 (Q u.2 s).2 (by unit_interval) (by unit_interval)
            (by simp)⟩, Continuous.subtype_mk (by fun_prop) _⟩,
        Subtype.ext (by simp only [Path.source, coe_symm_eq]; ring),
        Subtype.ext (by simp only [Path.target, coe_symm_eq]; ring)⟩
     continuous_toFun := Path.continuous_uncurry_iff.1 (Continuous.subtype_mk (by fun_prop) _)
     map_zero_left := fun t => Path.ext (funext fun s => Subtype.ext (by simp))
     map_one_left := fun t => Path.ext (funext fun s => Subtype.ext (by simp))
     prop' := fun u t ht => by
       rcases ht with rfl | ht
       · exact Path.ext (funext fun s => Subtype.ext (by
           simp only [coe_symm_eq]; simp; ring))
       · rw [Set.mem_singleton_iff] at ht
         subst ht
         exact Path.ext (funext fun s => Subtype.ext (by
           simp only [coe_symm_eq]; simp; ring)) }⟩

/-- If two paths of paths in `Y` are homotopic, so are their images under a continuous
`Γ : Y → X`, read pointwise. -/
theorem homotopic_of_rel {Y : Type*} [TopologicalSpace Y] {Γ : Y → X} (hΓ : Continuous Γ)
    {a b : Y} {A B : Path a b} {P Q : Path A B} (h : P.Homotopic Q) {a' b' : X}
    {A' B' : Path a' b'} (P' Q' : Path A' B') (hP : ∀ t s, P' t s = Γ (P t s))
    (hQ : ∀ t s, Q' t s = Γ (Q t s)) : P'.Homotopic Q' := by
  obtain ⟨H⟩ := h
  have h0 : Γ a = a' := by
    have := hP 0 0
    rw [P'.source, P.source, A'.source, A.source] at this
    exact this.symm
  have h1 : Γ b = b' := by
    have := hP 0 1
    rw [P'.source, P.source, A'.target, A.target] at this
    exact this.symm
  exact ⟨{
    toFun := fun u => ⟨⟨fun s => Γ (H u s), hΓ.comp (H u).continuous⟩,
      by simp [h0], by simp [h1]⟩
    continuous_toFun := Path.continuous_uncurry_iff.1
      (show Continuous fun x : (I × I) × I => Γ (H x.1 x.2) by fun_prop)
    map_zero_left := fun t => Path.ext (funext fun s => by
      show Γ (H (0, t) s) = P' t s
      rw [H.apply_zero]
      exact (hP t s).symm)
    map_one_left := fun t => Path.ext (funext fun s => by
      show Γ (H (1, t) s) = Q' t s
      rw [H.apply_one]
      exact (hQ t s).symm)
    prop' := fun u t ht => Path.ext (funext fun s => by
      show Γ (H (u, t) s) = P' t s
      rw [H.eq_fst u ht]
      exact (hP t s).symm) }⟩

section Rel

variable {Y : Type*} [TopologicalSpace Y] {Γ : Y → X}

theorem trans_rel {a b e : X} {a' b' e' : Y} {c₁ : Path a b} {c₂ : Path b e} {d₁ : Path a' b'}
    {d₂ : Path b' e'} (h₁ : ∀ s, c₁ s = Γ (d₁ s)) (h₂ : ∀ s, c₂ s = Γ (d₂ s)) :
    ∀ s, (c₁.trans c₂) s = Γ ((d₁.trans d₂) s) := by
  intro s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

theorem trans_rel₂ {a b : X} {a' b' : Y} {A B C : Path a b} {A' B' C' : Path a' b'}
    {P₁ : Path A B} {P₂ : Path B C} {Q₁ : Path A' B'} {Q₂ : Path B' C'}
    (h₁ : ∀ t s, P₁ t s = Γ (Q₁ t s)) (h₂ : ∀ t s, P₂ t s = Γ (Q₂ t s)) :
    ∀ t s, (P₁.trans P₂) t s = Γ ((Q₁.trans Q₂) t s) := by
  intro t s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _ s
  · exact h₂ _ s

theorem assoc_rel {w x y z : X} {w' x' y' z' : Y} {p : Path w x} {q : Path x y} {r : Path y z}
    {p' : Path w' x'} {q' : Path x' y'} {r' : Path y' z'} (hp : ∀ s, p s = Γ (p' s))
    (hq : ∀ s, q s = Γ (q' s)) (hr : ∀ s, r s = Γ (r' s)) :
    ∀ t s, trackPath (transAssoc p q r) t s = Γ (trackPath (transAssoc p' q' r') t s) :=
  fun t s => trans_rel hp (trans_rel hq hr) (assocParam (t, s))

theorem transRefl_rel {x y : X} {x' y' : Y} {p : Path x y} {p' : Path x' y'}
    (hp : ∀ s, p s = Γ (p' s)) :
    ∀ t s, trackPath (transRefl p) t s = Γ (trackPath (transRefl p') t s) :=
  fun t s => hp (transReflParam (t, s))

theorem reflTrans_rel {x y : X} {x' y' : Y} {p : Path x y} {p' : Path x' y'}
    (hp : ∀ s, p s = Γ (p' s)) :
    ∀ t s, trackPath (reflTrans p) t s = Γ (trackPath (reflTrans p') t s) :=
  fun t s => hp (σ (transReflParam (t, σ s)))

theorem whL_rel {x y z : X} {x' y' z' : Y} {γ : Path x y} {γ' : Path x' y'} {A B : Path y z}
    {A' B' : Path y' z'} {M : Path A B} {M' : Path A' B'} (hγ : ∀ s, γ s = Γ (γ' s))
    (hM : ∀ t s, M t s = Γ (M' t s)) :
    ∀ t s, M.map (whL γ).continuous t s = Γ (M'.map (whL γ').continuous t s) :=
  fun t => trans_rel hγ (hM t)

theorem whR_rel {x y z : X} {x' y' z' : Y} {δ : Path y z} {δ' : Path y' z'} {A B : Path x y}
    {A' B' : Path x' y'} {M : Path A B} {M' : Path A' B'} (hδ : ∀ s, δ s = Γ (δ' s))
    (hM : ∀ t s, M t s = Γ (M' t s)) :
    ∀ t s, M.map (whR δ).continuous t s = Γ (M'.map (whR δ').continuous t s) :=
  fun t => trans_rel (hM t) hδ

end Rel

/-- The affine path from `a` to `b` in the interval. -/
def seg (a b : I) : Path a b where
  toFun s := ⟨a + (b - a) * s, by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, s.2.1, s.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem coe_seg (a b s : I) : (seg a b s : ℝ) = a + (b - a) * s := rfl

/-- `s / 2` in the interval. -/
def half (s : I) : I := ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- `1 / 2 + s / 2` in the interval. -/
def halfUp (s : I) : I := ⟨1 / 2 + s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- A point of the interval. -/
def ipt (r : ℝ) (h : r ∈ I) : I := ⟨r, h⟩

theorem trans_left {a b e : X} (c : Path a b) (d : Path b e) (s u : I) (hu : (u : ℝ) = s / 2) :
    (c.trans d) u = c s := by
  rw [Path.trans_apply, dif_pos (by rw [hu]; linarith [s.2.2])]
  exact congrArg c (Subtype.ext (by simp only [hu]; ring))

theorem trans_right {a b e : X} (c : Path a b) (d : Path b e) (s u : I)
    (hu : (u : ℝ) = 1 / 2 + s / 2) : (c.trans d) u = d s := by
  rw [Path.trans_apply]
  split_ifs with h
  · have hs : s = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.2.1])
    subst hs
    rw [Set.Icc.coe_zero] at hu
    exact (congrArg c (Subtype.ext (show 2 * (u : ℝ) = ((1 : I) : ℝ) by
      rw [Set.Icc.coe_one]; linarith))).trans (c.target.trans d.source.symm)
  · exact congrArg d (Subtype.ext (by simp only [hu]; ring))

/-- The path of paths underlying the left side of the pentagon. -/
def pentL {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y) (ζ : Path y z) :
    Path (((γ.trans δ).trans ε).trans ζ) (γ.trans (δ.trans (ε.trans ζ))) :=
  ((trackPath (transAssoc γ δ ε)).map (whR ζ).continuous).trans
    ((trackPath (transAssoc γ (δ.trans ε) ζ)).trans
      ((trackPath (transAssoc δ ε ζ)).map (whL γ).continuous))

/-- The path of paths underlying the right side of the pentagon. -/
def pentR {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y) (ζ : Path y z) :
    Path (((γ.trans δ).trans ε).trans ζ) (γ.trans (δ.trans (ε.trans ζ))) :=
  (trackPath (transAssoc (γ.trans δ) ε ζ)).trans (trackPath (transAssoc γ δ (ε.trans ζ)))

/-- The path of paths underlying the left side of the triangle. -/
def triL {x y z : X} (γ : Path x y) (δ : Path y z) :
    Path ((γ.trans (Path.refl y)).trans δ) (γ.trans δ) :=
  (trackPath (transAssoc γ (Path.refl y) δ)).trans
    ((trackPath (reflTrans δ)).map (whL γ).continuous)

/-- The path of paths underlying the right side of the triangle. -/
def triR {x y z : X} (γ : Path x y) (δ : Path y z) :
    Path ((γ.trans (Path.refl y)).trans δ) (γ.trans δ) :=
  (trackPath (transRefl γ)).map (whR δ).continuous

theorem pentagon_homotopic {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y)
    (ζ : Path y z) : (pentL γ δ ε ζ).Homotopic (pentR γ δ ε ζ) := by
  set G := γ.trans (δ.trans (ε.trans ζ))
  let q2 := ipt (1 / 2) (by norm_num)
  let q3 := ipt (3 / 4) (by norm_num)
  let q4 := ipt (7 / 8) (by norm_num)
  have hγ : ∀ s, γ s = G (seg 0 q2 s) := fun s =>
    (trans_left _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  have hδ : ∀ s, δ s = G (seg q2 q3 s) := fun s => by
    rw [trans_right _ _ (half s) _ (by rw [coe_seg]; simp [q2, q3, ipt, half]; ring),
      trans_left _ _ s _ rfl]
  have hε : ∀ s, ε s = G (seg q3 q4 s) := fun s => by
    rw [trans_right _ _ (halfUp (half s)) _
        (by rw [coe_seg]; simp [q3, q4, ipt, half, halfUp]; ring),
      trans_right _ _ (half s) _ rfl, trans_left _ _ s _ rfl]
  have hζ : ∀ s, ζ s = G (seg q4 1 s) := fun s => by
    rw [trans_right _ _ (halfUp (halfUp s)) _
        (by rw [coe_seg]; simp [q4, ipt, halfUp]; ring),
      trans_right _ _ (halfUp s) _ rfl, trans_right _ _ s _ rfl]
  exact homotopic_of_rel G.continuous
    (homotopic_unitInterval (pentL (seg 0 q2) (seg q2 q3) (seg q3 q4) (seg q4 1))
      (pentR (seg 0 q2) (seg q2 q3) (seg q3 q4) (seg q4 1))) _ _
    (trans_rel₂ (whR_rel hζ (assoc_rel hγ hδ hε))
      (trans_rel₂ (assoc_rel hγ (trans_rel hδ hε) hζ) (whL_rel hγ (assoc_rel hδ hε hζ))))
    (trans_rel₂ (assoc_rel (trans_rel hγ hδ) hε hζ) (assoc_rel hγ hδ (trans_rel hε hζ)))

theorem triangle_homotopic {x y z : X} (γ : Path x y) (δ : Path y z) :
    (triL γ δ).Homotopic (triR γ δ) := by
  set G := γ.trans δ
  let q2 := ipt (1 / 2) (by norm_num)
  have hγ : ∀ s, γ s = G (seg 0 q2 s) := fun s =>
    (trans_left _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  have hy : ∀ s, (Path.refl y) s = G ((Path.refl q2) s) := fun s => by
    rw [Path.refl_apply, Path.refl_apply, trans_left _ _ 1 _ (by simp [q2, ipt]), γ.target]
  have hδ : ∀ s, δ s = G (seg q2 1 s) := fun s =>
    (trans_right _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  exact homotopic_of_rel G.continuous
    (homotopic_unitInterval (triL (seg 0 q2) (seg q2 1)) (triR (seg 0 q2) (seg q2 1))) _ _
    (trans_rel₂ (assoc_rel hγ hy hδ) (whL_rel hγ (reflTrans_rel hδ)))
    (whR_rel hδ (transRefl_rel hγ))

variable {X : Type u} [TopologicalSpace X]

open FundamentalTwoGroupoid

theorem id_whiskerLeft' {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerLeftTrack (𝟙 x) m =
      (leftUnitorTrack γ).hom ≫ m ≫
        (leftUnitorTrack δ).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (reflTransFam x.as y.as) M

theorem comp_whiskerLeft' {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) (δ : x ⟶ y)
    {ε ε' : y ⟶ z} (m : ε ⟶ ε') :
    whiskerLeftTrack (γ ≫ δ) m =
      (associatorTrack γ δ ε).hom ≫
        whiskerLeftTrack γ (whiskerLeftTrack δ m) ≫
          (associatorTrack γ δ ε').inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (assocFam₃ γ.as δ.as) M

theorem whiskerRight_id' {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerRightTrack m (𝟙 y) =
      (rightUnitorTrack γ).hom ≫ m ≫
        (rightUnitorTrack δ).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (transReflFam x.as y.as) M

theorem whiskerRight_comp' {w x y z : FundamentalTwoGroupoid X} {γ γ' : w ⟶ x} (m : γ ⟶ γ')
    (δ : x ⟶ y) (ε : y ⟶ z) :
    whiskerRightTrack m (δ ≫ ε) =
      (associatorTrack γ δ ε).inv ≫
        whiskerRightTrack (whiskerRightTrack m δ) ε ≫
          (associatorTrack γ' δ ε).hom := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [Iso.eq_inv_comp]
  exact (natSq (assocFam₁ δ.as ε.as) M).symm

theorem whisker_assoc' {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) {δ δ' : x ⟶ y}
    (m : δ ⟶ δ') (ε : y ⟶ z) :
    whiskerRightTrack (whiskerLeftTrack γ m) ε =
      (associatorTrack γ δ ε).hom ≫
        whiskerLeftTrack γ (whiskerRightTrack m ε) ≫
          (associatorTrack γ δ' ε).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (assocFam₂ γ.as ε.as) M

theorem whisker_exchange' {x y z : FundamentalTwoGroupoid X} {γ γ' : x ⟶ y} {δ δ' : y ⟶ z}
    (m : γ ⟶ γ') (n : δ ⟶ δ') :
    whiskerLeftTrack γ n ≫ whiskerRightTrack m δ' =
      whiskerRightTrack m δ ≫
        whiskerLeftTrack γ' n := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rcases Path.Homotopic.Quotient.mk_surjective n with ⟨N, rfl⟩
  exact natSq (whLFam (z := z.as) M) N

theorem pentagon' {v w x y z : FundamentalTwoGroupoid X} (γ : v ⟶ w) (δ : w ⟶ x) (ε : x ⟶ y)
    (ζ : y ⟶ z) :
    whiskerRightTrack (associatorTrack γ δ ε).hom ζ ≫
      (associatorTrack γ (δ ≫ ε) ζ).hom ≫
        whiskerLeftTrack γ
          (associatorTrack δ ε ζ).hom =
      (associatorTrack (γ ≫ δ) ε ζ).hom ≫
        (associatorTrack γ δ (ε ≫ ζ)).hom :=
  Quotient.sound (pentagon_homotopic γ.as δ.as ε.as ζ.as)

theorem triangle' {x y z : FundamentalTwoGroupoid X} (γ : x ⟶ y) (δ : y ⟶ z) :
    (associatorTrack γ (𝟙 y) δ).hom ≫
      whiskerLeftTrack γ (leftUnitorTrack δ).hom =
      whiskerRightTrack (rightUnitorTrack γ).hom δ :=
  Quotient.sound (triangle_homotopic γ.as δ.as)

/-- The coherence laws of the fundamental 2-groupoid hold for every topological space: the laws
with a 2-track argument are naturality squares of reparametrisation homotopies
(`Path.Homotopic.map_trans_evalAt`), and the pentagon and triangle are images of the same
identities in the interval, whose path spaces are convex. -/
theorem coherent (X : Type u) [TopologicalSpace X] : FundamentalTwoGroupoid.Coherent X where
  id_whiskerLeft := id_whiskerLeft'
  comp_whiskerLeft := comp_whiskerLeft'
  whiskerRight_id := whiskerRight_id'
  whiskerRight_comp := whiskerRight_comp'
  whisker_assoc := whisker_assoc'
  whisker_exchange := whisker_exchange'
  pentagon := pentagon'
  triangle := triangle'

end CoherentAll

/-- The coherence laws of the fundamental 2-groupoid `Π₂(SO(2))` of the circle group (Mathlib's
`Circle`, the unit circle of `ℂ`; `SO(2)` is the group of Section 4 of Hesse–Schweigert–Valentino),
an instance of `coherent`: with it `Π₂(SO(2))` is a bicategory (Definition 3.5). -/
instance coherentCircle : FundamentalTwoGroupoid.Coherent Circle := coherent Circle

end QT.Witnesses.CategoryTheory.Bicategory.HomotopyFixedPoint
