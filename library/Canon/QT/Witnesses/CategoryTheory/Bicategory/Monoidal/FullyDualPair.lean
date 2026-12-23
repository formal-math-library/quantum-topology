import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v u

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

namespace QT.Witnesses.CategoryTheory.Bicategory.Monoidal.FullyDualPair

open CategoryTheory.Bicategory.MonoidalBicategory

section LocallyDiscreteModel

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An invertible 2-cell of `LocallyDiscrete C` from an equation of morphisms of `C`. -/
def ldIso {a b : LocallyDiscrete C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  eqToIso (Discrete.ext h)

/-- The tensor homomorphism `(X, Y) ↦ X ⊗ Y`, `(f, g) ↦ f ⊗ g` of `LocallyDiscrete C`. -/
def ldTensor : LocallyDiscrete C × LocallyDiscrete C ⥤ᵖ LocallyDiscrete C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := (f.1.as ⊗ₘ f.2.as).toLoc
  map₂ η := eqToHom (by rw [LocallyDiscrete.eq_of_hom η.1, LocallyDiscrete.eq_of_hom η.2])
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := ldIso C (id_tensorHom_id X.1.as X.2.as)
  mapComp f g := ldIso C (tensorHom_comp_tensorHom f.1.as f.2.as g.1.as g.2.as).symm
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

variable {C}

/-- A strong transformation into `LocallyDiscrete C` from natural components. -/
def ldTrans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ LocallyDiscrete C}
    (app : ∀ a, (F.obj a).as ⟶ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as) : F ⟶ G where
  app a := (app a).toLoc
  naturality f := ldIso C (nat f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An equivalence of homomorphisms into `LocallyDiscrete C` from natural isomorphisms. -/
def ldEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ LocallyDiscrete C)
    (e : ∀ a, (F.obj a).as ≅ (G.obj a).as)
    (nat : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ (e b).hom = (e a).hom ≫ (G.map f).as) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := ldTrans (fun a => (e a).hom) nat)
    (g := ldTrans (fun a => (e a).inv) fun {a b} f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← nat f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).hom_inv_id.symm)
      fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun a => ldIso C (e a).inv_hom_id)
      fun _ => Subsingleton.elim _ _)

variable (C)

/-- Tensor and associator `α` of `LocallyDiscrete C`. -/
def ldS : TensorAssociator (LocallyDiscrete C) :=
  ⟨ldTensor C, ldEquiv _ _ (fun X => α_ X.1.1.as X.1.2.as X.2.as) fun f =>
    associator_naturality f.1.1.as f.1.2.as f.2.as⟩

/-- Unit `𝟙_ C` and unitors `λ`, `ρ` of `LocallyDiscrete C`. -/
def ldU : TensorUnit (ldS C) :=
  ⟨⟨𝟙_ C⟩, ldEquiv _ _ (fun X => λ_ X.as) fun f => by
      change (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ _ = _ ≫ f.as; simp,
    ldEquiv _ _ (fun X => ρ_ X.as) fun f => by
      change (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _ ≫ f.as; simp⟩

/-- The monoidal bicategory `LocallyDiscrete C` of a monoidal category `C`. -/
def ldM : MonoidalBicategory (LocallyDiscrete C) where
  toTensorAssociator := ldS C
  pentagonator := ⟨fun A B C D => ldIso _ (by
    change ((α_ A.as B.as C.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ A.as (B.as ⊗ C.as) D.as).hom ≫
      (𝟙 A.as ⊗ₘ (α_ B.as C.as D.as).hom) =
      (α_ (A.as ⊗ B.as) C.as D.as).hom ≫ (α_ A.as B.as (C.as ⊗ D.as)).hom
    simp), fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := ldU C
  twoUnitors := TwoUnitors.ofInverse (fun A B => ldIso _ (by
      change (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      simp)) (fun _ _ => Subsingleton.elim _ _)
    (fun A B => ldIso _ (by
      change (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      simp)) (fun _ _ => Subsingleton.elim _ _)
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

end LocallyDiscreteModel

section SymmetricModel

open BraidedCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The braiding `b_{X,Y} = β_{X,Y}` of `LocallyDiscrete C`. -/
def ldβ : Braiding (ldS C) :=
  ldEquiv _ _ (fun X => β_ X.1.as X.2.as) fun f => braiding_naturality f.1.as f.2.as

/-- The symmetric monoidal structure of `ldM C` for a symmetric monoidal category `C`
(braiding `β`, hexagonators from the hexagon identities, syllepsis from `β_{B,A} = β_{A,B}⁻¹`);
every 2-cell law holds since `LocallyDiscrete C` has at most one 2-cell between two 1-cells. -/
def ldSm : SymmetricMonoidalBicategory (ldM C).toTensorAssociator (ldM C).pentagonator
    (ldM C).associahedron (ldM C).tensorUnit (ldM C).twoUnitors where
  braiding := ldβ C
  hexagonators :=
    { hexR := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
          ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫
            (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
        simp)
      hexR_naturality := fun _ _ _ => Subsingleton.elim _ _
      hexS := fun A B D => ldIso _ (by
        change (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
          (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫
            ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
        simp)
      hexS_naturality := fun _ _ _ => Subsingleton.elim _ _ }
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _
  syllepsis :=
    { app := fun A B => ldIso _ (SymmetricCategory.braiding_swap_eq_inv_braiding B.as A.as)
      naturality := fun _ _ => Subsingleton.elim _ _ }
  compatR _ _ _ := Subsingleton.elim _ _
  compatS _ _ _ := Subsingleton.elim _ _
  symmetric _ _ := Subsingleton.elim _ _

end SymmetricModel

section Picard

/-- The Picard groupoid of `ℤ`, the discrete symmetric monoidal category on the
group `ℤ` (written multiplicatively: objects `tⁿ`, `tᵐ ⊗ tⁿ = tᵐ⁺ⁿ`, unit `t⁰`). -/
abbrev PicZ : Type := Discrete (Multiplicative ℤ)

instance : SymmetricCategory PicZ where
  symmetry _ _ := Subsingleton.elim _ _

/-- The Picard groupoid of `ℤ` as a locally discrete monoidal bicategory. -/
abbrev picB : Type := LocallyDiscrete PicZ

/-- The monoidal bicategory `picB`. -/
abbrev picM : MonoidalBicategory picB := ldM PicZ

/-- The symmetric monoidal structure on `picM`. -/
abbrev picSm : SymmetricMonoidalBicategory picM.toTensorAssociator picM.pentagonator
    picM.associahedron picM.tensorUnit picM.twoUnitors := ldSm PicZ

instance (x y : picB) : Subsingleton (x ⟶ y) :=
  show Subsingleton (Discrete (x.as ⟶ y.as)) from inferInstance

/-- The 1-cell `x → y` of `picB` for equal exponents. -/
def picHom {x y : picB} (h : x.as.as = y.as.as) : x ⟶ y :=
  (Discrete.eqToHom h : x.as ⟶ y.as).toLoc

/-- The invertible 2-cell between two parallel 1-cells of `picB`. -/
def pic2 {x y : picB} (f g : x ⟶ y) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- Two 1-cells `f : x → y`, `g : y → x` of `picB` are adjoint. -/
def picAdj {x y : picB} (f : x ⟶ y) (g : y ⟶ x) : f ⊣ g :=
  ⟨(pic2 _ _).hom, (pic2 _ _).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The generator `t = t¹` of the Picard groupoid of `ℤ`. -/
abbrev tL : picB := ⟨⟨Multiplicative.ofAdd 1⟩⟩

/-- Its inverse `t⁻¹`. -/
abbrev tR : picB := ⟨⟨Multiplicative.ofAdd (-1)⟩⟩

/-- The generator `t` is not the unit object. -/
theorem tL_ne_unit : tL ≠ picM.tensorUnit.unit := by
  intro h
  have := congrArg (fun x : picB => Multiplicative.toAdd x.as.as) h
  change (1 : ℤ) = 0 at this
  omega

/-- The dual pair `⟨t, t⁻¹⟩_d`: `e : t ⊗ t⁻¹ → 1`, `c : 1 → t⁻¹ ⊗ t` the structure isomorphisms
of the group `ℤ`, cusp isomorphisms the unique invertible 2-cells. -/
def picP : picM.DualPair :=
  ⟨tL, tR, picHom (by decide), picHom (by decide), pic2 _ _, pic2 _ _⟩

/-- Inhabitant: the invertible object `t` of the Picard groupoid of `ℤ` with its dual `t⁻¹`, and
the left adjoints `e_L = e⁻¹`, `c_L = c⁻¹` of the evaluation and coevaluation (an invertible
object is fully dualizable; in a locally discrete bicategory adjoints are inverses). -/
def picLeftAdjoints : picP.LeftAdjoints :=
  ⟨picHom (show (1 : Multiplicative ℤ) = .ofAdd 1 * .ofAdd (-1) by decide),
    picHom (show (Multiplicative.ofAdd (-1 : ℤ)) * .ofAdd 1 = 1 by decide), picAdj _ _,
    picAdj _ _⟩

/-- Inhabitant: the fully dual pair `⟨t, t⁻¹⟩_fd` in the Picard groupoid of `ℤ`: the dual pair
`⟨t, t⁻¹⟩_d`, Serre autoequivalence `q = q⁻¹ = 1_t`, and `e_L = c ≫ (t⁻¹ ⊗ q⁻¹) ≫ b`,
`c_L = b ≫ (q ⊗ t⁻¹) ≫ e` the inverses of `e`, `c`. -/
def picFDP : picM.FullyDualPair picSm where
  toDualPair := picP
  serre := 𝟙 tL
  serreInv := 𝟙 tL
  homInvIso := pic2 _ _
  invHomIso := pic2 _ _
  evAdj := picAdj _ _
  coevAdj := picAdj _ _

/-- Inhabitant: the fully dual pair `⟨t, t⁻¹⟩_fd` is precoherent: its dual pair is coherent
(the Swallowtail composites are identities) and `q ⊣ q⁻¹` is an adjoint equivalence. -/
theorem picFDP_isPrecoherent : picFDP.IsPrecoherent :=
  ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

/-- Inhabitant: the identity 1-cell `(1_t, 1_{t⁻¹})_fd : ⟨t, t⁻¹⟩_fd → ⟨t, t⁻¹⟩_fd`, with its
constraint isomorphisms `γ, δ, κ, τ`. -/
def picHomData : picFDP.HomData picFDP :=
  ⟨𝟙 _, 𝟙 _, pic2 _ _, pic2 _ _, pic2 _ _, pic2 _ _⟩

/-- Inhabitant: the identity 2-cell `(1_{1_t}, 1_{1_{t⁻¹}})` of the 1-cell `(1_t, 1_{t⁻¹})_fd`. -/
def picTwoCell : MonoidalBicategory.FullyDualPair.TwoCell picHomData picHomData :=
  ⟨𝟙 _, 𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

end Picard

end QT.Witnesses.CategoryTheory.Bicategory.Monoidal.FullyDualPair
