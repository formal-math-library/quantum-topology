import Canon.RepresentationTheory.GeometricLanglands.LocalGlobal.LaxUnital
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.Defs

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace AlgebraicGeometry.RanSpace.LeftLaxUnitalSanity

section Abstract

variable {B : Type*} [Bicategory B] {ι : Type*} {U : LocalUnitalSetting B ι}
  {T : UnitalComposition U}

/-- Under Global Unitality Axiom 1 at `Z`, the unit law forces the left-lax structure map to be
(11.41), the transpose of the inverse of (11.40). -/
theorem str_eq_axiomTwoMap (F : LeftLaxUnitalLocalGlobalFunctor T) (i : ι)
    [IsIso (F.toLocalGlobalFunctor.insUnitUnit i)] :
    F.str i = F.toLocalGlobalFunctor.axiomTwoMap i := by
  have h : F.toLocalGlobalFunctor.insUnitUnit i ≫
      F.toLocalGlobalFunctor.leftLaxAction i (F.str i) = 𝟙 _ := F.isLeftLaxUnital i
  rw [LocalGlobalFunctor.axiomTwoMap, IsIso.inv_eq_of_hom_inv_id h]
  exact (Equiv.apply_symm_apply _ _).symm

/-- A morphism of left-lax unital functors is a map of `∫ins.unit`-modules: it intertwines the
actions `∫ins.unit F → F` and `∫ins.unit G → G`. -/
theorem action_comm {F G : LeftLaxUnitalLocalGlobalFunctor T} (α : F ⟶ G) (i : ι) :
    (U.insUnit i ◁ α.base.app (U.sub i)) ▷ (U.small i).smallPush ≫
        G.toLocalGlobalFunctor.leftLaxAction i (G.str i) =
      F.toLocalGlobalFunctor.leftLaxAction i (F.str i) ≫ α.base.app i := by
  simp only [LocalGlobalFunctor.leftLaxAction, Bicategory.Adjunction.homEquiv₂_symm_apply,
    Category.assoc]
  rw [← Bicategory.comp_whiskerRight_assoc, ← α.str_comm i, Bicategory.comp_whiskerRight_assoc,
    Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
    Bicategory.rightUnitor_naturality]

end Abstract

/-- `SingleObj ℤ` as an object of `Cat`. -/
abbrev Zc : Cat.{0, 0} := Cat.of (SingleObj ℤ)

/-- The integer component of a 2-cell between endofunctors of `SingleObj ℤ`. -/
def comp₂ {F G : Zc ⟶ Zc} (η : F ⟶ G) : ℤ := η.toNatTrans.app (SingleObj.star ℤ)

/-- The natural transformation of `𝟭 (SingleObj ℤ)` with component `n`. -/
def natOf (n : ℤ) : 𝟭 (SingleObj ℤ) ⟶ 𝟭 (SingleObj ℤ) where
  app _ := n
  naturality _ _ f := by
    simp only [Functor.id_obj, Functor.id_map, SingleObj.comp_as_mul]
    exact Int.mul_comm _ _

/-- The 2-cell `-1 : 𝟙 ⟶ 𝟙` of `Zc`. -/
def negCell : (𝟙 Zc : Zc ⟶ Zc) ⟶ 𝟙 Zc := (natOf (-1)).toCatHom₂

/-- The 2-cell `2 : 𝟙 ⟶ 𝟙` of `Zc` (not invertible). -/
def twoCell : (𝟙 Zc : Zc ⟶ Zc) ⟶ 𝟙 Zc := (natOf 2).toCatHom₂

/-- The 2-isomorphism `-1 : 𝟙 ≅ 𝟙` of `Zc`. -/
def negIso : (𝟙 Zc : Zc ⟶ Zc) ≅ 𝟙 Zc :=
  Cat.Hom.isoMk
    { hom := natOf (-1)
      inv := natOf (-1)
      hom_inv_id := NatTrans.ext (funext fun _ => rfl)
      inv_hom_id := NatTrans.ext (funext fun _ => rfl) }

/-- The adjunction `𝟙 ⊣ 𝟙` on `Zc` with unit and counit `-1`. -/
def negAdj : Bicategory.Adjunction (𝟙 Zc) (𝟙 Zc) where
  unit := negCell
  counit := negCell
  left_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))
  right_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- One test space, fibres `SingleObj ℤ`, identity 1-cells, `(diag)_! ⊣ (diag)^!` the
identity adjunction and `(pr_small)_! ⊣ (pr_small)^!` the adjunction `negAdj`. -/
abbrev twistSetting : LocalUnitalSetting Cat.{0, 0} Unit where
  loc _ := Zc
  glob _ := Zc
  sub _ := ()
  insUnit _ := 𝟙 Zc
  diagLoc _ := 𝟙 Zc
  diagIns _ := λ_ _
  small _ :=
    { diagPush := 𝟙 Zc
      diagPull := 𝟙 Zc
      diagAdj := Bicategory.Adjunction.id Zc
      smallPush := 𝟙 Zc
      smallPull := 𝟙 Zc
      smallAdj := negAdj
      smallDiag := λ_ _ }

/-- Composition data over `twistSetting` with `smallPullComp = -1`. -/
abbrev twistT : UnitalComposition twistSetting where
  compLoc _ := 𝟙 Zc
  compGlob _ := 𝟙 Zc
  insUnitComp _ := Iso.refl _
  smallPullComp _ := negIso

/-- The identity local-to-global functor of `twistSetting`. -/
def twistF : LocalGlobalFunctor twistSetting where
  app _ := 𝟙 Zc
  diagComm _ := Iso.refl _

/-- The action `∫ins.unit F → F` of `β = 1` is the transpose along the counit `-1`: it is `-1`,
not `β` itself. -/
theorem twist_leftLaxAction : comp₂ (twistF.leftLaxAction () (𝟙 _)) = -1 := rfl

/-- The unit law holds for `β = -1`. -/
theorem twist_isLeftLaxUnital : twistF.IsLeftLaxUnital fun _ => negCell := fun _ =>
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- The unit law fails for the naive `β = 1`: its action `-1` is not a retraction of (11.16). -/
theorem twist_not_isLeftLaxUnital : ¬ twistF.IsLeftLaxUnital fun _ => 𝟙 _ := fun h => by
  have h1 : (-1 : ℤ) = 1 := congrArg comp₂ (h ())
  exact absurd h1 (by decide)

/-- Associativity holds for `β = -1` with the trivial square `compComm = 1`. -/
theorem twist_isLeftLaxAssociative :
    twistF.IsLeftLaxAssociative twistT (fun _ => Iso.refl _) fun _ => negCell := fun _ =>
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- Associativity fails for `β = -1` with the square `compComm = -1`: the twist of
`smallPullComp` must be matched by `β`, not absorbed by the square. -/
theorem twist_not_isLeftLaxAssociative :
    ¬ twistF.IsLeftLaxAssociative twistT (fun _ => negIso) fun _ => negCell := fun h => by
  have h1 : (1 : ℤ) = -1 := congrArg comp₂ (h ())
  exact absurd h1 (by decide)

/-- The left-lax unital functor over `twistT` with `β = -1` and `compComm = 1`. -/
def twistLeftLax : LeftLaxUnitalLocalGlobalFunctor twistT where
  toLocalGlobalFunctor := twistF
  compComm _ := Iso.refl _
  str _ := negCell
  isLeftLaxUnital := twist_isLeftLaxUnital
  isLeftLaxAssociative := twist_isLeftLaxAssociative

/-- Multiplication by `2`, an endomorphism of `twistF`. -/
def twoBase : LocalGlobalFunctor.Hom twistF twistF where
  app _ := twoCell
  comm _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- Multiplication by `2`, a non-invertible endomorphism of `twistLeftLax`. -/
def twistTwo : LeftLaxUnitalLocalGlobalFunctor.Hom twistLeftLax twistLeftLax where
  base := twoBase
  compComm_comm _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))
  str_comm _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- The forgetful functor `ι_{left-lax→all}` sends `twistTwo` to its underlying 2-cell `2`. -/
theorem twist_forget_map :
    comp₂ (((LeftLaxUnitalLocalGlobalFunctor.forget twistT).map twistTwo).app ()) = 2 := rfl

/-- Morphisms of `Type` are equal when they agree pointwise. -/
theorem tyHom_ext {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- `Type` as an object of `Cat`. -/
abbrev Ty : Cat.{0, 1} := Cat.of Type

/-- `Type × Type` as an object of `Cat`. -/
abbrev Ty2 : Cat.{0, 1} := Cat.of (Type × Type)

/-- The diagonal `X ↦ (X, X)`. -/
def diagF : Type ⥤ Type × Type where
  obj X := (X, X)
  map f := (f, f)

/-- The coproduct `(A, B) ↦ A ⊕ B`. -/
def sumF : Type × Type ⥤ Type where
  obj p := p.1 ⊕ p.2
  map f := ↾(Sum.map f.1 f.2)
  map_id _ := tyHom_ext fun x => by cases x <;> rfl
  map_comp _ _ := tyHom_ext fun x => by cases x <;> rfl

/-- `X ↦ (X, ∅)`. -/
def inlF : Type ⥤ Type × Type where
  obj X := (X, PEmpty)
  map f := (f, 𝟙 _)

/-- The first projection `(A, B) ↦ A`. -/
def fstF : Type × Type ⥤ Type where
  obj p := p.1
  map f := f.1

/-- The swap `(A, B) ↦ (B, A)`. -/
def swapF : Type × Type ⥤ Type × Type where
  obj p := (p.2, p.1)
  map f := (f.2, f.1)

/-- `X ↦ X × Bool`. -/
def prodB : Type ⥤ Type where
  obj X := X × Bool
  map f := ↾(Prod.map f id)

/-- `(A, B) ↦ (A × Bool, B × Bool)`. -/
def prodB2 : Type × Type ⥤ Type × Type where
  obj p := (p.1 × Bool, p.2 × Bool)
  map f := (↾(Prod.map f.1 id), ↾(Prod.map f.2 id))

/-- The adjunction coproduct ⊣ diagonal (unit `(inl, inr)`, counit the codiagonal). -/
def sumAdj : Bicategory.Adjunction (sumF.toCatHom : Ty2 ⟶ Ty) diagF.toCatHom where
  unit := NatTrans.toCatHom₂ { app _ := (↾Sum.inl, ↾Sum.inr) }
  counit := NatTrans.toCatHom₂
    { app _ := ↾(Sum.elim id id)
      naturality _ _ _ := tyHom_ext fun x => by cases x <;> rfl }
  left_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun x => by
    cases x <;> rfl))
  right_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- The adjunction `(−, ∅) ⊣ fst`; its counit `(A, ∅) → (A, B)` is not invertible. -/
def inlAdj : Bicategory.Adjunction (inlF.toCatHom : Ty ⟶ Ty2) fstF.toCatHom where
  unit := NatTrans.toCatHom₂ { app X := 𝟙 X }
  counit := NatTrans.toCatHom₂
    { app _ := (𝟙 _, ↾PEmpty.elim)
      naturality _ _ _ := Prod.ext rfl (tyHom_ext fun x => x.elim) }
  left_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    Prod.ext rfl (tyHom_ext fun x => x.elim)))
  right_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => rfl))

/-- The fibres, `Type` at `Z = false` and `Type × Type` at `Z⊆ = true`. -/
def lev : Bool → Cat.{0, 1}
  | false => Ty
  | true => Ty2

/-- `ins.unit`, the diagonal at `Z`, the identity at `Z⊆`. -/
def insU : (i : Bool) → lev i ⟶ lev true
  | false => diagF.toCatHom
  | true => 𝟙 Ty2

/-- `(diag)^!` on `C^loc`, the first projection at `Z`. -/
def diagL : (i : Bool) → lev true ⟶ lev i
  | false => fstF.toCatHom
  | true => 𝟙 Ty2

/-- (11.7) `(diag)^! ∘ ins.unit ≃ Id`. -/
def diagI : (i : Bool) → insU i ≫ diagL i ≅ 𝟙 (lev i)
  | false => Iso.refl _
  | true => λ_ _

/-- `(pr_small)_! (diag)_! ≃ Id`, `X ⊕ ∅ ≃ X`. -/
def sumDiag : inlF.toCatHom ≫ sumF.toCatHom ≅ 𝟙 Ty :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun X =>
    { hom := (↾(Sum.elim id PEmpty.elim) : X ⊕ PEmpty ⟶ X)
      inv := ↾Sum.inl
      hom_inv_id := tyHom_ext fun x => by rcases x with x | x; rfl; exact x.elim
      inv_hom_id := rfl })
    fun _ => tyHom_ext fun x => by rcases x with x | x; rfl; exact x.elim)

/-- At `Z`, `(diag)_! ⊣ (diag)^!` is `(−, ∅) ⊣ fst` and `(pr_small)_! ⊣ (pr_small)^!` is
coproduct ⊣ diagonal; at `Z⊆` both are identities. -/
def smallD : (i : Bool) → SmallDiagonal (lev i) (lev true)
  | false =>
    { diagPush := inlF.toCatHom
      diagPull := fstF.toCatHom
      diagAdj := inlAdj
      smallPush := sumF.toCatHom
      smallPull := diagF.toCatHom
      smallAdj := sumAdj
      smallDiag := sumDiag }
  | true =>
    { diagPush := 𝟙 Ty2
      diagPull := 𝟙 Ty2
      diagAdj := Bicategory.Adjunction.id Ty2
      smallPush := 𝟙 Ty2
      smallPull := 𝟙 Ty2
      smallAdj := Bicategory.Adjunction.id Ty2
      smallDiag := λ_ _ }

/-- The local unital setting over `Type` with `Z ↦ Z⊆` the map `_ ↦ true`. -/
abbrev tySetting : LocalUnitalSetting Cat.{0, 1} Bool where
  loc := lev
  glob := lev
  sub _ := true
  insUnit := insU
  diagLoc := diagL
  diagIns := diagI
  small := smallD

/-- `comp^!`, the swap at `Z`, the identity at `Z⊆`. -/
def compC : (i : Bool) → lev true ⟶ lev true
  | false => swapF.toCatHom
  | true => 𝟙 Ty2

/-- Composition data over `tySetting` with `comp^!` the swap of `Type × Type` at `Z`. -/
abbrev tyT : UnitalComposition tySetting where
  compLoc := compC
  compGlob := compC
  insUnitComp i := match i with
    | false => Iso.refl _
    | true => Iso.refl _
  smallPullComp i := match i with
    | false => Iso.refl _
    | true => Iso.refl _

/-- `F_Z = − × Bool`, `F_{Z⊆} = (− × Bool, − × Bool)`. -/
def appF : (i : Bool) → lev i ⟶ lev i
  | false => prodB.toCatHom
  | true => prodB2.toCatHom

/-- The local-to-global functor `F` over `tySetting`. -/
def tyF : LocalGlobalFunctor tySetting where
  app := appF
  diagComm i := match i with
    | false => Iso.refl _
    | true => Iso.refl _

/-- The twist `(x, b) ↦ (x, φ b)` of `− × Bool`. -/
def twB (φ : Bool → Bool) : prodB ⟶ prodB where
  app X := ↾(fun p : X × Bool => (p.1, φ p.2))

/-- `β` with components `(id, flip)` at `Z` (the identity at `Z⊆`). -/
def strF : (i : Bool) → insU i ≫ appF true ⟶ appF i ≫ (smallD i).smallPull
  | false => NatTrans.toCatHom₂ { app X := (𝟙 _, (twB not).app X) }
  | true => (λ_ _).hom ≫ (ρ_ _).inv

/-- The square of `F` along the swap, with components `(flip, flip)`. -/
def flipIso :
    prodB2.toCatHom ≫ swapF.toCatHom ≅ (swapF.toCatHom ≫ prodB2.toCatHom : Ty2 ⟶ Ty2) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun p =>
    { hom := ((twB not).app p.2, (twB not).app p.1)
      inv := ((twB not).app p.2, (twB not).app p.1)
      hom_inv_id := Prod.ext (tyHom_ext fun q => by obtain ⟨x, b⟩ := q; cases b <;> rfl)
        (tyHom_ext fun q => by obtain ⟨x, b⟩ := q; cases b <;> rfl)
      inv_hom_id := Prod.ext (tyHom_ext fun q => by obtain ⟨x, b⟩ := q; cases b <;> rfl)
        (tyHom_ext fun q => by obtain ⟨x, b⟩ := q; cases b <;> rfl) }))

/-- The square of `F` along `comp^!`: `flipIso` at `Z`, the identity at `Z⊆`. -/
def compCommF : (i : Bool) → appF true ≫ compC i ≅ compC i ≫ appF true
  | false => flipIso
  | true => Iso.refl _

/-- The trivial square of `F` along `comp^!`. -/
def compCommRefl : (i : Bool) → appF true ≫ compC i ≅ compC i ≫ appF true
  | false => Iso.refl _
  | true => Iso.refl _

/-- `β` with components `(flip, id)` at `Z`. -/
def strBad : (i : Bool) → insU i ≫ appF true ⟶ appF i ≫ (smallD i).smallPull
  | false => NatTrans.toCatHom₂ { app X := ((twB not).app X, 𝟙 _) }
  | true => (λ_ _).hom ≫ (ρ_ _).inv

/-- The unit law over `Type`, where (11.16) is `inl : F_Z → F_Z ⊕ F_Z` (Axiom 1 fails): it holds
for `β = (id, flip)`, since it constrains only the first component (through `inl`). -/
theorem ty_isLeftLaxUnital : tyF.IsLeftLaxUnital strF := by
  intro i; cases i
  · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun _ => rfl))
  · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
      Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))

/-- The unit law fails for `β = (flip, id)`: its action restricted along `inl` is `flip`, not the
identity. Catches a unit law read through `inr`, or through the unit instead of the counit. -/
theorem ty_not_isLeftLaxUnital : ¬ tyF.IsLeftLaxUnital strBad := fun h => by
  have h1 : (false : Bool) = true :=
    congrArg (fun (η : tyF.app false ⟶ tyF.app false) =>
      (TypeCat.homEquiv (X := PUnit × Bool) (Y := PUnit × Bool) (η.toNatTrans.app PUnit)
        ((), true)).2) (h false)
  exact Bool.noConfusion h1

/-- Associativity over `Type` with `comp^!` the swap: `β = (id, flip)` with the square
`(flip, flip)` along `comp^!`. -/
theorem ty_isLeftLaxAssociative : tyF.IsLeftLaxAssociative tyT compCommF strF := by
  intro i; cases i
  · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
      Prod.ext (tyHom_ext fun p => by obtain ⟨x, b⟩ := p; cases b <;> rfl)
        (tyHom_ext fun _ => rfl)))
  · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
      Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))

/-- Associativity fails for the same `β` with the trivial square along `comp^!`: the square is
not determined by `F` here, and the law reads it. -/
theorem ty_not_isLeftLaxAssociative :
    ¬ tyF.IsLeftLaxAssociative tyT compCommRefl strF := fun h => by
  have h1 : (true : Bool) = false :=
    congrArg (fun η => (((η : _ ⟶ _).toNatTrans.app PUnit).1 ((), true)).2) (h false)
  exact Bool.noConfusion h1

/-- The left-lax unital functor over `Type`: `F_Z = − × Bool`, `β = (id, flip)`, square
`(flip, flip)` along the swap. -/
def tyLax : LeftLaxUnitalLocalGlobalFunctor tyT where
  toLocalGlobalFunctor := tyF
  compComm := compCommF
  str := strF
  isLeftLaxUnital := ty_isLeftLaxUnital
  isLeftLaxAssociative := ty_isLeftLaxAssociative

/-- `(twB φ, twB ψ)` on `(− × Bool, − × Bool)`. -/
def twB2 (φ ψ : Bool → Bool) : prodB2 ⟶ prodB2 where
  app p := ((twB φ).app p.1, (twB ψ).app p.2)

/-- The components `twB φ` at `Z` and `(twB φ, twB ψ)` at `Z⊆`. -/
def baseApp (φ ψ : Bool → Bool) : (i : Bool) → appF i ⟶ appF i
  | false => (twB φ).toCatHom₂
  | true => (twB2 φ ψ).toCatHom₂

/-- The endomorphism `baseApp φ ψ` of `F` in `Funct^{loc→glob}`. -/
def baseHom (φ ψ : Bool → Bool) : LocalGlobalFunctor.Hom tyF tyF where
  app := baseApp φ ψ
  comm i := by
    cases i
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun _ => rfl))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))

/-- A non-invertible endomorphism of `tyLax`: `b ↦ true` at `Z`, `(b ↦ true, b ↦ false)` at `Z⊆`. -/
def tyHom : LeftLaxUnitalLocalGlobalFunctor.Hom tyLax tyLax where
  base := baseHom (fun _ => true) (fun _ => false)
  compComm_comm i := by
    cases i
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))
  str_comm i := by
    cases i
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun _ => rfl)))

/-- `ι_{left-lax→all}` is not full: the endomorphism `(id, (id, b ↦ true))` of the underlying
local-to-global functor of `tyLax` does not commute with `β`. Catches morphisms that need not
respect the left-lax structure. -/
theorem ty_forget_not_full : ¬ (LeftLaxUnitalLocalGlobalFunctor.forget tyT).Full := fun h => by
  obtain ⟨⟨base, _, sc⟩, hg⟩ :=
    (LeftLaxUnitalLocalGlobalFunctor.forget tyT).map_surjective (X := tyLax) (Y := tyLax)
      (baseHom id fun _ => true)
  change base = baseHom id fun _ => true at hg
  subst hg
  have h1 : (true : Bool) = false :=
    congrArg (fun η => (((η : _ ⟶ _).toNatTrans.app PUnit).2 ((), false)).2) (sc false)
  exact Bool.noConfusion h1

/-- Composition data over `tySetting` with `comp^! = Id`. -/
abbrev tyT₀ : UnitalComposition tySetting where
  compLoc _ := 𝟙 Ty2
  compGlob _ := 𝟙 Ty2
  insUnitComp _ := Iso.refl _
  smallPullComp _ := Iso.refl _

/-- `(A, B) ↦ (A × Bool, ∅)`. -/
def prodE2 : Type × Type ⥤ Type × Type where
  obj p := (p.1 × Bool, PEmpty)
  map f := (↾(Prod.map f.1 id), 𝟙 _)

/-- `F_Z = − × Bool`, `F_{Z⊆} = (− × Bool, ∅)`. -/
def appE : (i : Bool) → lev i ⟶ lev i
  | false => prodB.toCatHom
  | true => prodE2.toCatHom

/-- The local-to-global functor with `F_{Z⊆} = (− × Bool, ∅)`; (11.16) is
`inl : F_Z → F_Z ⊕ ∅`, invertible (Axiom 1 holds at `Z`). -/
def tyE : LocalGlobalFunctor tySetting where
  app := appE
  diagComm i := match i with
    | false => Iso.refl _
    | true => Iso.refl _

/-- `β` with components `(id, ∅ → −)` at `Z`. -/
def strE : (i : Bool) → insU i ≫ appE true ⟶ appE i ≫ (smallD i).smallPull
  | false => NatTrans.toCatHom₂
      { app _ := (𝟙 _, ↾PEmpty.elim)
        naturality _ _ _ := Prod.ext rfl (tyHom_ext fun x => x.elim) }
  | true => (λ_ _).hom ≫ (ρ_ _).inv

/-- The left-lax unital functor `tyE` over `tyT₀`. -/
def tyLaxE : LeftLaxUnitalLocalGlobalFunctor tyT₀ where
  toLocalGlobalFunctor := tyE
  compComm _ := Iso.refl _
  str := strE
  isLeftLaxUnital i := by
    cases i
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun _ => rfl))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun x => x.elim)))
  isLeftLaxAssociative i := by
    cases i
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun x => x.elim)))
    · exact Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        Prod.ext (tyHom_ext fun _ => rfl) (tyHom_ext fun x => x.elim)))

/-- Axiom 1 at `Z` for `tyE`: (11.16) `inl` has inverse `[id, ∅ → −]`. -/
instance isIso_tyE_insUnitUnit : IsIso (tyLaxE.toLocalGlobalFunctor.insUnitUnit false) :=
  ⟨⟨NatTrans.toCatHom₂
      { app X := (↾(Sum.elim id PEmpty.elim) : (X × Bool) ⊕ PEmpty ⟶ X × Bool)
        naturality _ _ _ := tyHom_ext fun x => by rcases x with x | x; rfl; exact x.elim },
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun _ => rfl)),
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => tyHom_ext fun x => by
      rcases x with x | x; rfl; exact x.elim))⟩⟩

/-- A concrete instance of `str_eq_axiomTwoMap`: over `Type`, where Axiom 1 holds at `Z`, the
left-lax structure map of `tyLaxE` is (11.41). -/
theorem tyE_str_eq_axiomTwoMap :
    tyLaxE.str false = tyLaxE.toLocalGlobalFunctor.axiomTwoMap false :=
  str_eq_axiomTwoMap tyLaxE false

end AlgebraicGeometry.RanSpace.LeftLaxUnitalSanity
