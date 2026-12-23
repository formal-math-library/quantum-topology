import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Commutativity constraints by fusion

Mirković and Vilonen obtain the commutativity constraint of the Satake category by exchanging two
points of a curve.  This file has the formal part of their construction for any monoidal category,
and the tensor structures by fusion of Beilinson and Drinfeld.  For the Satake category of a torus
the constraint itself is `LanglandsStatement.fusionConstraint`.

## Main definitions

* `CategoryTheory.FusionDatum`: functors and isomorphisms as in the construction.
* `CategoryTheory.FusionDatum.commutativity`: the isomorphisms `A₁ ⊗ A₂ ≅ A₂ ⊗ A₁` they give.
* `CategoryTheory.FusionTensorStructure`: tensor products of finite families by fusion.
* `CategoryTheory.signCorrectedCommutativity`: a constraint corrected by signs.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- Fusion data on a monoidal category `P` (Drinfeld, MV §5): `τ° : P ⥤ D(Gr_X)` fully
faithful, `(A, B) ↦ pH⁰(A ⊠ B)|_U` into `D((Gr_X × Gr_X)|_U)`, `σ^*` there with
`(A ⊠ B)|_U ≅ σ^*(B ⊠ A)|_U`, `j_!*` into `D(Gr_{X²})`, `σ^*` there with `j_!* σ^* ≅ σ^* j_!*`,
`i° : D(Gr_{X²}) ⥤ D(Gr_X)` with `i°σ^* ≅ i°` (`σ` fixes `Δ`), and the fusion isomorphism
`τ°(A₁ * A₂) ≅ i° j_!* pH⁰(τ°A₁ ⊠ τ°A₂)|_U` (5.10).  The categories, functors and isomorphisms are
arbitrary here.  For MV `τ° = τ^*[1]`, and the isomorphism on `U` is the exchange of `τ^*A₁` and
`τ^*A₂`, shifted by `[2]`: by the rule of signs for complexes the exchange of the shifted factors
`τ^*A₁[1]` and `τ^*A₂[1]` is minus it, and would give minus the constraint.
See more: mirkovic-vilonen-geometric-satake, §5, pp. 17-18, eqs. (5.9)-(5.11).
Catalogue: rt-con-commutativity-constraint-via-fusion-product. -/
structure FusionDatum (P : Type*) [Category P] [MonoidalCategory P] (DX : Type*) [Category DX]
    (DX2 : Type*) [Category DX2] (DU : Type*) [Category DU] where
  /-- `τ°`. -/ spread : P ⥤ DX
  /-- `τ°` is fully faithful. -/ spreadFullyFaithful : spread.FullyFaithful
  /-- `(A, B) ↦ pH⁰(A ⊠ B)|_U`. -/ ext : DX × DX ⥤ DU
  /-- `σ^*` on `(Gr_X × Gr_X)|_U`. -/ swap : DU ⥤ DU
  /-- `(A ⊠ B)|_U ≅ σ^*(B ⊠ A)|_U`. -/ extSwap : ext ≅ Prod.swap DX DX ⋙ ext ⋙ swap
  /-- `j_!*`. -/ ic : DU ⥤ DX2
  /-- `σ^*` on `Gr_{X²}`. -/ swap₂ : DX2 ⥤ DX2
  /-- `j_!* σ^* ≅ σ^* j_!*`. -/ icSwap : swap ⋙ ic ≅ ic ⋙ swap₂
  /-- `i°`. -/ restrictDiag : DX2 ⥤ DX
  /-- `i° σ^* ≅ i°`. -/ restrictSwap : swap₂ ⋙ restrictDiag ≅ restrictDiag
  /-- `τ°(A₁ * A₂) ≅ i° j_!* pH⁰(τ°A₁ ⊠ τ°A₂)|_U`. -/
  fusion : tensor P ⋙ spread ≅ spread.prod spread ⋙ ext ⋙ ic ⋙ restrictDiag

variable {P : Type*} [Category P] [MonoidalCategory P] {DX : Type*} [Category DX]
  {DX2 : Type*} [Category DX2] {DU : Type*} [Category DU]

/-- The isomorphism `A₁ * A₂ ≅ A₂ * A₁` of a fusion datum: the chain (5.11)
`τ°(A₁*A₂) ≅ i°j_!*(τ°A₁ ⊠ τ°A₂)|_U ≅ i°j_!*σ^*(τ°A₂ ⊠ τ°A₁)|_U ≅ i°j_!*(τ°A₂ ⊠ τ°A₁)|_U ≅
τ°(A₂*A₁)`, pulled back along `τ°`.  For the isomorphisms of MV it is the commutativity constraint;
for arbitrary ones it is only natural, and a sign in the exchange on `U` changes its sign.
See more: mirkovic-vilonen-geometric-satake, §5, pp. 17-18, eqs. (5.9)-(5.11).
Catalogue: rt-con-commutativity-constraint-via-fusion-product. -/
def FusionDatum.commutativity (Φ : FusionDatum P DX DX2 DU) (A₁ A₂ : P) :
    A₁ ⊗ A₂ ≅ A₂ ⊗ A₁ :=
  Φ.spreadFullyFaithful.preimageIso (Φ.fusion.app (A₁, A₂) ≪≫
    Φ.restrictDiag.mapIso (Φ.ic.mapIso (Φ.extSwap.app (Φ.spread.obj A₁, Φ.spread.obj A₂)) ≪≫
      Φ.icSwap.app _) ≪≫ Φ.restrictSwap.app _ ≪≫ (Φ.fusion.app (A₂, A₁)).symm)

/-- `∗_π : (J → P) ⥤ (J' → P)`, `(M_j) ↦ (∗_{π⁻¹(j')} (M_j)_{j ∈ π⁻¹(j')})_{j'}` (eq. 268),
for a family `∗_J` of fusion functors.
See more: beilinson-drinfeld-hitchin, 5.3.16.
Catalogue: rt-con-fusion-tensor-category-structure-satake-category. -/
def fusionMap {C : Type*} [Category C] (fuse : ∀ (J : Type) [Finite J], (J → C) ⥤ C)
    {J J' : Type} [Finite J] (π : J → J') : (J → C) ⥤ (J' → C) :=
  Functor.pi' fun j' => Functor.pi' (fun j : {j // π j = j'} => Pi.eval (fun _ => C) j.1) ⋙
    fuse {j // π j = j'}

/-- BD's fusion tensor structure on `P`: `∗_J : P^{⊗J} ⥤ P` for finite `J` (on `J → P`), the
compatibility isomorphisms `∗_{J'} ∘ ∗_π ≅ ∗_J` for `π : J ↠ J'` (266), coherent under
`J ↠ J' ↠ J''` (the fibrewise comparison `∗_ρ ∘ ∗_π ≅ ∗_{ρπ}` is (266) on the fibres of `ρ`,
after reindexing `π⁻¹(j')`), the transport `∗_J(M ∘ e) ≅ ∗_{J'}(M)` along bijections
`e : J ≃ J'`, functorial in `e` and equal to (266) along `e` after `∗_{pt} ≅ id` on the singleton
fibres, `∗_{pt} ≅ id`, and the unit `I₀` with `∗_∅ ≅ I₀` and `∗_{J ⊔ pt}(M, I₀) ≅ ∗_J M`, subject
to the unit triangles: at `J = ∅` it is `∗_∅ ≅ I₀` against `∗_{pt}(I₀) ≅ I₀`, and it commutes
with (266) (along `π` and `Option.map π`).
See more: beilinson-drinfeld-hitchin, 5.3.16.
Catalogue: rt-con-fusion-tensor-category-structure-satake-category. -/
structure FusionTensorStructure (C : Type*) [Category C] where
  /-- `∗_J`. -/ fuse (J : Type) [Finite J] : (J → C) ⥤ C
  /-- (266): `∗_{J'} ∘ ∗_π ≅ ∗_J` for `π` surjective. -/
  fuseComp {J J' : Type} [Finite J] [Finite J'] (π : J → J') (hπ : Function.Surjective π) :
    fusionMap fuse π ⋙ fuse J' ≅ fuse J
  /-- `∗_J(M ∘ e) ≅ ∗_{J'} M` for a bijection `e : J ≃ J'`. -/
  fuseEquiv {J J' : Type} [Finite J] [Finite J'] (e : J ≃ J') :
    Pi.comap (fun _ => C) e ⋙ fuse J ≅ fuse J'
  /-- The transport along `Equiv.refl J` is the identity. -/
  fuseEquiv_refl (J : Type) [Finite J] (M : J → C) : (fuseEquiv (Equiv.refl J)).hom.app M = 𝟙 _
  /-- The transport along `e.trans e'` is the transport along `e`, then along `e'`. -/
  fuseEquiv_trans {J J' J'' : Type} [Finite J] [Finite J'] [Finite J''] (e : J ≃ J')
    (e' : J' ≃ J'') (M : J'' → C) : (fuseEquiv (e.trans e')).hom.app M =
      (fuseEquiv e).hom.app (fun j' => M (e' j')) ≫ (fuseEquiv e').hom.app M
  /-- The isomorphisms (266) are coherent under `J ↠ J' ↠ J''`. -/
  fuseComp_comp {J J' J'' : Type} [Finite J] [Finite J'] [Finite J''] (π : J → J')
    (hπ : Function.Surjective π) (ρ : J' → J'') (hρ : Function.Surjective ρ) (M : J → C) :
    (fuseComp ρ hρ).hom.app ((fusionMap fuse π).obj M) ≫ (fuseComp π hπ).hom.app M =
      (fuse J'').map (fun j'' =>
        (fuse {j' // ρ j' = j''}).map (fun j' => (fuseEquiv (J := {j // π j = j'.1})
            (J' := {x : {j // ρ (π j) = j''} // (⟨π x.1, x.2⟩ : {j' // ρ j' = j''}) = j'})
            { toFun := fun j => ⟨⟨j.1, (congrArg ρ j.2).trans j'.2⟩, Subtype.ext j.2⟩
              invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).hom.app (fun x => M x.1.1)) ≫
          (fuseComp (fun x : {j // ρ (π j) = j''} => (⟨π x.1, x.2⟩ : {j' // ρ j' = j''}))
            (fun j' => let ⟨j, hj⟩ := hπ j'.1
              ⟨⟨j, (congrArg ρ hj).trans j'.2⟩, Subtype.ext hj⟩)).hom.app
            (fun x => M x.1)) ≫
        (fuseComp (ρ ∘ π) (hρ.comp hπ)).hom.app M
  /-- `∗_{pt} ≅ id`. -/ fuseUnit : fuse PUnit ≅ Pi.eval (fun _ => C) PUnit.unit
  /-- (266) along a bijection `e` is `∗_{pt} ≅ id` on the fibres `e⁻¹(j') = {e⁻¹ j'}`, then the
  transport along `e⁻¹`. -/
  fuseComp_equiv {J J' : Type} [Finite J] [Finite J'] (e : J ≃ J') (M : J → C) :
    (fuseComp e e.surjective).hom.app M =
      (fuse J').map (fun j' => (fuseEquiv (J := PUnit) (J' := {j // e j = j'})
          { toFun := fun _ => ⟨e.symm j', e.apply_symm_apply j'⟩
            invFun := fun _ => PUnit.unit
            left_inv := fun _ => rfl
            right_inv := fun x => Subtype.ext (e.symm_apply_eq.2 x.2.symm) }).inv.app
          (fun x => M x.1) ≫ fuseUnit.hom.app _) ≫ (fuseEquiv e.symm).hom.app M
  /-- The unit object `I₀`. -/ unit : C
  /-- `∗_∅ ≅ I₀`. -/ fuseEmpty : fuse PEmpty ≅ (Functor.const _).obj unit
  /-- `I₀` is a unit: `∗_{J ⊔ pt}(M, I₀) ≅ ∗_J M`. -/
  fuseOption (J : Type) [Finite J] :
    Functor.pi' (fun o : Option J =>
      o.elim ((Functor.const _).obj unit) (Pi.eval (fun _ => C))) ⋙ fuse (Option J) ≅ fuse J
  /-- The unit triangle at `J = ∅`: `∗_{∅ ⊔ pt}(I₀) ≅ ∗_∅ ≅ I₀` is the transport to `∗_{pt}(I₀)`
  followed by `∗_{pt} ≅ id`. -/
  fuseOption_empty : (fuseOption PEmpty).hom.app PEmpty.elim ≫ fuseEmpty.hom.app _ =
    (fuseEquiv (J := PUnit) (J' := Option PEmpty)
      { toFun := fun _ => none
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun o => by cases o with | none => rfl | some j => exact j.elim }).inv.app
      _ ≫ fuseUnit.hom.app _
  /-- The unit triangle for (266): removing `I₀` after (266) along `Option.map π` is (266) along
  `π` after removing `I₀`, the fibre over `none` being `{none}` (`∗_{pt}(I₀) ≅ I₀`). -/
  fuseComp_option {J J' : Type} [Finite J] [Finite J'] (π : J → J')
    (hπ : Function.Surjective π) (M : J → C) :
    (fuseComp (Option.map π) (fun o' => match o' with
          | none => ⟨none, rfl⟩
          | some j' => (hπ j').elim fun j hj => ⟨some j, congrArg some hj⟩)).hom.app
        ((Functor.pi' fun o : Option J =>
          o.elim ((Functor.const _).obj unit) (Pi.eval (fun _ => C))).obj M) ≫
        (fuseOption J).hom.app M =
      (fuse (Option J')).map (fun o' => match o' with
        | none => (fuseEquiv (J := PUnit) (J' := {o // Option.map π o = none})
            { toFun := fun _ => ⟨none, rfl⟩
              invFun := fun _ => PUnit.unit
              left_inv := fun _ => rfl
              right_inv := fun x => Subtype.ext (Option.map_eq_none_iff.1 x.2).symm }).inv.app _ ≫
            fuseUnit.hom.app _
        | some j' => (fuseEquiv (J := {j // π j = j'}) (J' := {o // Option.map π o = some j'})
            { toFun := fun j => ⟨some j.1, congrArg some j.2⟩
              invFun := fun o => match o with
                | ⟨some j, h⟩ => ⟨j, Option.some_injective _ h⟩
                | ⟨none, h⟩ => nomatch h
              left_inv := fun _ => rfl
              right_inv := fun o => match o with
                | ⟨some _, _⟩ => rfl
                | ⟨none, h⟩ => nomatch h }).inv.app _) ≫
        (fuseOption J').hom.app ((fusionMap fuse π).obj M) ≫ (fuseComp π hπ).hom.app M

/-- The sign-corrected commutativity constraint `c'_{A,B} = (-1)^{p(A)p(B)} c_{A,B}`, for `e` the
idempotents projecting onto the odd part and `⊗` biadditive:
`c'_{A,B} = (𝟙 - 2 e_A ⊗ e_B) ≫ c_{A,B}` (for pure `A, B`, `(-1)^{pq} = 1 - 2pq`, using
`0 ⊗ f = f ⊗ 0 = 0`). On `P_{G(O)}`, `c` is [MV]'s constraint, `p(A_λ) = 2(λ, ρ)`.
See more: fgkv-geometric-whittaker, p. 33–34, unnumbered (within Remark 7.1).
Catalogue: rt-con-sign-corrected-commutativity-constraint-p-g-x. -/
def signCorrectedCommutativity [Preadditive P] [MonoidalPreadditive P]
    (c : ∀ A B : P, A ⊗ B ≅ B ⊗ A) (e : ∀ A : P, A ⟶ A) (he : ∀ A, e A ≫ e A = e A) (A B : P) :
    A ⊗ B ≅ B ⊗ A :=
  have key : (𝟙 _ - (2 : ℤ) • (e A ⊗ₘ e B)) ≫ (𝟙 _ - (2 : ℤ) • (e A ⊗ₘ e B)) = 𝟙 (A ⊗ B) := by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, tensorHom_comp_tensorHom, he]
    abel
  Iso.mk (𝟙 _ - (2 : ℤ) • (e A ⊗ₘ e B)) (𝟙 _ - (2 : ℤ) • (e A ⊗ₘ e B)) key key ≪≫ c A B

end CategoryTheory
