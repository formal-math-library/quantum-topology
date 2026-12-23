import Canon.AlgebraicGeometry.AffineGrassmannian.IwahoriGroup
import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Induction
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Canon.AlgebraicGeometry.Stack.BunG.Parahoric
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalCategory.MonoidalLeftAction
  Functor.LaxMonoidal

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The spherical Hecke action `f ⋆ v = ∫ f(g) (g·v) dg`, on `K`-fixed `v`, with `vol K = 1`:
`Σ_{gK ∈ G/K} f(g) ρ(g) v` (`f` right `K`-invariant).
See more: frenkel-lectures-langlands-cft, equation (2.6), p. 30.
Catalogue: rt-def-hecke-eigenvalue-satake-parameter. -/
def sphericalHeckeAction (ρ : Representation k G V) (K : Subgroup G) (f : G → k) : V →ₗ[k] V :=
  ∑ᶠ q : G ⧸ K, f (Quotient.out q) • ρ (Quotient.out q)

/-- `φ` is the Hecke character of `ρ` at `K`: some nonzero `K`-fixed `v` has `f ⋆ v = φ(f) v` for
every `K`-bi-invariant `f` supported on finitely many cosets `gK` (for `GL_n(F_x)`,
`K = GL_n(O_x)`, `ρ` unramified irreducible, `v` spans `ρ^K`).
See more: frenkel-lectures-langlands-cft, equation (2.6), p. 30.
Catalogue: rt-def-hecke-eigenvalue-satake-parameter. -/
def IsSphericalCharacter (ρ : Representation k G V) (K : Subgroup G) (φ : (G → k) → k) : Prop :=
  ∃ v ∈ invariants (ρ.comp K.subtype), v ≠ 0 ∧ ∀ f : G → k, (∀ a ∈ K, ∀ g, f (a * g) = f g) →
    (∀ a ∈ K, ∀ g, f (g * a) = f g) → {q : G ⧸ K | f (Quotient.out q) ≠ 0}.Finite →
      ρ.sphericalHeckeAction K f v = φ f • v

end Representation

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {R : Type u₂} [Category.{v₂} R] {Bun X : C}

/-- The eigenvalue side `(V ↦ V^E, M) ↦ (V ↦ V^E ⊠ M = pr_X^* V^E ⊗ pr_Bun^* M)`, functorial in
`V ↦ V^E` and in `M`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def eigenKernel : (R ⥤ F.D X) ⥤ F.D Bun ⥤ R ⥤ F.D (X ⊗ Bun) :=
  (Functor.whiskeringRight R _ _).obj (F.pull (fst X Bun)) ⋙
    (F.pull (snd X Bun) ⋙ (curriedTensor _).flip ⋙ Functor.whiskeringRight R _ _).flip

variable [MonoidalCategory R]

/-- Fusion data for the Hecke functors `H_V : D(Bun) ⥤ D(X × Bun)`, in the form of a bimodule. The
Hecke functors at the same point of `X`, relative over `X`, are an action of the monoidal category
`R = Rep(^LG)` on `D(X × Bun)`, here written on the right:
`N ⊙ᵣ (V ⊗ W) ≅ (N ⊙ᵣ V) ⊙ᵣ W`, coherently. This action commutes, coherently, with that of `D(X)` by
`A ⊙ₗ N = pr_X^*A ⊗ N`. The Hecke functor `H_V` is `M ↦ pr_Bun^*M ⊙ᵣ V`, naturally in `V` and `M`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
See more: beilinson-drinfeld-hitchin, §5.4.1.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
structure HeckeFusion (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) where
  /-- The action of `Rep(^LG)` on `D(X × Bun)` by the Hecke functors relative over `X`. -/
  [action : MonoidalRightAction R (F.D (X ⊗ Bun))]
  /-- It commutes with the action of `D(X)` by `pr_X^*A ⊗ N`. -/
  [bimodule : letI := MonoidalLeftAction.ofMonoidalFunctor (F.D (X ⊗ Bun)) (F.pull (fst X Bun))
    BimoduleAction (F.D X) R (F.D (X ⊗ Bun))]
  /-- `H_V(M) ≅ pr_Bun^*M ⊙ᵣ V`. -/
  iso : H ≅ MonoidalRightAction.curriedAction R (F.D (X ⊗ Bun)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (F.pull (snd X Bun))

namespace HeckeFusion

open MonoidalRightAction

variable {F} {H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)} (Φ : F.HeckeFusion H)

/-- The Hecke functor `W ↦ Δ^*(H_W ⊠ id_X) : D(X × Bun) ⥤ D(X × Bun)` relative over `X`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def rel : R ⥤ F.D (X ⊗ Bun) ⥤ F.D (X ⊗ Bun) :=
  letI := Φ.action
  MonoidalRightAction.curriedAction R (F.D (X ⊗ Bun))

/-- `Δ^*(H_{V ⊗ W} ⊠ id_X)` is `Δ^*(H_V ⊠ id_X)` followed by `Δ^*(H_W ⊠ id_X)`.
See more: beilinson-drinfeld-hitchin, §5.4.1.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def _root_.ComplementaryLemmas.HeckeFusion.relTensor (V W : R) :
    Φ.rel.obj (V ⊗ W) ≅ Φ.rel.obj V ⋙ Φ.rel.obj W :=
  letI := Φ.action
  NatIso.ofComponents (fun N => αᵣ N V W) fun {N N'} f => by
    change f ⊵ᵣ (V ⊗ W) ≫ (αᵣ N' V W).hom = (αᵣ N V W).hom ≫ (f ⊵ᵣ V) ⊵ᵣ W
    rw [actionHomLeft_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The fusion `H_{V ⊗ W} ≅ Δ^*(H_W ⊠ id_X) ∘ H_V` on the diagonal.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def fusion (V W : R) : H.obj (V ⊗ W) ≅ H.obj V ⋙ Φ.rel.obj W :=
  Φ.iso.app (V ⊗ W) ≪≫
    Functor.isoWhiskerLeft (F.pull (snd X Bun)) (ComplementaryLemmas.HeckeFusion.relTensor Φ V W) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Φ.iso.app V).symm (Φ.rel.obj W)

/-- Base change `Δ^*(H_W ⊠ id_X)(pr_X^*A ⊗ pr_Bun^*M) ≅ pr_X^*A ⊗ H_W(M)`, natural in `A`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def proj (W : R) (M : F.D Bun) :
    F.pull (fst X Bun) ⋙ tensorRight ((F.pull (snd X Bun)).obj M) ⋙ Φ.rel.obj W ≅
      F.pull (fst X Bun) ⋙ tensorRight ((H.obj W).obj M) :=
  letI := Φ.action
  letI := MonoidalLeftAction.ofMonoidalFunctor (F.D (X ⊗ Bun)) (F.pull (fst X Bun))
  letI := Φ.bimodule
  NatIso.ofComponents (fun A => BimoduleAction.middleAssoc A ((F.pull (snd X Bun)).obj M) W ≪≫
    whiskerLeftIso _ ((Φ.iso.app W).app M).symm) fun {A B} f => by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (BimoduleAction.middleAssoc_naturality_left f _ W)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (whisker_exchange _ _).symm

end HeckeFusion

/-- `Aut_E`: Hecke eigensheaves with eigenvalue `E`, i.e. `M ∈ D(Bun_G)` with isomorphisms
`ı_V : H_V(M) ≅ V^E ⊠ M` natural in `V` and compatible with `⊗` on `Rep(^LG)`: `ı_{V ⊗ W}` is
`H_{V ⊗ W}(M) ≅ Δ^*(H_W ⊠ id)(H_V M) ≅ Δ^*(H_W ⊠ id)(V^E ⊠ M) ≅ V^E ⊠ H_W(M) ≅ V^E ⊠ W^E ⊠ M`
followed by `V^E ⊗ W^E ≅ (V ⊗ W)^E`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
structure AutE (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (VE : R ⥤ F.D X) [VE.Monoidal]
    (Φ : F.HeckeFusion H) where
  /-- The underlying object `M ∈ D(Bun_G)`. -/
  obj : F.D Bun
  /-- The isomorphisms `ı_V : H_V(M) ≅ V^E ⊠ M`. -/
  iso : H.flip.obj obj ≅ (F.eigenKernel.obj VE).obj obj
  /-- `ı_{V ⊗ W}` is the composite of `ı_V` and `ı_W` through fusion on the diagonal. -/
  iso_tensor (V W : R) : iso.hom.app (V ⊗ W) =
    (Φ.fusion V W).hom.app obj ≫ (Φ.rel.obj W).map (iso.hom.app V) ≫
      (Φ.proj W obj).hom.app (VE.obj V) ≫ (F.pull (fst X Bun)).obj (VE.obj V) ◁ iso.hom.app W ≫
      (α_ _ _ _).inv ≫ (μ (F.pull (fst X Bun)) _ _ ≫ (F.pull (fst X Bun)).map (μ VE V W)) ▷
        (F.pull (snd X Bun)).obj obj

namespace AutE

variable {F} {H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)} {VE : R ⥤ F.D X} [VE.Monoidal]
  {Φ : F.HeckeFusion H}

/-- A morphism of `Aut_E`: `u : M ⟶ M'` with `ı'_V ∘ H_V(u) = (V^E ⊠ u) ∘ ı_V` for every `V`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
@[ext]
structure Hom (A B : AutE F H VE Φ) where
  /-- The underlying morphism `M ⟶ M'`. -/
  hom : A.obj ⟶ B.obj
  comm (V : R) : (H.obj V).map hom ≫ B.iso.hom.app V =
    A.iso.hom.app V ≫ ((F.eigenKernel.obj VE).map hom).app V

/-- The category `Aut_E`, composition that of `D(Bun_G)`.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
instance : Category (AutE F H VE Φ) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, fun V => by
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun V => by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, g.comm, reassoc_of% f.comm]⟩

/-- The action of `g ∈ Aut(E)` on `Aut_E`, `(M, {ı_V}) ↦ (M, {g ∘ ı_V})`, through the monoidal
automorphism `g` of `V ↦ V^E`; on morphisms the identity of underlying maps.
See more: frenkel-lectures-langlands-cft, §6.1, p. 66, prose.
Catalogue: rt-con-action-aut-category-aut-e. -/
def autAction (g : VE ≅ VE) [NatTrans.IsMonoidal g.hom] :
    AutE F H VE Φ ⥤ AutE F H VE Φ where
  obj A := ⟨A.obj, A.iso ≪≫ (F.eigenKernel.mapIso g).app A.obj, fun V W => by
    have e : ∀ V, ((F.eigenKernel.map g.hom).app A.obj).app V =
        (F.pull (fst X Bun)).map (g.hom.app V) ▷ (F.pull (snd X Bun)).obj A.obj := fun _ => rfl
    have h1 : (Φ.rel.obj W).map ((F.pull (fst X Bun)).map (g.hom.app V) ▷
          (F.pull (snd X Bun)).obj A.obj) ≫ (Φ.proj W A.obj).hom.app (VE.obj V) =
        (Φ.proj W A.obj).hom.app (VE.obj V) ≫
          (F.pull (fst X Bun)).map (g.hom.app V) ▷ (H.obj W).obj A.obj :=
      (Φ.proj W A.obj).hom.naturality (g.hom.app V)
    have key : (F.pull (fst X Bun)).map (g.hom.app V) ▷ _ ≫
        (F.pull (fst X Bun)).obj (VE.obj V) ◁
          (F.pull (fst X Bun)).map (g.hom.app W) ▷ (F.pull (snd X Bun)).obj A.obj ≫
        (α_ _ _ _).inv ≫ (μ (F.pull (fst X Bun)) _ _ ≫ (F.pull (fst X Bun)).map (μ VE V W)) ▷
          (F.pull (snd X Bun)).obj A.obj =
        (α_ _ _ _).inv ≫ (μ (F.pull (fst X Bun)) _ _ ≫ (F.pull (fst X Bun)).map (μ VE V W)) ▷
          (F.pull (snd X Bun)).obj A.obj ≫
        (F.pull (fst X Bun)).map (g.hom.app (V ⊗ W)) ▷ (F.pull (snd X Bun)).obj A.obj := by
      rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]
      congr 1
      simp only [← comp_whiskerRight, Category.assoc]
      congr 1
      rw [← tensorHom_def_assoc, μ_natural_assoc, ← Functor.map_comp, ← Functor.map_comp,
        NatTrans.IsMonoidal.tensor]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Iso.app_hom, e]
    rw [A.iso_tensor V W]
    dsimp only [Functor.flip_obj_obj, eigenKernel, Functor.comp_obj,
      Functor.whiskeringRight_obj_obj, curriedTensor_obj_obj] at h1 key ⊢
    simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% h1, ← whisker_exchange_assoc, key]⟩
  map {A B} f := by
    refine Hom.mk f.hom fun V => ?_
    simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% f.comm]
    congr 1
    exact congrArg (fun t => NatTrans.app t V) ((F.eigenKernel.map g.hom).naturality f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F H VE Φ) in
/-- The forgetful functor `Aut_E ⥤ D(Bun)`, `(M, ı) ↦ M`. For a monoidal `Dh` acting on `D(Bun)`
and on `Aut_E`, the action lifts to `Aut_E` when `forget` is `Functor.LeftLinear Dh` (lineator
`N ⊙ M ≅ (N ⊙ A).obj`, natural in `N` and `A`, coherent with the unit and associativity); for
`Dh = D^b(P_{I_y})` by convolution on `D(Bun_{G,y})` and `Aut_E` ramified at `y`, the source's
action of `D^b(P_{I_y})`.
See more: frenkel-lectures-langlands-cft, §9.7, p. 119, prose.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
def forget : AutE F H VE Φ ⥤ F.D Bun where
  obj A := A.obj
  map f := f.hom

end AutE

/-- `Aut_E` for `E` ramified at `y`: eigensheaves on `Bun = Bun_{G,y}` for the modified Hecke
functors `H_V : D(Bun_{G,y}) ⥤ D(X° × Bun_{G,y})`, `X° = X ∖ y`, with eigenvalue the `^LG`-local
system `E` on `X°` itself, `V ↦ V^E : R ⥤ D(X°)` monoidal (regular singular, unipotent monodromy
at `y`). It is not taken to be `j^* V^E` for `V ↦ V^E` on `X`: for rigid `R = Rep(^LG)` such
`V^E` are dualizable, hence lisse on `X`, with trivial monodromy at `y`. That case is the instance
`E := VE ⋙ F.pull j`, `j : X° ⟶ X`.
See more: frenkel-lectures-langlands-cft, §9.7, p. 118, prose.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-bun-g-y-e-ramified-y. -/
abbrev RamifiedHeckeEigensheaf {Xo : C} (H : R ⥤ F.D Bun ⥤ F.D (Xo ⊗ Bun)) (E : R ⥤ F.D Xo)
    [E.Monoidal] (Φ : F.HeckeFusion H) : Type _ :=
  AutE F H E Φ

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineFlag

open ComplementaryLemmas ComplementaryLemmas.ShriekSheafFormalism

variable (k : Type u) [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {HB : Type u} [CommRing HB] [HopfAlgebra k HB]

/-- `P_{I_y}`: the `I_y`-equivariant objects of the heart `perv` (perverse sheaves, or D-modules)
of `D(Fl)`, `Fl = G(F_y)/I_y`, for a sheaf theory on the functors of `k`-algebras. Here `I_y` is the
functor `R ↦ I(R)` of groups, acting on `Fl` by left translations.
See more: frenkel-lectures-langlands-cft, §9.7, p. 119, prose.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
abbrev IwahoriHecke (q : H →ₐc[k] HB)
    (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u)) [IsCoherent F]
    (perv : ObjectProperty (F.D (affineFlags k q))) : Type _ :=
  F.CategoricalHecke (iwahoriGroup k q).X perv

/-- The convolution `(M, A) ↦ M ⋆ A = m_!(M ⊠~ A)` of `M ∈ D(Fl)` with `A ∈ P_{I_y}`, for a twisted
product `⊠~` on `LG ×^I Fl = Fl × Fl` and the projection `m`, `[g, x] ↦ g·x`, to the second factor
(`LG = G(F_y)`). On `P_{I_y} × P_{I_y}`, through the inclusion, it is the (non-exact) product
`P_{I_y} × P_{I_y} ⥤ D(Fl)`.
See more: frenkel-lectures-langlands-cft, §9.7, p. 119, prose.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
def iwahoriConvolution (q : H →ₐc[k] HB)
    {F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u)} [IsCoherent F]
    {perv : ObjectProperty (F.D (affineFlags k q))}
    (T : F.TwistedProduct (convolutionFlags k q) perv) :
    F.D (affineFlags k q) × IwahoriHecke k q F perv ⥤ F.D (affineFlags k q) :=
  T.obj ⋙ F.pushShriek (snd _ _)

end AlgebraicGeometry.AffineFlag
