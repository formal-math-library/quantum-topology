import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.RepresentationTheory.GeometricLanglands.Foundations.DModuleComplex
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Localization.Construction

universe v u

open CategoryTheory DiffOpCat HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.GKAction

variable {k g K : Type*} {A : Type u} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} [CommRing A] [Algebra k A] (a : GKAction P A)

/-- A weakly `K`-equivariant D-module on `Y = Spec A`, for an affine group `K` acting on `Y`: a
`D_A`-module `M` with an algebraic action of `K` such that the translation by each `κ` is a morphism
of D-modules over `κ`, `κ (P m) = (κ P κ⁻¹)(κ m)`.

The infinitesimal action `Lie_ξ` of the Lie algebra of `K` is the derivative of the action of `K`,
so it is determined by it.  It is required to satisfy `Lie_ξ (P m) = [σ_ξ, P] m + P Lie_ξ m`, where
`σ_ξ` is the vector field of `ξ` on `Y`; for `Y` of finite type this follows.

The group `K` is given by its regular functions, as part of the pair `(𝔤, K)` that acts on `Y`; the
other elements of `𝔤` play no role.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, §7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
structure WeaklyEquivariantDModule where
  /-- The underlying left `D_A`-module. -/
  obj : ModuleCat.{u} (DiffOps k A)
  /-- `M` as a vector space over `k` (through `k → D_A`, by `isScalarTower`). -/
  [module : Module k obj]
  /-- The scalars of `k` are those of `D_A`: `(c P) m = c (P m)`. -/
  isScalarTower : IsScalarTower k (DiffOps k A) obj
  /-- The action of `K`. -/
  act : Representation k K obj
  /-- Translations are D-morphisms over `κ`: `κ (P m) = (κ P κ⁻¹)(κ m)`. -/
  act_smul : ∀ κ (P : DiffOps k A), ∃ Q : DiffOps k A,
    (∀ f : A, Q.1 f = a.groupAction κ (P.1 ((a.groupAction κ).symm f))) ∧
      ∀ m : obj, act κ (P • m) = Q • act κ m
  /-- The infinitesimal action of the Lie algebra of `K`. -/
  lie : PointDerivation k P.regular.Ring → Module.End k obj
  /-- The action of `K` is algebraic, and its derivative is the infinitesimal action. -/
  isAlgebraic : P.regular.IsAlgebraic act lie
  /-- `Lie_ξ (P m) = [σ_ξ, P] m + P (Lie_ξ m)`. -/
  lie_smul : ∀ ξ (Q : DiffOps k A) (m : obj), lie ξ (Q • m) =
    (derivationOp (a.vectorField (P.lieEquiv ξ)) * Q -
      Q * derivationOp (a.vectorField (P.lieEquiv ξ))) • m + Q • lie ξ m

attribute [instance] WeaklyEquivariantDModule.module

namespace WeaklyEquivariantDModule

variable {a}

/-- Morphisms of `M̂(K\Y)`: the `D`-linear maps that commute with `K`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, §7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
def homSubgroup (M N : a.WeaklyEquivariantDModule) : AddSubgroup (M.obj ⟶ N.obj) where
  carrier := {f | ∀ κ m, f.hom (M.act κ m) = N.act κ (f.hom m)}
  add_mem' hf hg κ m := by
    rw [ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg, map_add]
  zero_mem' κ m := by
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  neg_mem' hf κ m := by
    rw [ModuleCat.hom_neg, LinearMap.neg_apply, LinearMap.neg_apply, hf, map_neg]

/-- The category `M̂(K\Y)` of weakly `K`-equivariant D-modules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
instance category : Category a.WeaklyEquivariantDModule where
  Hom M N := homSubgroup M N
  id M := ⟨𝟙 M.obj, fun _ _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun κ m => (congrArg g.1.hom (f.2 κ m)).trans (g.2 κ _)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Morphisms of `M̂(K\Y)` are added as maps.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
instance preadditive : Preadditive a.WeaklyEquivariantDModule where
  homGroup M N := inferInstanceAs (AddCommGroup ↥(homSubgroup M N))
  add_comp _ _ _ f _ _ := Subtype.ext (Preadditive.add_comp _ _ _ f.1 _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

variable (a) in
/-- The forgetful functor `M̂(K\Y) ⥤ M(Y)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
@[simps] def toDModule : a.WeaklyEquivariantDModule ⥤ ModuleCat.{u} (DiffOps k A) where
  obj M := M.obj
  map f := f.1

/-- The forgetful functor is additive. -/
instance : (toDModule a).Additive where map_add := rfl

variable (a) in
/-- Quasi-isomorphisms of `K̂(K\Y, D)` (Mathlib's `HomotopyCategory` of `Ĉ(K\Y, D)`, complexes
in `M̂(K\Y)`): those of the underlying complexes of D-modules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
def quasiIso : MorphismProperty (HomotopyCategory a.WeaklyEquivariantDModule (.up ℤ)) :=
  (HomotopyCategory.quasiIso _ _).inverseImage ((toDModule a).mapHomotopyCategory (.up ℤ))

variable (a) in
/-- `D̂(K\Y) = D̂(K\Y, D)`: `K̂(K\Y, D)` localized at the quasi-isomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
abbrev DerivedCategory : Type _ := (quasiIso a).Localization

variable (a) in
/-- Forgetting the action, `D̂(K\Y) ⥤ D(Y)`, into `K(Y, D)` localized at the quasi-isomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.6.9.
Catalogue: rt-def-weakly-equivariant-d-module. -/
noncomputable def toDerived : DerivedCategory a ⥤
    (HomotopyCategory.quasiIso (ModuleCat.{u} (DiffOps k A)) (.up ℤ)).Localization :=
  Localization.lift (W := quasiIso a)
    ((toDModule a).mapHomotopyCategory (.up ℤ) ⋙ (HomotopyCategory.quasiIso _ _).Q)
    (fun _ _ _ hf => Localization.inverts
      (HomotopyCategory.quasiIso (ModuleCat.{u} (DiffOps k A)) (.up ℤ)).Q
      (HomotopyCategory.quasiIso (ModuleCat.{u} (DiffOps k A)) (.up ℤ)) _ hf) (quasiIso a).Q

/-- The discrepancy `ξ♮ = Lie_ξ − σ_ξ ∈ End_D(M)` of the two lifts of `ξ ∈ 𝔨 = Lie K` to `M` (BD);
for `C = D(Y)-mod` it is the obstruction `a♯` to strong equivariance (FG).
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, Remark 7.6.10.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.4.
Catalogue: rt-con-discrepancy-action-between-infinitesimal-d-module-lifts-k-ac. -/
noncomputable def natural (M : a.WeaklyEquivariantDModule) (ξ : PointDerivation k P.regular.Ring) :
    M.obj ⟶ M.obj :=
  ModuleCat.ofHom
    { toFun := fun m => M.lie ξ m - derivationOp (a.vectorField (P.lieEquiv ξ)) • m
      map_add' := fun m n => by rw [map_add, smul_add]; abel
      map_smul' := fun Q m => by
        rw [M.lie_smul, RingHom.id_apply, smul_sub, sub_smul, mul_smul, mul_smul]; abel }

variable (a) in
/-- Strongly `K`-equivariant: `ξ♮ = 0` for all `ξ` (`a♯ = 0`); the full subcategory `C^H = M(K\Y)`
of `C^{w,H} = M̂(K\Y)` is `(isStronglyEquivariant a).FullSubcategory`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.4.
Catalogue: rt-def-strongly-equivariant-object. -/
def isStronglyEquivariant : ObjectProperty a.WeaklyEquivariantDModule :=
  fun M => ∀ ξ, M.natural ξ = 0

end WeaklyEquivariantDModule

/-- A `K`-equivariant D-complex: a complex `N` in `M̂(K\Y)` with a morphism `𝔨 ⊗ N → N[-1]`,
`ξ ⊗ n ↦ i_ξ n` (D-linear, `K`- and `Lie`-equivariant), `i_ξ² = 0`, `d i_ξ + i_ξ d = ξ♮`, where `𝔨`
is the Lie algebra of `K`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
structure EquivariantDComplex where
  /-- The complex of weakly `K`-equivariant D-modules. -/
  N : CochainComplex a.WeaklyEquivariantDModule ℤ
  /-- `i_ξ : N^p → N^q`, zero unless `q + 1 = p`. -/
  ι : PointDerivation k P.regular.Ring → ∀ p q : ℤ, (N.X p).obj ⟶ (N.X q).obj
  /-- `i_ξ` has degree `-1`: `i_ξ : N^p → N^q` vanishes unless `q + 1 = p`. -/
  shape : ∀ ξ p q, q + 1 ≠ p → ι ξ p q = 0
  /-- `i_{ξ + η} = i_ξ + i_η`. -/
  ι_add : ∀ ξ η p q, ι (ξ + η) p q = ι ξ p q + ι η p q
  /-- `i_{c ξ} = c i_ξ` for `c ∈ k`. -/
  ι_smul : ∀ (c : k) ξ p q m, (ι (c • ξ) p q).hom m = c • (ι ξ p q).hom m
  /-- `K`-equivariance: `i_{Ad κ ξ} ∘ κ = κ ∘ i_ξ`. -/
  ι_Ad : ∀ κ ξ p q m,
    (ι (PointDerivation.adjoint (P.regular.eval κ) ξ) p q).hom ((N.X p).act κ m) =
      (N.X q).act κ ((ι ξ p q).hom m)
  /-- `Lie`-equivariance: `Lie_η ∘ i_ξ = i_{[η, ξ]} + i_ξ ∘ Lie_η`. -/
  ι_lie : ∀ η ξ p q m, (N.X q).lie η ((ι ξ p q).hom m) =
    (ι ⁅η, ξ⁆ p q).hom m + (ι ξ p q).hom ((N.X p).lie η m)
  /-- `i_ξ ∘ i_ξ = 0`. -/
  ι_ι : ∀ ξ p q r, ι ξ p q ≫ ι ξ q r = 0
  /-- The Cartan formula `d i_ξ + i_ξ d = ξ♮` on `N^p`. -/
  d_ι : ∀ ξ p, ι ξ p (p - 1) ≫ (N.d (p - 1) p).1 + (N.d p (p + 1)).1 ≫ ι ξ (p + 1) p =
    (N.X p).natural ξ

namespace EquivariantDComplex

variable {a}

/-- The DG category `C(B, D)`: chain maps commuting with the `i_ξ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
instance category : Category a.EquivariantDComplex where
  Hom X Y := {f : X.N ⟶ Y.N // ∀ ξ p q, (f.f p).1 ≫ Y.ι ξ p q = X.ι ξ p q ≫ (f.f q).1}
  id X := ⟨𝟙 X.N, fun ξ p q => by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.1 ≫ g.1, fun ξ p q => by
    change ((f.1.f p).1 ≫ (g.1.f p).1) ≫ _ = _ ≫ (f.1.f q).1 ≫ (g.1.f q).1
    rw [Category.assoc, g.2, ← Category.assoc, f.2, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (a) in
/-- `H`-quasi-isomorphisms of `C(B, D)`: isomorphisms on cohomology D-modules.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
def quasiIso : MorphismProperty a.EquivariantDComplex := fun _ _ f =>
  QuasiIso (((WeaklyEquivariantDModule.toDModule a).mapHomologicalComplex (.up ℤ)).map f.1)

variable (a) in
/-- `D(B, D)`: `C(B, D)` localized at the `H`-quasi-isomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
abbrev DerivedCategory : Type _ := (quasiIso a).Localization

variable (a) in
/-- Forgetting the `i_ξ`, `C(B, D) ⥤ Ĉ(K\Y, D)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
@[simps] def forget : a.EquivariantDComplex ⥤ CochainComplex a.WeaklyEquivariantDModule ℤ where
  obj X := X.N
  map f := f.1

variable (a) in
/-- Forgetting the `i_ξ`, `D(B, D) ⥤ D̂(K\Y)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.11.
Catalogue: rt-def-equivariant-d-module. -/
noncomputable def toWeaklyDerived :
    DerivedCategory a ⥤ WeaklyEquivariantDModule.DerivedCategory a :=
  Localization.lift (W := quasiIso a)
    (forget a ⋙ HomotopyCategory.quotient _ _ ⋙ (WeaklyEquivariantDModule.quasiIso a).Q)
    (fun _ _ f hf => Localization.inverts (WeaklyEquivariantDModule.quasiIso a).Q
      (WeaklyEquivariantDModule.quasiIso a) _
      (show WeaklyEquivariantDModule.quasiIso a ((HomotopyCategory.quotient _ _).map f.1) from
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hf)) (quasiIso a).Q

end EquivariantDComplex

end LieAlgebra.GKAction

namespace ComplementaryLemmas

open LieAlgebra

variable {k K C : Type*} [Field k] [Group K] [Category* C] [Preadditive C] [Linear k C]

variable (k) in
/-- The tensor product `V ⊗ X` of a vector space `V` and an object `X` of a `k`-linear category: a
map from it to `Y` is a linear map from `V` to the maps from `X` to `Y`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §19.3.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
structure TensorObject (V : Type*) [AddCommGroup V] [Module k V] (X : C) where
  /-- The object `V ⊗ X`. -/
  obj : C
  /-- The map `x ↦ v ⊗ x`. -/
  incl : V →ₗ[k] (X ⟶ obj)
  /-- The map of a linear map. -/
  desc {Y : C} : (V →ₗ[k] (X ⟶ Y)) → (obj ⟶ Y)
  /-- It is given by the linear map on `v ⊗ X`. -/
  incl_desc {Y : C} (φ : V →ₗ[k] (X ⟶ Y)) (v : V) : incl v ≫ desc φ = φ v
  /-- A map is determined by its restrictions to `v ⊗ X`. -/
  hom_ext {Y : C} {s t : obj ⟶ Y} : (∀ v, incl v ≫ s = incl v ≫ t) → s = t

/-- The map `ℓ ⊗ 1 : V ⊗ X → X` of a linear form `ℓ`. -/
def TensorObject.apply {V : Type*} [AddCommGroup V] [Module k V] {X : C} (T : TensorObject k V X)
    (ℓ : Module.Dual k V) : T.obj ⟶ X :=
  T.desc (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X) ∘ₗ ℓ)

/-- The action `ρ` of the affine group `K` on an object `X` of a `k`-linear category is algebraic,
and its derivative is the action `a` of the Lie algebra of `K`: both come from a map `X → k[K] ⊗ X`,
by its values at the elements of `K` and its derivatives at the unit.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.2 and
§20.9.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
def RegularFunctions.ActsAlgebraically (S : RegularFunctions k K) {X : C} (ρ : K →* End X)
    (a : PointDerivation k S.Ring → End X) : Prop :=
  ∃ (T : TensorObject k S.Ring X) (c : X ⟶ T.obj),
    (∀ κ, ρ κ = c ≫ T.apply (S.eval κ).toLinearMap) ∧
      ∀ ξ, a ξ = c ≫ T.apply (PointDerivation.toForm k S.Ring ξ)

end ComplementaryLemmas

namespace LieAlgebra.GKAction

section Point

open Limits

/-- The trivial action of the pair `(𝔤, K)` on the point `pt = Spec k`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.9.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
def trivial {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    (P : HarishChandraPair k g K) : GKAction P k where
  vectorField := 0
  groupAction := 1
  isAlgebraic := ComplementaryLemmas.RegularFunctions.isAlgebraic_trivial
  vectorField_Ad _ _ _ := (map_zero _).symm

variable {k K : Type v} [Field k] [Group K] (S : ComplementaryLemmas.RegularFunctions k K)
  (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [HasFilteredColimits C] [AB5 C]

/-- `C(pt/H ⊗ C)` for an affine group `H` over `k`, given by its regular functions, and a `k`-linear
abelian category `C` with exact filtered colimits and the trivial `H`-action: a complex `N` in `C`
with an algebraic action of `H` by chain maps and an `𝔥[1]`-action `i_ξ : N^p → N^{p-1}` (`k`-linear
in `ξ`, `H`- and `Lie`-equivariant) with `i_ξ² = 0` and `d i_ξ + i_ξ d = Lie_ξ`.  Here `𝔥` is the
Lie algebra of `H`, and `Lie_ξ` is the derivative of the action of `H`.

`C = Vect_k` is `PointEquivariantComplex.Vect`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.9.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
structure PointEquivariantComplex [HasFilteredColimits C] [AB5 C] where
  /-- The underlying complex in `C`. -/
  N : CochainComplex C ℤ
  /-- The action of `H` on each term. -/
  act : ∀ p, K →* End (N.X p)
  /-- `H` acts by chain maps. -/
  act_d : ∀ κ p q, act p κ ≫ N.d p q = N.d p q ≫ act q κ
  /-- The action of the Lie algebra `𝔥` of `H` on each term. -/
  lie : ∀ p, PointDerivation k S.Ring → End (N.X p)
  /-- The action of `H` is algebraic, and its derivative is the action of `𝔥`. -/
  isAlgebraic : ∀ p, S.ActsAlgebraically (act p) (lie p)
  /-- `i_ξ : N^p → N^q`, zero unless `q + 1 = p`. -/
  ι : PointDerivation k S.Ring → ∀ p q : ℤ, N.X p ⟶ N.X q
  /-- `i_ξ` has degree `-1`. -/
  shape : ∀ ξ p q, q + 1 ≠ p → ι ξ p q = 0
  /-- `i_{ξ + η} = i_ξ + i_η`. -/
  ι_add : ∀ ξ η p q, ι (ξ + η) p q = ι ξ p q + ι η p q
  /-- `i_{c ξ} = c i_ξ` for `c ∈ k`. -/
  ι_smul : ∀ (c : k) ξ p q, ι (c • ξ) p q = c • ι ξ p q
  /-- `H`-equivariance: `i_{Ad κ ξ} ∘ κ = κ ∘ i_ξ`. -/
  ι_Ad : ∀ κ ξ p q, act p κ ≫ ι (PointDerivation.adjoint (S.eval κ) ξ) p q = ι ξ p q ≫ act q κ
  /-- `Lie`-equivariance: `Lie_η ∘ i_ξ = i_{[η, ξ]} + i_ξ ∘ Lie_η`. -/
  ι_lie : ∀ η ξ p q, ι ξ p q ≫ lie q η = ι ⁅η, ξ⁆ p q + lie p η ≫ ι ξ p q
  /-- `i_ξ ∘ i_ξ = 0`. -/
  ι_ι : ∀ ξ p q r, ι ξ p q ≫ ι ξ q r = 0
  /-- The Cartan formula `d i_ξ + i_ξ d = Lie_ξ` on `N^p`. -/
  d_ι : ∀ ξ p, ι ξ p (p - 1) ≫ N.d (p - 1) p + N.d p (p + 1) ≫ ι ξ (p + 1) p = lie p ξ

namespace PointEquivariantComplex

variable {S C}

/-- Morphisms of `C(pt/H ⊗ C)`: chain maps commuting with `H` and with the `i_ξ`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.9.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
instance category : Category (PointEquivariantComplex S C) where
  Hom X Y := {f : X.N ⟶ Y.N // (∀ κ p, X.act p κ ≫ f.f p = f.f p ≫ Y.act p κ) ∧
    ∀ ξ p q, f.f p ≫ Y.ι ξ p q = X.ι ξ p q ≫ f.f q}
  id X := ⟨𝟙 X.N, fun _ _ => by rw [HomologicalComplex.id_f, Category.id_comp, Category.comp_id],
    fun _ _ _ => by rw [HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp,
      Category.comp_id]⟩
  comp f g := ⟨f.1 ≫ g.1,
    fun κ p => by rw [HomologicalComplex.comp_f, ← Category.assoc, f.2.1, Category.assoc,
      g.2.1, Category.assoc],
    fun ξ p q => by rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
      g.2.2, ← Category.assoc, f.2.2, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `C(pt/H ⊗ Vect)`: the case `C = Vect_k = ModuleCat k`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands and affine Kac–Moody algebras*, §20.9.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
abbrev Vect (S : ComplementaryLemmas.RegularFunctions k K) : Type _ :=
  PointEquivariantComplex S (ModuleCat.{v} k)

end PointEquivariantComplex

end Point

end LieAlgebra.GKAction

namespace DiffOpCat

open LieAlgebra

open scoped ModuleCat

variable {k g K : Type*} {A : Type u} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} [CommRing A] [Algebra k A]

/-- A weakly `K`-equivariant Ω-complex on `Y = Spec A`, for an affine group `K` acting on `Y`: an
Ω-complex with an algebraic action of `K` on the graded `O_Y`-module, semilinear over the action on
functions and commuting with the differential.

The group `K` is given by its regular functions, as part of the pair `(𝔤, K)` that acts on `Y`; the
Lie algebra `𝔤` plays no role.
See more: Beilinson–Drinfeld, *Quantization of Hitchin*, §7.6.4.
Catalogue: rt-def-weakly-equivariant-complex. -/
structure WeaklyEquivariantOmegaComplex (a : GKAction P A) where
  /-- The underlying Ω-complex. -/
  toOmegaComplex : OmegaComplex k A
  /-- The action of `K` on each term. -/
  act : K →* ((n : ℤ) → Module.End k (toOmegaComplex.toComplex.X n).module)
  /-- The action on each term is algebraic. -/
  isAlgebraic : ∀ n, ∃ lie, P.regular.IsAlgebraic ((Pi.evalMonoidHom _ n).comp act) lie
  /-- The action is semilinear: `κ (f x) = κ(f) κ(x)`. -/
  act_smul : ∀ κ n (f : A) (x : (toOmegaComplex.toComplex.X n).module),
    act κ n (f • x) = a.groupAction κ f • act κ n x
  /-- The action commutes with the differentials: `d ∘ κ = κ ∘ d`. -/
  act_d : ∀ κ i j x, (toOmegaComplex.toComplex.d i j).1 (act κ i x) =
    act κ j ((toOmegaComplex.toComplex.d i j).1 x)

namespace WeaklyEquivariantOmegaComplex

variable {a : GKAction P A}

/-- The category `Ĉ(K\Y, Ω)`: `A`-linear chain maps commuting with `K`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
instance category : Category (WeaklyEquivariantOmegaComplex a) where
  Hom F G := {f : F.toOmegaComplex ⟶ G.toOmegaComplex //
    ∀ κ n x, (f.1.f n).1 (F.act κ n x) = G.act κ n ((f.1.f n).1 x)}
  id _ := ⟨𝟙 _, fun _ _ _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun κ n x => (congrArg (g.1.1.f n).1 (f.2 κ n x)).trans (g.2 κ n _)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (a) in
/-- Homotopy in `Ĉ(K\Y, Ω)`: an `A`-linear `K`-equivariant homotopy.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
def homotopic : HomRel (WeaklyEquivariantOmegaComplex a) := fun F G f g =>
  ∃ H : Homotopy ((OmegaComplex.inclusion k A).map f.1) ((OmegaComplex.inclusion k A).map g.1),
    (∀ i j, HasOrder 0 (H.hom i j)) ∧
      ∀ κ i j x, (H.hom i j).1 (F.act κ i x) = G.act κ j ((H.hom i j).1 x)

variable (a) in
/-- `K̂(K\Y, Ω)`: `Ĉ(K\Y, Ω)` modulo equivariant homotopy.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
abbrev HomotopyCat : Type _ := CategoryTheory.Quotient (homotopic a)

variable (a) in
/-- Forgetting the action, `K̂(K\Y, Ω) ⥤ K(Y, Ω)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
def toHomotopy : HomotopyCat a ⥤ OmegaHomotopyCategory k A :=
  CategoryTheory.Quotient.lift _
    { obj := fun F => (CategoryTheory.Quotient.functor _).obj F.toOmegaComplex
      map := fun f => (CategoryTheory.Quotient.functor _).map f.1 }
    fun _ _ _ _ ⟨H, h, _⟩ => CategoryTheory.Quotient.sound _ ⟨H, h⟩

variable (a) in
/-- D-quasi-isomorphisms of `K̂(K\Y, Ω)`: those of the underlying Ω-complexes.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
def quasiIso : MorphismProperty (HomotopyCat a) := (dQuasiIso k A).inverseImage (toHomotopy a)

variable (a) in
/-- `D̂(K\Y, Ω)`: `K̂(K\Y, Ω)` localized at the D-quasi-isomorphisms.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
abbrev DerivedCat : Type _ := (quasiIso a).Localization

variable (a) in
/-- Forgetting the action, `D̂(K\Y, Ω) ⥤ D(Y, Ω)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.6.7.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
noncomputable def toDerived : DerivedCat a ⥤ DDerivedCategory k A :=
  Localization.lift (W := quasiIso a) (toHomotopy a ⋙ (dQuasiIso k A).Q)
    (fun _ _ _ hf => Localization.inverts (dQuasiIso k A).Q (dQuasiIso k A) _ hf) (quasiIso a).Q

end WeaklyEquivariantOmegaComplex

end DiffOpCat
