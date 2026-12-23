import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Induction
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Presentable.Finite

universe u v w u₁ v₁ u₂ v₂

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.ArcGroup

open HopfAlgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- The congruence subgroup `ker(L⁺G(R') → G^n(R'))`, `G^n(R') = G(R'[[t]]/tⁿ)` the jet stage.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
def congruence (R' : Type u) [CommRing R'] [Algebra k R'] (n : ℕ) : Subgroup (ArcGroup k H R') :=
  (pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries R') ^ n}))).ker

/-- An action of `L⁺G_S` on an `R`-module `V`: `R'`-linear actions of `G(R'[[t]])` on `R' ⊗_R V`,
natural in the `R`-algebra `R'`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
structure Action (V : Type w) [AddCommGroup V] [Module R V] where
  act (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] :
    ArcGroup k H R' →* Module.End R' (R' ⊗[R] V)
  natural {R' R'' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R''] (φ : R' →ₐ[R] R'')
    (γ : ArcGroup k H R') (x : R' ⊗[R] V) :
    φ.toLinearMap.rTensor V (act R' γ x) = act R''
      (pointsMap k H (PowerSeries.mapAlgHom (φ.restrictScalars k)) γ) (φ.toLinearMap.rTensor V x)

variable {k H R} in
/-- `f : V → W` intertwines the actions: `(id ⊗ f) ∘ γ = γ ∘ (id ⊗ f)` on `R' ⊗_R V`, all `R'`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
def Action.IsEquivariant {V W : Type w} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (ρ : Action k H R V) (σ : Action k H R W) (f : V →ₗ[R] W) : Prop :=
  ∀ (R' : Type u) [CommRing R'] [i : Algebra k R'] [j : Algebra R R'] [IsScalarTower k R R']
    (γ : ArcGroup k H R') (x : R' ⊗[R] V), f.lTensor R' (ρ.act R' γ x) = σ.act R' γ (f.lTensor R' x)

/-- A finite projective `R`-module with an `L⁺G_S`-action factoring through some jet stage `G^n_S`
(trivial on `congruence n`). In the source's category `Rep(L⁺G)_S` these are compact objects.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
structure FDRep where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]
  action : Action k H R carrier
  smooth : ∃ n : ℕ, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'], ∀ γ ∈ congruence k H R' n, action.act R' γ = 1

attribute [instance] FDRep.addCommGroup FDRep.module FDRep.finite FDRep.projective

/-- A morphism of representations: an `L⁺G_S`-equivariant `R`-linear map.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
@[ext]
structure FDRep.Hom (V W : FDRep k H R) where
  hom : V.carrier →ₗ[R] W.carrier
  comm : V.action.IsEquivariant W.action hom

/-- The category of the finite projective representations that factor through a jet stage.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
instance FDRep.category : Category (FDRep k H R) where
  Hom := FDRep.Hom k H R
  id V := ⟨.id, fun _ _ _ _ _ _ _ => by simp only [LinearMap.lTensor_id, LinearMap.id_apply]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun R' _ i j _ γ x => by rw [LinearMap.lTensor_comp_apply,
    f.comm R' (i := i) (j := j) γ x, g.comm R' (i := i) (j := j) γ, ← LinearMap.lTensor_comp_apply]⟩
  id_comp _ := FDRep.Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := FDRep.Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := FDRep.Hom.ext (LinearMap.ext fun _ => rfl)

/-- A representation of `L⁺G_S`, `S = Spec R`, an object of `Rep(L⁺G)_S = colim_n Rep(G^n_S)`: any
`R`-module `V` with an action of `L⁺G_S` in which every vector is fixed by a congruence subgroup.
So `V` is the union of the parts on which `L⁺G_S` acts through the jet stages `G^n_S`.

The source forms the colimit of the derived categories of the stacks `pt/G^n_S`, with a t-structure;
the representations here are the objects of its heart, and no derived category is formed.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
structure Rep where
  /-- The underlying `R`-module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- The action of `L⁺G_S`. -/
  action : Action k H R carrier
  smooth (v : carrier) : ∃ n : ℕ, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'], ∀ γ ∈ congruence k H R' n, action.act R' γ (1 ⊗ₜ v) = 1 ⊗ₜ v

instance (V : Rep k H R) : AddCommGroup V.carrier := V.addCommGroup

instance (V : Rep k H R) : Module R V.carrier := V.module

/-- A morphism of representations: an `L⁺G_S`-equivariant `R`-linear map.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
@[ext]
structure Rep.Hom (V W : Rep k H R) where
  /-- The underlying `R`-linear map. -/
  hom : V.carrier →ₗ[R] W.carrier
  comm : V.action.IsEquivariant W.action hom

/-- The category `Rep(L⁺G)_S` of all representations of `L⁺G_S`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §B.14.1, unnumbered.
Catalogue: rt-def-rep-s-representations-positive-loop-group-scheme. -/
instance Rep.category : Category (Rep k H R) where
  Hom := Rep.Hom k H R
  id V := ⟨.id, fun _ _ _ _ _ _ _ => by simp only [LinearMap.lTensor_id, LinearMap.id_apply]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun R' _ i j _ γ x => by rw [LinearMap.lTensor_comp_apply,
    f.comm R' (i := i) (j := j) γ x, g.comm R' (i := i) (j := j) γ, ← LinearMap.lTensor_comp_apply]⟩
  id_comp _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)

open LieAlgebra LieAlgebra.FormalAffineKacMoody

/-- `Lie(L⁺G) = ker(L⁺G(k[ε]) → L⁺G(k))`, the tangent vectors at `1` of `L⁺G`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §10.1.1.
Catalogue: rt-def-positive-loop-group-l-category-kac-moody-modules-kl. -/
abbrev tangent : Subgroup (ArcGroup k H (DualNumber k)) :=
  (pointsMap k H (PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k))).ker

variable [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g] (κ : LinearMap.BilinForm k g)
  (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- A Harish-Chandra pair `(ĝ_κ, L⁺G)`: `Ad` of `L⁺G(k)` on `U_κ(ĝ)`; `Lie(L⁺G) → 𝔤[[t]] ⊂ ĝ_κ`
(additive, onto `𝔤[[t]]`), with `Ad γ ∘ lie = lie ∘ (γ · γ⁻¹)`. These laws do not pin the pair:
`𝔤` is not tied to `Lie G`, `lie` need not be linear, injective or bracket-preserving, and `Ad`
is free away from `𝔤[[t]]`. The source's canonical pair (`𝔤 = Lie G`, `Ad` the adjoint action
plus the `κ`-residue term on `𝔤((t))`) is not constructed here.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §10.1.1.
Catalogue: rt-def-positive-loop-group-l-category-kac-moody-modules-kl. -/
structure HarishChandraPair where
  Ad : ArcGroup k H k →* (Enveloping k g κ hκ hκs ≃ₐ[k] Enveloping k g κ hκ hκs)
  lie : tangent k H → Enveloping k g κ hκ hκs
  lie_mul (γ δ : tangent k H) : lie (γ * δ) = lie γ + lie δ
  lie_mem (γ) : ∃ u ∈ FormalLoopAlgebra.congruence k g 0, lie γ = loop k g κ hκ hκs u
  lie_surj (u) (hu : u ∈ FormalLoopAlgebra.congruence k g 0) : ∃ γ, lie γ = loop k g κ hκ hκs u
  Ad_lie (γ : ArcGroup k H k) (δ : tangent k H) : Ad γ (lie δ) = lie ⟨_,
    Subgroup.Normal.conj_mem inferInstance (δ : ArcGroup k H (DualNumber k)) δ.2
      (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ)⟩

/-- An object of `KL(G, κ)` relative to a pair `P`: a smooth `ĝ_κ`-module with an `L⁺G`-action
whose derivative is the action of `𝔤[[t]] ⊂ ĝ_κ` through `P.lie` and which is `P.Ad`-equivariant.
It is the source's `KL(G, κ)` only at the canonical pair, which is not constructed here.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §10.1.1.
Catalogue: rt-def-positive-loop-group-l-category-kac-moody-modules-kl. -/
structure KazhdanLusztig (P : HarishChandraPair k H g κ hκ hκs) where
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [module : Module (Enveloping k g κ hκ hκs) carrier]
  [moduleK : Module k carrier]
  [tower : IsScalarTower k (Enveloping k g κ hκ hκs) carrier]
  smooth : LieAlgebra.FormalAffineKacMoody.IsSmooth k g κ hκ hκs carrier
  action : Action k H k carrier
  lie_act (γ : tangent k H) (m : carrier) :
    action.act (DualNumber k) γ (1 ⊗ₜ m) = 1 ⊗ₜ m + DualNumber.eps ⊗ₜ (P.lie γ • m)
  Ad_act (γ : ArcGroup k H k) (u : Enveloping k g κ hκ hκs) (m : carrier) :
    TensorProduct.lid k carrier (action.act k γ (1 ⊗ₜ (u • m))) =
      P.Ad γ u • TensorProduct.lid k carrier (action.act k γ (1 ⊗ₜ m))

attribute [instance] KazhdanLusztig.addCommGroup KazhdanLusztig.module KazhdanLusztig.moduleK
  KazhdanLusztig.tower

/-- A morphism of `KL(G, κ)`: a `ĝ_κ`-linear, `L⁺G`-equivariant map.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §10.1.1.
Catalogue: rt-def-positive-loop-group-l-category-kac-moody-modules-kl. -/
@[ext]
structure KazhdanLusztig.Hom {P : HarishChandraPair k H g κ hκ hκs}
    (M N : KazhdanLusztig.{u, v, w} k H g κ hκ hκs P) where
  hom : M.carrier →ₗ[k] N.carrier
  hom_smul (u : Enveloping k g κ hκ hκs) (m : M.carrier) : hom (u • m) = u • hom m
  comm : M.action.IsEquivariant N.action hom

/-- The category `KL(G, κ)`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §10.1.1.
Catalogue: rt-def-positive-loop-group-l-category-kac-moody-modules-kl. -/
instance KazhdanLusztig.category (P : HarishChandraPair k H g κ hκ hκs) :
    Category (KazhdanLusztig.{u, v, w} k H g κ hκ hκs P) where
  Hom := KazhdanLusztig.Hom k H g κ hκ hκs
  id M := ⟨.id, fun _ _ => rfl, fun _ _ _ _ _ _ _ => by
    simp only [LinearMap.lTensor_id, LinearMap.id_apply]⟩
  comp φ ψ := ⟨ψ.hom ∘ₗ φ.hom, fun u m => by simp only [LinearMap.comp_apply, φ.hom_smul,
    ψ.hom_smul], fun R' _ i j _ γ x => by rw [LinearMap.lTensor_comp_apply, φ.comm R' (i := i)
      (j := j) γ x, ψ.comm R' (i := i) (j := j) γ, ← LinearMap.lTensor_comp_apply]⟩
  id_comp _ := KazhdanLusztig.Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := KazhdanLusztig.Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := KazhdanLusztig.Hom.ext (LinearMap.ext fun _ => rfl)

end AlgebraicGeometry.ArcGroup

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] (oblv : E ⥤ C)

/-- The objects of `C^H` whose image under `oblv : C^H → C` is compact (finitely presentable).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.2.1, unnumbered.
Catalogue: rt-con-renormalized-h-equivariant-category-c-h-ren. -/
def compactImage : ObjectProperty E :=
  (ObjectProperty.isFinitelyPresentable.{v₁} C).inverseImage oblv

/-- `C^{H,ren}`: the ind-completion of the objects of `C^H` with compact image in `C`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.2.1, unnumbered.
Catalogue: rt-con-renormalized-h-equivariant-category-c-h-ren. -/
abbrev Renormalized : Type _ := Ind oblv.compactImage.FullSubcategory

/-- The functor (1.3) `C^{H,ren} → C^H`: the ind-extension (left Kan extension along
`Ind.yoneda`) of the inclusion `(C^{H,ren})^c ↪ C^H`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §1.2.1, unnumbered.
Catalogue: rt-con-renormalized-h-equivariant-category-c-h-ren. -/
def renormalizedForget [(Ind.yoneda (C := oblv.compactImage.FullSubcategory)).HasLeftKanExtension
    oblv.compactImage.ι] : oblv.Renormalized ⥤ E :=
  (Ind.yoneda (C := oblv.compactImage.FullSubcategory)).leftKanExtension oblv.compactImage.ι

end CategoryTheory.Functor
