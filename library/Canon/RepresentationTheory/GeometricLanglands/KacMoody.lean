import Canon.AlgebraicGeometry.Prestack.SheafOfCategories.Functor
import Canon.AlgebraicGeometry.RanSpace.DisjointLocus
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Duality
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Elements
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.LaurentSeries

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open scoped TensorProduct

namespace SSet

/-- The *fibre product* `C' ×_C C''` of ∞-categories: triples `(c', c'', φ : p c' ≃ q c'')`, the
pullback of `(ev₀, ev₁) : C^J ⟶ C × C` along `p × q`, `J` the walking isomorphism.
See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, §1.1.8, unnumbered.
Catalogue: rt-con-pullback-∞-categories. -/
noncomputable def fiberProduct {C' C C'' : SSet.{u}} (p : C' ⟶ C) (q : C'' ⟶ C) : SSet.{u} :=
  pullback (lift (lift (const (coherentIso.x₀ : coherentIso.{u} _⦋0⦌)) (𝟙 _) ≫ (ihom.ev _).app C)
    (lift (const coherentIso.x₁) (𝟙 _) ≫ (ihom.ev _).app C)) (p ⊗ₘ q)

/-- The leg `C' ×_C C'' → C'`, `(c', c'', φ) ↦ c'`.
See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, §1.1.8, unnumbered.
Catalogue: rt-con-pullback-∞-categories. -/
noncomputable def fiberProduct.fst {C' C C'' : SSet.{u}} (p : C' ⟶ C) (q : C'' ⟶ C) :
    fiberProduct p q ⟶ C' :=
  pullback.snd _ _ ≫ CartesianMonoidalCategory.fst C' C''

/-- The leg `C' ×_C C'' → C''`, `(c', c'', φ) ↦ c''`.
See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, §1.1.8, unnumbered.
Catalogue: rt-con-pullback-∞-categories. -/
noncomputable def fiberProduct.snd {C' C C'' : SSet.{u}} (p : C' ⟶ C) (q : C'' ⟶ C) :
    fiberProduct p q ⟶ C'' :=
  pullback.snd _ _ ≫ CartesianMonoidalCategory.snd C' C''

/-- The path map `C' ×_C C'' → C^J`, `(c', c'', φ) ↦ φ`, `J` the walking isomorphism.
See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, §1.1.8, unnumbered.
Catalogue: rt-con-pullback-∞-categories. -/
noncomputable def fiberProduct.path {C' C C'' : SSet.{u}} (p : C' ⟶ C) (q : C'' ⟶ C) :
    fiberProduct p q ⟶ (ihom coherentIso.{u}).obj C :=
  pullback.fst _ _

/-- *Semi-infinite cohomology* `BRST_{n'} = ⟨k, -⟩ : L(n')-mod → Vect`, `⟨-, -⟩` the evaluation
`ev : M^∨ × M → V` of a duality datum of the DG category `M = L(n')-mod` over `V = Vect`, and
`k ∈ M^∨` the trivial representation, transported along the self-duality `M^∨ ≃ M`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.3, unnumbered.
Catalogue: rt-def-semi-infinite-cohomology. -/
noncomputable def brst {V : SSet.{u}} {μ : MonoidalData V} {M : DGCat.{w} V μ}
    (D : M.DualityDatum) (k : D.dual.carrier _⦋0⦌) : M.carrier ⟶ V :=
  lift (const k) (𝟙 M.carrier) ≫ D.ev

/-- *`χ`-twisted semi-infinite cohomology* `BRST_{n',χ}(-) = BRST_{n'}(- ⊗ χ)`, `τ` the tensor
product of `L(n')`-modules and `kχ` the character module of `χ`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.16, unnumbered.
Catalogue: rt-def-twisted-semi-infinite-cohomology. -/
noncomputable def brstTwisted {V : SSet.{u}} {μ : MonoidalData V} {M : DGCat.{w} V μ}
    (D : M.DualityDatum) (τ : M.carrier ⊗ M.carrier ⟶ M.carrier) (k : D.dual.carrier _⦋0⦌)
    (kχ : M.carrier _⦋0⦌) : M.carrier ⟶ V :=
  lift (𝟙 M.carrier) (const kχ) ≫ τ ≫ brst D k

end SSet

namespace LieAlgebra

/-- The *factorization character* `χ : L(n') → 𝔾_a` at a point, infinitesimally: a linear form on
`n'((t)) = k((t)) ⊗ n'` vanishing on brackets `(fg) ⊗ ⁅x, y⁆` and on `L⁺(n') = k[[t]] ⊗ n'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §12.5.16, unnumbered.
Catalogue: rt-def-factorization-character-n-induced-map-additive-group. -/
structure LoopCharacter (k n : Type*) [Field k] [LieRing n] [LieAlgebra k n] where
  /-- The linear form `n'((t)) → k`. -/
  toLinearMap : LaurentSeries k ⊗[k] n →ₗ[k] k
  map_lie (f g : LaurentSeries k) (x y : n) : toLinearMap ((f * g) ⊗ₜ ⁅x, y⁆) = 0
  map_arc (f : PowerSeries k) (x : n) : toLinearMap ((f : LaurentSeries k) ⊗ₜ x) = 0

end LieAlgebra

noncomputable section

namespace ComplementaryLemmas.FactorizationGeometry

open AlgebraicGeometry AlgebraicGeometry.Prestack AlgebraicGeometry.AffineScheme

section TotalSpace

variable {B : Scheme.{u}} (Y : (AffineOver B)ᵒᵖ ⥤ Type u)

/-- The restriction of a point `y` of `Y` over `S → B` along a map `g : T → S` of affine
schemes, as the pair of the composite `T → S → B` and the point `g^* y` of `Y` over it.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.1.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def totalMap {S : AffineOver B} (y : Y.obj (.op S)) {T : AffineScheme.{u}} (g : T ⟶ S.left) :
    Σ σ : forgetToScheme.obj T ⟶ B, Y.obj (.op (CostructuredArrow.mk σ)) :=
  ⟨forgetToScheme.map g ≫ S.hom,
    Y.map (CostructuredArrow.homMk g : CostructuredArrow.mk _ ⟶ S).op y⟩

/-- `totalMap` along the underlying map of a map `g` over `B` is the restriction along `g`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.1.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
theorem totalMap_left {S : AffineOver B} (y : Y.obj (.op S)) {T : AffineScheme.{u}}
    {τ : forgetToScheme.obj T ⟶ B} (g : CostructuredArrow.mk τ ⟶ S) :
    totalMap Y y g.left = ⟨τ, Y.map g.op y⟩ := by
  have key : ∀ (g : T ⟶ S.left) (h : forgetToScheme.map g ≫ S.hom = τ), totalMap Y y g =
      ⟨τ, Y.map (CostructuredArrow.homMk g h : CostructuredArrow.mk τ ⟶ S).op y⟩ := by
    rintro g rfl
    rfl
  exact key g.left (CostructuredArrow.w g)

/-- The prestack beneath a prestack `Y` over `B` (a presheaf on the affine schemes over
`B`): its points over an affine scheme `S` are the pairs of a map `S → B` and a point of `Y` over
it.  Sheaves of categories are defined on such prestacks.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.1.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def totalSpace : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := Σ σ : forgetToScheme.obj S.unop ⟶ B, Y.obj (.op (CostructuredArrow.mk σ))
  map g := TypeCat.ofHom fun y ↦ totalMap Y y.2 g.unop
  map_id S := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    obtain ⟨σ, y⟩ := y
    refine (totalMap_left Y y (𝟙 (CostructuredArrow.mk σ))).trans ?_
    rw [op_id, Functor.map_id_apply]
    rfl
  map_comp {S T U} f g := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    obtain ⟨σ, y⟩ := y
    let f' : CostructuredArrow.mk (forgetToScheme.map f.unop ≫ σ) ⟶ CostructuredArrow.mk σ :=
      CostructuredArrow.homMk f.unop
    let g' : CostructuredArrow.mk (forgetToScheme.map g.unop ≫ forgetToScheme.map f.unop ≫ σ) ⟶
      CostructuredArrow.mk (forgetToScheme.map f.unop ≫ σ) := CostructuredArrow.homMk g.unop
    refine (totalMap_left Y y (g' ≫ f')).trans ?_
    rw [op_comp, Functor.map_comp_apply]
    rfl

variable {Y} {Y' : (AffineOver B)ᵒᵖ ⥤ Type u}

/-- A map `f : Y → Y'` of prestacks over `B` on the prestacks beneath them,
`(σ, y) ↦ (σ, f y)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.1.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def totalSpaceMap (f : Y ⟶ Y') : totalSpace Y ⟶ totalSpace Y' where
  app S := TypeCat.ofHom fun y ↦ ⟨y.1, f.app _ y.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun y ↦ by
    have h := NatTrans.naturality_apply f
      (CostructuredArrow.homMk g.unop : CostructuredArrow.mk _ ⟶ CostructuredArrow.mk y.1).op y.2
    exact congrArg (Sigma.mk _) h

end TotalSpace

/-- A module category `M` over a monoidal DG category `A` as a DG category over `A`: the
action of `A` takes the place of the action of the coefficients of `A`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.11.11.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def leftModuleDGCat {V : SSet.{u}} {μ : SSet.MonoidalData V} {A : SSet.DGCat.{w} V μ}
    {m : SSet.MonoidalData A.carrier} (M : A.LeftModuleCat m) : SSet.DGCat.{w} A.carrier m where
  carrier := M.cat.carrier
  isPresentable := M.cat.isPresentable
  isStable := M.cat.isStable
  action := M.action
  cocontinuous_left := M.isBilinear.1
  cocontinuous_right := M.isBilinear.2.1

end ComplementaryLemmas.FactorizationGeometry

namespace CategoryTheory

open AlgebraicGeometry AlgebraicGeometry.Prestack ComplementaryLemmas.FactorizationGeometry

variable {X B : Scheme.{u}} {p : X ⟶ B}

/-- The geometry of factorization modules at `Z → Ran`: a prestack `Z` over `B` with a map to the
Ran space of `X` over `B`.  The other pieces are built from this map: `Z⊆` (`sub`), the diagonal
`Z → Z⊆` (`diag`), the disjoint locus `(Ran × Z⊆)_disj` (`disj`), its two projections and the
union map `(x, (z, x')) ↦ (z, x ∪ x')`.  Prestacks are presheaves of sets on classical affine
schemes over `B`; those of the source have spaces of points over derived affine schemes.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.2.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
structure FactorizationGeometry (p : X ⟶ B) where
  /-- The prestack `Z`. -/
  base : (AffineOver B)ᵒᵖ ⥤ Type u
  /-- The map `Z → Ran`. -/
  toRan : base ⟶ ran p

namespace FactorizationGeometry

variable (G : FactorizationGeometry p)

/-- `Z⊆ = Z ×_{Ran} Ran⊆`, the pairs `(z, x')` with `π z ⊆ x'`, `π : Z → Ran`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.2.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
abbrev sub : (AffineOver B)ᵒᵖ ⥤ Type u :=
  ((ranSubset p).preimage (G.toRan ▷ ran p)).toFunctor

/-- The diagonal `Z → Z⊆`, `z ↦ (z, π z)`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.5.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def diag : G.base ⟶ G.sub where
  app _ := TypeCat.ofHom fun z ↦ ⟨(z, G.toRan.app _ z), fun _ h ↦ h⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (Prod.ext (by exact rfl) (by exact NatTrans.naturality_apply G.toRan g z))

/-- The map `Z⊆ → Ran`, `(z, x') ↦ x'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.6.
Catalogue: rt-con-restriction-factorization-module-category-along-z-z. -/
def prBig : G.sub ⟶ ran p :=
  ((ranSubset p).preimage (G.toRan ▷ ran p)).ι ≫ snd _ _

/-- The disjoint locus `(Ran × Z⊆)_disj`, as a subfunctor of `Ran × Z⊆`: the pairs
`(x, (z, x'))` with `x` disjoint from `x'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.3.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
abbrev disjLocus : Subfunctor (ran p ⊗ G.sub) := ranDisjSubset p G.toRan

/-- The disjoint locus `(Ran × Z⊆)_disj`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.3.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
abbrev disj : (AffineOver B)ᵒᵖ ⥤ Type u := G.disjLocus.toFunctor

/-- The projection `(Ran × Z⊆)_disj → Ran`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.3.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def pr₁ : G.disj ⟶ ran p := G.disjLocus.ι ≫ fst _ _

/-- The projection `(Ran × Z⊆)_disj → Z⊆`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.3.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def pr₂ : G.disj ⟶ G.sub := G.disjLocus.ι ≫ snd _ _

/-- The union map `(Ran × Z⊆)_disj → Z⊆`, `(x, (z, x')) ↦ (z, x ∪ x')`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.2.3.
Catalogue: rt-not-underlying-category-cz-factorization-module-category. -/
def union : G.disj ⟶ G.sub := G.disjLocus.ι ≫ ranUnionSubset p G.toRan

/-- The maps along which factorization module categories restrict: a map `Z' → Z⊆` whose
composite with `(z, x') ↦ x'` is the given map `Z' → Ran`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.3.
Catalogue: rt-con-restriction-factorization-module-category-along-z-z. -/
structure Hom (G' G : FactorizationGeometry p) where
  /-- The map `Z' → Z⊆`. -/
  hom : G'.base ⟶ G.sub
  w : hom ≫ G.prBig = G'.toRan

namespace Hom

variable {G} {G' : FactorizationGeometry p} (H : G'.Hom G)

/-- The map `Z'⊆ → Z⊆` induced by `f : Z' → Z⊆`: `(z', x') ↦ (z, x')` for
`f z' = (z, x)`; here `π z ⊆ x ⊆ x'`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.3.
Catalogue: rt-con-restriction-factorization-module-category-along-z-z. -/
def sub : G'.sub ⟶ G.sub where
  app S := TypeCat.ofHom fun q ↦ ⟨((H.hom.app S q.1.1).1.1, q.1.2), fun a h ↦ q.2 (by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app H.w S) (q.1.1 : G'.base.obj S)
    exact (congrArg (fun x : (ran p).obj S ↦ a ∈ x.1) hw).mp ((H.hom.app S q.1.1).2 h))⟩
  naturality S T g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    have h := congrArg (fun r : G.sub.obj T ↦ r.1.1)
      (NatTrans.naturality_apply H.hom g (q.1.1 : G'.base.obj S))
    exact Subtype.ext (Prod.ext h rfl)

/-- The map `(Ran × Z'⊆)_disj → (Ran × Z⊆)_disj` induced by `Z' → Z⊆`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §B.12.3.
Catalogue: rt-con-restriction-factorization-module-category-along-z-z. -/
def disj : G'.disj ⟶ G.disj where
  app S := TypeCat.ofHom fun q ↦ ⟨(q.1.1, H.sub.app S q.1.2), q.2⟩
  naturality S T g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    have h := NatTrans.naturality_apply H.sub g (q.1.2 : G'.sub.obj S)
    exact Subtype.ext (Prod.ext rfl h)

end Hom

end FactorizationGeometry

end CategoryTheory

end
