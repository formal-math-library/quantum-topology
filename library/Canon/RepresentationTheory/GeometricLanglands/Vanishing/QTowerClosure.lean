import Canon.AlgebraicGeometry.Stack.BunG.Coherent
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower

noncomputable section

universe u

open CategoryTheory Limits Pseudofunctor

attribute [-instance] CoGrothendieck.categoryStruct

namespace AlgebraicGeometry.relativeModules

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- Triples `(A, (T, M), κ)`: `A → (S, Ω_S)` a family over `(S, Ω_S)`, `(T, M)` a point of `Coh_k`
and `κ : A → (T, M)`; morphisms commute with the maps to `(S, Ω_S)` and with `κ`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev CohSectionData (Ω : X.Modules) (k : ℕ) :=
  Comma (Over.forget (constObj p (Over.mk (𝟙 S)) Ω)) (Substack.ι p fun _ M ↦ IsCoh p k none M)

/-- Gaitsgory's `Coh'_{k,ex}`, a category over `Sch/S`: pairs `(M ∈ Coh_k(T), κ : Ω_T → M)` with
`κ` arbitrary (it may vanish). It is the full subcategory of `CohSectionData` where `A → (S, Ω_S)`
is cartesian (so `A ≅ (T', Ω_{T'})`) and `κ` lies over an isomorphism `T' ≅ T`; a morphism is a
cartesian morphism of `Coh_k` with the canonical identification of the `Ω`'s, carrying `κ` to `κ'`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
def CohPairEx (Ω : X.Modules) (k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun e : CohSectionData p Ω k ↦
    relativeModules.cartesian p e.left.hom ∧ IsIso e.hom.base

namespace CohPairEx

variable (Ω : X.Modules) (k : ℕ)

/-- `Coh'_{k,ex}` is a category (a full subcategory of `CohSectionData`).
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
instance : Category (CohPairEx p Ω k) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- The point `((T, Ω_T) → (S, Ω_S), (T, M), κ)` of `Coh'_{k,ex}` given by `M ∈ Coh_k(T)` and a
map `κ : Ω_T → M` of `O_{X_T}`-modules.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
def mk (a : Substack p fun _ M ↦ IsCoh p k none M)
    (κ : constFamily p a.obj.obj.base Ω ⟶ a.obj.obj.fiber) : CohPairEx p Ω k :=
  ⟨⟨Over.mk (constTaut p a.obj.obj.base Ω), a,
    (Pseudofunctor.CoGrothendieck.ι (relativeModules p) a.obj.obj.base).map κ⟩,
    Iso.isIso_hom _, inferInstanceAs (IsIso (𝟙 _))⟩

variable {p Ω k}

/-- `M`, the coherent sheaf of a point of `Coh'_{k,ex}`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev sheaf (e : CohPairEx p Ω k) :
    ((Over.pullback p).obj e.obj.right.obj.obj.base).left.Modules :=
  e.obj.right.obj.obj.fiber

variable (p Ω k)

/-- The projection `Coh'_{k,ex} → Coh_k`, `(M, κ) ↦ M`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
def forget : CohPairEx p Ω k ⥤ Substack p fun _ M ↦ IsCoh p k none M :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

/-- The condition cutting out `Coh'_k`: `κ : Ω → M` is injective on every fibre `X_t`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
def injective : ObjectProperty (CohPairEx p Ω k) :=
  fun e ↦ ∀ t, Mono ((fibre p t).map e.obj.hom.fiber)

/-- `Coh'_{k,ex}` with `Ω = Ω^{k-1}_{X/R}` (`S = Spec R`), an integer power: `Ω^{-1}` at `k = 0`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev canonical {R : CommRingCat.{u}} {q : X ⟶ Spec R} (Ωp : Scheme.CanonicalPowers q) (k : ℕ) :=
  CohPairEx q (Ωp.line ((k : ℤ) - 1)) k

end CohPairEx

/-- Gaitsgory's `Coh'_k ⊂ Coh'_{k,ex}`: the full subcategory of pairs `(M, κ)` with `κ : Ω_T → M`
injective on every fibre `X_t`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev CohPair (Ω : X.Modules) (k : ℕ) : Type (u + 1) :=
  (CohPairEx.injective p Ω k).FullSubcategory

/-- The open embedding `Coh'_k ↪ Coh'_{k,ex}`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev CohPair.toEx (Ω : X.Modules) (k : ℕ) : CohPair p Ω k ⥤ CohPairEx p Ω k :=
  (CohPairEx.injective p Ω k).ι

/-- `Coh'_k` with `Ω = Ω^{k-1}_{X/R}` (`S = Spec R`), an integer power: `Ω^{-1}` at `k = 0`.
See more: gaitsgory-vanishing-conjecture, §5.14, unnumbered (p. 38, prose).
Catalogue: rt-def-stacks-coh-k-coh-k-ex-pairs-map-k-1. -/
abbrev CohPair.canonical {R : CommRingCat.{u}} {q : X ⟶ Spec R} (Ωp : Scheme.CanonicalPowers q)
    (k : ℕ) :=
  CohPair q (Ωp.line ((k : ℤ) - 1)) k

end AlgebraicGeometry.relativeModules
