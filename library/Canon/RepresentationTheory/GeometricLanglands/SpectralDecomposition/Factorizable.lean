import Canon.AlgebraicGeometry.FarguesFontaine.SpectralAction.WeilTensorFunctor
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod

universe u u₁ u₃ u₄ v w v₃ v₄

open CategoryTheory MonoidalCategory Limits MonObj

noncomputable section

namespace GeometricLanglands

section Fibre

open Published2.GroupFunctor ComplementaryLemmas.LParameter

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {P : Type} [DecidableEq P]

/-- Restriction `G^T → G^S`, `g ↦ g|_S`, along `S ⊆ T`.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.8.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
def restrictPow {S T : Finset P} (h : S ⊆ T) : power G T ⟶ power G S :=
  reindex G (Set.inclusion h)

/-- The fibre `Rep(G)^{⊗S} = Rep(G^S)` of the factorization category `Rep(G) = Fact(Rep(G) ⊗
D-mod(X))` of the constant crystal `Rep(G)` at the point `S` of Ran: the algebraic representations
of `G^S`, for a group functor `G` over a commutative ring. The source has a reductive group over a
field of characteristic zero, and the derived category of its representations.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.8.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
abbrev repFactorization (S : Finset P) : Type _ :=
  Rep (power G S)

/-- The unit insertion `Rep(G^S) → Rep(G^T)`, `V ↦ V ⊠ 1_{T ∖ S}`, of the factorization category
`Rep(G)`: restriction along `G^T → G^S`.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.8.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
abbrev repFactorizationIns {S T : Finset P} (h : S ⊆ T) :
    repFactorization G S ⥤ repFactorization G T :=
  Rep.restrict (restrictPow G h)

/-- The factorization product `⊠ : Rep(G^S) × Rep(G^T) → Rep(G^{S ∪ T})`, `S`, `T` disjoint, of the
factorization category `Rep(G)`: `V ⊠ W = ins(V) ⊗ ins(W)`, the external tensor product.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.8.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
def repFactorizationExt (S T : Finset P) (_h : Disjoint S T) :
    repFactorization G S × repFactorization G T ⥤ repFactorization G (S ∪ T) :=
  (repFactorizationIns G Finset.subset_union_left).prod
    (repFactorizationIns G Finset.subset_union_right) ⋙ tensor _

end Fibre

variable (k : Type u₁) [CommRing k] (G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁})

/-- The spectrally decomposable part `M^spec ⊆ M` of a category `M` on which `Rep(Ǧ)` acts
factorizably over the curve `Σ` (`H`): the largest full subcategory where the action is locally
constant in `Σ`, i.e. the objects `c` with every `H(V, c) ∈ M ⊗ Shv(Σ^I)` (`ev`) in
`M ⊗ QLisse(Σ^I)` (`lisse`), `V ∈ Rep(Ǧ)^{⊗I}` (`G` here is the dual group `Ǧ`, a group functor).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §C.4, unnumbered.
Catalogue: rt-def-spectrally-decomposable-part-m-spec-category-factorizable-re. -/
def spectrallyDecomposablePart {T : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{v, w}}
    [∀ I, Preadditive (T.obj I)] [∀ I, Linear k (T.obj I)] [ComplementaryLemmas.IsLinearDiagram k T]
    (H : ComplementaryLemmas.DiagramFamily k (ComplementaryLemmas.algebraicRepPowers k G) T) {M : Type u₃}
    [Category.{v₃} M] {𝒮 : LocallyDiscrete FintypeCat.{0} → Type u₄} [∀ I, Category.{v₄} (𝒮 I)]
    (ev : ∀ I, T.obj I ⥤ M ⥤ 𝒮 I) (lisse : ∀ I, ObjectProperty (𝒮 I)) : ObjectProperty M :=
  fun c => ∀ I (V : (ComplementaryLemmas.algebraicRepPowers k G).obj I),
    lisse I (((ev I).obj ((H.app I).obj V)).obj c)

end GeometricLanglands

namespace CategoryTheory

/-- The functor (E.3) of Gaitsgory et al., at one point: the upgrade of (E.1) `Φ : 𝒳 ⥤ Rep(M̌)`
to `Ω^spec`-modules, a functor into `Mod 𝒞 Ω` whose underlying functor is identified with `Φ`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §E.2.9.
Catalogue: rt-con-functor-rep-sph-spec-i-spec-loc-spec-mod-fact. -/
structure ModuleUpgrade {𝒞 : Type u₃} [Category.{v₃} 𝒞] [MonoidalCategory 𝒞] (Ω : 𝒞) [MonObj Ω]
    {𝒳 : Type u₄} [Category.{v₄} 𝒳] (Φ : 𝒳 ⥤ 𝒞) where
  /-- The functor (E.3) into `Ω`-modules. -/
  functor : 𝒳 ⥤ Mod 𝒞 Ω
  /-- Forgetting the `Ω`-action recovers (E.1). -/
  forgetIso : functor ⋙ Mod.forget Ω ≅ Φ

variable {𝒟 : Type u₃} [Category.{v₃} 𝒟] [MonoidalCategory 𝒟] {T R S : Mon 𝒟}

/-- `S = QCoh(LS_{P̌⁻})` as an `R`–`S`-bimodule, `R = QCoh(LS_M̌)` acting on the left
through `φ = q^*` (`r · E = q^*(r) E`) and `S` on the right by multiplication.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §12.6.4, (12.35).
Catalogue: rt-con-functor-indcoh-id. -/
abbrev restrictLeftBimod (φ : R.X ⟶ S.X) [IsMonHom φ] : Bimod R S where
  X := S.X
  actLeft := φ ▷ S.X ≫ μ[S.X]
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, MonObj.one_mul]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, tensorHom_def, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, MonObj.mul_assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc, whisker_exchange_assoc]
  actRight := μ[S.X]
  actRight_one := MonObj.mul_one _
  right_assoc := by rw [MonObj.mul_assoc_flip]
  middle_assoc := by
    rw [comp_whiskerRight_assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]

variable [HasCoequalizers 𝒟]

/-- The source `IndCoh(LS_M̌) ⊗_{QCoh(LS_M̌)} QCoh(LS_{P̌⁻})` of (12.35): Mathlib's relative tensor
product `Bimod.TensorBimod.X` of `N = IndCoh(LS_M̌)` and `S = QCoh(LS_{P̌⁻})` restricted along
`φ = q^*`, the coequalizer of the two actions of `R = QCoh(LS_M̌)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §12.6.4, (12.35).
Catalogue: rt-con-functor-indcoh-id. -/
abbrev indCohBaseChange (N : Bimod T R) (φ : R.X ⟶ S.X) [IsMonHom φ] : 𝒟 :=
  Bimod.TensorBimod.X N (restrictLeftBimod φ)

/-- The source `IndCoh(LS_M̌) ⊗_{QCoh(LS_M̌)} QCoh(LS_{P̌⁻})` of (12.35) with its right action of
`S = QCoh(LS_{P̌⁻})` (and left action of `T`): Mathlib's `Bimod.tensorBimod`, when `- ⊗ X` and
`X ⊗ -` preserve colimits (as for the presentable DG categories of the source).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §12.6.4, (12.35).
Catalogue: rt-con-functor-indcoh-id. -/
abbrev indCohBaseChangeBimod [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (N : Bimod T R)
    (φ : R.X ⟶ S.X) [IsMonHom φ] : Bimod T S :=
  N.tensorBimod (restrictLeftBimod φ)

/-- The functor (12.35), out of the base change of `N` along `φ` into `N'`,
`F ⊗ E ↦ f(F) · E`, for the `R`-linear `f = (q^{-,spec})^{IndCoh,*}`
(`hf : f(F · r) = f(F) · q^*(r)`). It is induced on the coequalizer by `f` followed by the right
action of `N'`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §12.6.4, (12.35).
Catalogue: rt-con-functor-indcoh-id. -/
def pullbackTensorId (N : Bimod T R) (N' : Bimod T S) (φ : R.X ⟶ S.X) [IsMonHom φ]
    (f : N.X ⟶ N'.X) (hf : N.actRight ≫ f = (f ⊗ₘ φ) ≫ N'.actRight) :
    indCohBaseChange N φ ⟶ N'.X :=
  coequalizer.desc (f ▷ S.X ≫ N'.actRight) (by
    first
    | rfl
    | dsimp only [restrictLeftBimod]
      conv_lhs => rw [← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc, tensorHom_def,
        comp_whiskerRight_assoc]
      conv_rhs => rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        whisker_exchange_assoc, whisker_exchange_assoc, N'.right_assoc,
        ← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
        Iso.hom_inv_id_assoc])

end CategoryTheory

end
