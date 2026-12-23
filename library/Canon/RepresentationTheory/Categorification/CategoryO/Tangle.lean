import Canon.RepresentationTheory.Lie.CategoryO.Projective
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

universe u v w

open CategoryTheory Limits

open scoped ModuleCat

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Preadditive D]
  [HasBinaryBiproducts D] {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- The *cone of a morphism of functors* `ε : F ⟶ G`, applied degreewise to cochain complexes:
`X ↦ cone(F X → G X)`, with terms `F X^{n+1} ⊕ G X^n`.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
noncomputable def mappingConeFunctor (ε : F ⟶ G) : CochainComplex C ℤ ⥤ CochainComplex D ℤ where
  obj X := CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex ε (ComplexShape.up ℤ)).app X)
  map f := CochainComplex.mappingCone.map _ _ ((F.mapHomologicalComplex _).map f)
    ((G.mapHomologicalComplex _).map f) ((NatTrans.mapHomologicalComplex ε _).naturality f).symm
  map_id X := by
    simp only [CategoryTheory.Functor.map_id]
    exact CochainComplex.mappingCone.map_id _
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp]
    exact CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

end CategoryTheory.NatTrans

namespace UniversalEnvelopingAlgebra

section Block

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

local notation "𝒵" => Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))

/-- `P_θ` sends zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
instance (θ : 𝒵) : (primaryProjection.{u, v, w} θ).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

/-- Tensoring with a module sends zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
instance (V : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    (Bialgebra.tensoringFunctor K V).PreservesZeroMorphisms where
  map_zero M N := ModuleCat.hom_ext <| LinearMap.ext fun t => by
    change ((0 : M →ₗ[UniversalEnvelopingAlgebra K L] N).restrictScalars K).lTensor V t = 0
    simp only [LinearMap.restrictScalars_zero, LinearMap.lTensor_zero]
    rfl

/-- The Zuckerman functor sends zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-zuckerman-functor-i-and-its-cone-i. -/
instance (𝔭 : LieSubalgebra K L) : (zuckermanFunctor.{u, v, w} 𝔭).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

variable (𝔥 𝔟 : LieSubalgebra K L)

/-- The *block* `O_θ` of category `O`: modules of `O` on which the centre acts through powers of
the ideal `θ` (for `θ` the kernel of a regular central character, a regular block `O_r`).
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
def categoryOBlock (θ : 𝒵) :
    ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) := fun M =>
  categoryO 𝔥 𝔟 M ∧ primaryComponent θ M = ⊤

/-- The *translation functor* `T_θ^{θ'} = pr_θ' (V ⊗ pr_θ -)` for a finite-dimensional `V`.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
noncomputable def translationFunctor (θ θ' : 𝒵)
    (V : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    ModuleCat.{w} (UniversalEnvelopingAlgebra K L) ⥤
      ModuleCat.{w} (UniversalEnvelopingAlgebra K L) :=
  primaryProjection θ ⋙ Bialgebra.tensoringFunctor K V ⋙ primaryProjection θ'

/-- Translation functors send zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
instance (θ θ' : 𝒵) (V : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :
    (translationFunctor θ θ' V).PreservesZeroMorphisms :=
  inferInstanceAs (primaryProjection θ ⋙ _ ⋙ primaryProjection θ').PreservesZeroMorphisms

/-- The translation functor `O_θ → O_θ'`, given that `T_θ^{θ'}` maps the block `O_θ` into `O_θ'`.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
noncomputable def blockTranslationFunctor (θ θ' : 𝒵)
    (V : ModuleCat.{w} (UniversalEnvelopingAlgebra K L))
    (h : ∀ M, categoryOBlock 𝔥 𝔟 θ M → categoryOBlock 𝔥 𝔟 θ' ((translationFunctor θ θ' V).obj M)) :
    (categoryOBlock 𝔥 𝔟 θ).FullSubcategory ⥤ (categoryOBlock 𝔥 𝔟 θ').FullSubcategory :=
  (categoryOBlock 𝔥 𝔟 θ').lift ((categoryOBlock 𝔥 𝔟 θ).ι ⋙ translationFunctor θ θ' V)
    fun M => h _ M.property

/-- The block `O_θ` has binary biproducts (`M ⊕ N`, computed in `U(𝔤)`-modules).
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
instance (θ : 𝒵) : HasBinaryBiproducts (categoryOBlock.{u, v, w} 𝔥 𝔟 θ).FullSubcategory :=
  have hprod : ∀ {M N : ModuleCat.{w} (UniversalEnvelopingAlgebra K L)},
      categoryOBlock 𝔥 𝔟 θ M → categoryOBlock 𝔥 𝔟 θ N →
        categoryOBlock 𝔥 𝔟 θ (ModuleCat.of (UniversalEnvelopingAlgebra K L) (M × N)) := by
    intro M N hM hN
    obtain ⟨⟨hfM, hwM, hlM⟩, hpM⟩ := hM
    obtain ⟨⟨hfN, hwN, hlN⟩, hpN⟩ := hN
    refine ⟨⟨Module.Finite.prod, ?_, fun x => ?_⟩, eq_top_iff.mpr fun x _ => ?_⟩
    · unfold IsWeightModule at hwM hwN ⊢
      refine eq_top_iff.mpr fun x _ => ?_
      have key : ∀ (P : ModuleCat.{w} (UniversalEnvelopingAlgebra K L))
          (f : P →ₗ[UniversalEnvelopingAlgebra K L] M × N),
          Submodule.span K (⋃ μ : Module.Dual K 𝔥, {m : P | ∀ h : 𝔥, ι K (h : L) • m = μ h • m}) =
            ⊤ → ∀ p : P, f p ∈ Submodule.span K
              (⋃ μ : Module.Dual K 𝔥, {m : M × N | ∀ h : 𝔥, ι K (h : L) • m = μ h • m}) := by
        intro P f hP p
        have hp : p ∈ Submodule.span K
            (⋃ μ : Module.Dual K 𝔥, {m : P | ∀ h : 𝔥, ι K (h : L) • m = μ h • m}) :=
          hP ▸ Submodule.mem_top
        have := Submodule.mem_map_of_mem (f := f.restrictScalars K) hp
        rw [Submodule.map_span] at this
        refine Submodule.span_mono ?_ this
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨μ, fun h => ?_⟩
        change ι K (h : L) • f y = μ h • f y
        rw [← f.map_smul, hμ h, ← LinearMap.restrictScalars_apply (R := K), map_smul]
        rfl
      rw [show x = (x.1, 0) + (0, x.2) by simp only [Prod.mk_add_mk, add_zero, zero_add]]
      exact add_mem (key M (LinearMap.inl _ M N) hwM x.1) (key N (LinearMap.inr _ M N) hwN x.2)
    · obtain ⟨V, hV, hfV, hsV⟩ := hlM x.1
      obtain ⟨W, hW, hfW, hsW⟩ := hlN x.2
      refine ⟨V.prod W, ⟨hV, hW⟩, ?_, fun y hy v hv => ⟨hsV y hy v.1 hv.1, hsW y hy v.2 hv.2⟩⟩
      rw [LinearMap.prod_eq_sup_map]
      infer_instance
    · obtain ⟨i, hi⟩ : x.1 ∈ primaryComponent θ M := hpM ▸ Submodule.mem_top
      obtain ⟨j, hj⟩ : x.2 ∈ primaryComponent θ N := hpN ▸ Submodule.mem_top
      refine ⟨max i j, fun z hz => Prod.ext ?_ ?_⟩
      · exact hi z (Ideal.pow_le_pow_right (le_max_left i j) hz)
      · exact hj z (Ideal.pow_le_pow_right (le_max_right i j) hz)
  have : HasBinaryProducts (categoryOBlock.{u, v, w} 𝔥 𝔟 θ).FullSubcategory :=
    @hasBinaryProducts_of_hasLimit_pair _ _ fun {X Y} =>
      let P := categoryOBlock.{u, v, w} 𝔥 𝔟 θ
      let c := ModuleCat.binaryProductLimitCone X.obj Y.obj
      have : CreatesLimit (pair X Y) P.ι := createsLimitFullSubcategoryInclusion' (pair X Y)
        ((IsLimit.postcomposeInvEquiv (diagramIsoPair (pair X Y ⋙ P.ι)) c.cone).symm c.isLimit)
        (hprod X.property Y.property)
      hasLimit_of_created (pair X Y) P.ι
  HasBinaryBiproducts.of_hasBinaryProducts

end Block

section Crossing

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]
  (𝔥 𝔟 : LieSubalgebra K L)

local notation "𝒵" => Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))

/-- A *wall crossing* from the block `O_θ` onto the wall `O_θw`: simple finite-dimensional modules
`V` (onto the wall) and `W` (off the wall, `V*` in the source) whose translation functors map blocks
to blocks and are biadjoint, `T_off ⊣ T_on` and `T_on ⊣ T_off`, together with weights `λ`, `μ ∈ 𝔥*`
such that `M(λ)` lies in `O_θ` and translation onto the wall sends `M(λ)` to `M(μ)` (so `M(μ)` is
`θw`-primary). These fields give only `θ ⊆ ker χ_λ` and `θw ⊆ ker χ_μ` (for `θ = ⊥` the block
`O_θ` is all of `O`). By Bernstein–Gelfand a projective functor out of a regular block is determined
by its value on the dominant Verma module, so for `λ` regular dominant this pins `T_on`. That `θ`,
`θw` are maximal (so `θ = ker χ_λ`, `θw = ker χ_μ`, and `O_θ` is the block of `λ`), `λ` is regular
dominant (so `M(λ)` is the dominant Verma module of its block) and `μ` lies on the `i`-th wall is
the predicate `WallCrossing.IsWall`, taken by `Θ_i`, its counit and its cone.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
structure WallCrossing (θ θw : 𝒵) where
  /-- `𝔥 ⊆ 𝔟`, so that the Verma modules `M(λ) = U(𝔤) ⊗_{U(𝔟)} K_λ` of weights `λ ∈ 𝔥*` exist. -/
  le_borel : 𝔥 ≤ 𝔟
  /-- The weight `λ` of the block `O_θ` (regular dominant under `IsWall`, as in the source). -/
  weight : Module.Dual K 𝔥
  /-- The weight `μ` on the wall. -/
  wallWeight : Module.Dual K 𝔥
  /-- The module `V` of translation onto the wall. -/
  toWallModule : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)
  /-- The module `W` of translation off the wall. -/
  ofWallModule : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)
  finiteDimensional_toWallModule : FiniteDimensional K toWallModule
  finiteDimensional_ofWallModule : FiniteDimensional K ofWallModule
  isSimpleModule_toWallModule : IsSimpleModule (UniversalEnvelopingAlgebra K L) toWallModule
  isSimpleModule_ofWallModule : IsSimpleModule (UniversalEnvelopingAlgebra K L) ofWallModule
  /-- `M(λ)` lies in the block `O_θ`. -/
  verma_mem : categoryOBlock 𝔥 𝔟 θ
    (ModuleCat.of (UniversalEnvelopingAlgebra K L) (vermaModuleOfWeight 𝔥 𝔟 le_borel weight))
  toWall_mem : ∀ M, categoryOBlock 𝔥 𝔟 θ M →
    categoryOBlock 𝔥 𝔟 θw ((translationFunctor θ θw toWallModule).obj M)
  ofWall_mem : ∀ M, categoryOBlock 𝔥 𝔟 θw M →
    categoryOBlock 𝔥 𝔟 θ ((translationFunctor θw θ ofWallModule).obj M)
  /-- Translation onto the wall sends `M(λ)` to `M(μ)`. -/
  translation_verma : Nonempty ((translationFunctor θ θw toWallModule).obj
      (ModuleCat.of (UniversalEnvelopingAlgebra K L) (vermaModuleOfWeight 𝔥 𝔟 le_borel weight)) ≅
    ModuleCat.of (UniversalEnvelopingAlgebra K L) (vermaModuleOfWeight 𝔥 𝔟 le_borel wallWeight))
  /-- `T_off ⊣ T_on`; its counit is `Θ_i → Id`. -/
  adjunction : blockTranslationFunctor 𝔥 𝔟 θw θ ofWallModule ofWall_mem ⊣
    blockTranslationFunctor 𝔥 𝔟 θ θw toWallModule toWall_mem
  /-- `T_on ⊣ T_off`. -/
  adjunction' : blockTranslationFunctor 𝔥 𝔟 θ θw toWallModule toWall_mem ⊣
    blockTranslationFunctor 𝔥 𝔟 θw θ ofWallModule ofWall_mem

end Crossing

section Wall

namespace WallCrossing

open LieAlgebra.IsKilling

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] {b : (rootSystem H).Base}
  {θ θw : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L))}

variable (b) in
/-- The *`i`-th wall*, for `𝔤` with non-degenerate Killing form, `H` a splitting Cartan and
`𝔟 = p_∅` the Borel of the base `b`: `θ` and `θw` are maximal ideals of the centre (with `M(λ)`
`θ`-primary and `M(μ)` `θw`-primary, `θ = ker χ_λ` and `θw = ker χ_μ`, so `O_θ` is the block of
`λ` and `O_θw` that of `μ`), `λ` is regular (its stabiliser under the dot action
`w · λ = w(λ + ρ) - ρ` of the Weyl group is trivial) and dot-dominant (`⟨λ + ρ, α_j^∨⟩ ∈ ℕ` for
every simple root `α_j`), and the stabiliser of `μ` is `{1, s_i}`, `s_i` the reflection in the
simple root `α_i` (`μ` lies on the `i`-th wall and on no other). Dominance of `λ` is what makes `i`
the source's label: the crossing moved by `w` (weights `w·λ`, `w·μ`) has the same `Θ` and its wall
weight has stabiliser `{1, w s_i w⁻¹}`.
See more: khovanov-functor-valued-tangles, §6.5, Example I (category O).
Catalogue: qt-con-translation-functor-across-a-wall. -/
def IsWall (X : WallCrossing.{u} H (standardParabolic H b ∅) θ θw) (i : b.support) : Prop :=
  θ.IsMaximal ∧ θw.IsMaximal ∧
    (∀ w : (rootSystem H).weylGroup, b.dotAction w X.weight = X.weight → w = 1) ∧
    X.weight + b.rho ∈ (rootSystem H).dominantWeights (b.support : Set H.root) ∧
    ∀ w : (rootSystem H).weylGroup, b.dotAction w X.wallWeight = X.wallWeight ↔
      w = 1 ∨ w = RootPairing.weylGroup.ofIdx (rootSystem H) i

variable (X : WallCrossing.{u} H (standardParabolic H b ∅) θ θw) {i : b.support}
  (hX : X.IsWall b i)

/-- The *translation functor across the `i`-th wall* `Θ_i = T_off ∘ T_on : O_θ → O_θ`, an
endofunctor of the regular block `O_θ` of `λ` (`θ = ker χ_λ` is maximal by `IsWall`), for `λ`
regular dot-dominant and `μ` on the `i`-th wall only, so that `i` is the source's wall index.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
@[nolint unusedArguments]
noncomputable def functor (_hX : X.IsWall b i) :
    (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory ⥤
      (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory :=
  blockTranslationFunctor H _ θ θw X.toWallModule X.toWall_mem ⋙
    blockTranslationFunctor H _ θw θ X.ofWallModule X.ofWall_mem

/-- The natural transformation `Θ_i → Id`, the counit of `T_off ⊣ T_on`.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
noncomputable def counit : X.functor hX ⟶ 𝟭 _ := X.adjunction.counit

/-- `Θ_i`, as a functor to modules, sends zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
instance : (X.functor hX ⋙ (categoryOBlock H (standardParabolic H b ∅) θ).ι).PreservesZeroMorphisms
    where
  map_zero _ _ := (translationFunctor θw θ X.ofWallModule).map_zero _ _ ▸
    congrArg (translationFunctor θw θ X.ofWallModule).map
      ((translationFunctor θ θw X.toWallModule).map_zero _ _)

/-- `Θ_i` sends zero morphisms to zero morphisms.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
instance : (X.functor hX).PreservesZeroMorphisms where
  map_zero A B := ObjectProperty.hom_ext _
    ((X.functor hX ⋙ (categoryOBlock H (standardParabolic H b ∅) θ).ι).map_zero A B)

/-- The endofunctor `σ'_i = cone(Θ_i → Id)` of cochain complexes in the block `O_θ`.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-translation-functor-i-and-its-cone-i. -/
noncomputable def cone :
    CochainComplex (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory ℤ ⥤
      CochainComplex (categoryOBlock H (standardParabolic H b ∅) θ).FullSubcategory ℤ :=
  NatTrans.mappingConeFunctor (X.counit hX)

end WallCrossing

end Wall

section Zuckerman

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- The inclusion `Γ_𝔭 → Id` of the maximal locally `U(𝔭)`-finite submodule.
The cone, the source's `σ''_i = cone(RΓ_i → Id)`, is unformalised.
See more: khovanov-functor-valued-tangles, §6.5, unnumbered (Example I continued).
Catalogue: qt-con-zuckerman-functor-i-and-its-cone-i. -/
def zuckermanInclusion (𝔭 : LieSubalgebra K L) :
    zuckermanFunctor.{u, v, w} 𝔭 ⟶ 𝟭 (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) where
  app M := ModuleCat.ofHom (finitePart M 𝔭).subtype
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end Zuckerman

end UniversalEnvelopingAlgebra
