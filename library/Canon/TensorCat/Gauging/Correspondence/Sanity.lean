/-
Tests for equivariantization and de-equivariantization as operations on bicategories.
-/
import Canon.TensorCat.Gauging.Correspondence
import Canon.TensorCat.Gauging.ContainingRep.Sanity
import Canon.TensorCat.Gauging.CrossedFunctor.Sanity
import Canon.TensorCat.Gauging.DeEquivariantization.Sanity
import Canon.TensorCat.Gauging.EquivariantFunctor.Sanity
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Lemmas.TensorCat.Gauging.ComparisonTransfer
import Canon.Lemmas.TensorCat.Gauging.Correspondence.LocalEquivalence
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Surjective
import Canon.Lemmas.TensorCat.Gauging.DeEquivFusion
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization
import Canon.Lemmas.TensorCat.Gauging.Correspondence.TamperedComparison
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.TwistedRepEmbedding
import Canon.TensorCat.Gauging.EquivariantBraiding.Sanity
import Canon.TensorCat.Gauging.RepEmbedding.Sanity
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Criterion

/-!
# Tests for the comparison of the two bicategories

* For `G` finite every category containing the representations has a de-equivariantization and,
  in characteristic zero, every braided `G`-crossed fusion category an equivariantization; over
  an algebraically closed field these form a pseudofunctor.
* The braiding of an equivariantization is the crossed braiding followed by the equivariant
  structure on each homogeneous part.
* The braiding of a part of degree `g` with an embedded representation is the action of `g` on
  its vectors.
* The representations containing themselves are not the equivariantization of the graded vector
  spaces of the group with two elements, and these are not their de-equivariantization.
* In an equivariantization of the graded vector spaces of the group with two elements the
  braiding is not symmetric.
* An equivalence that does not match the embeddings of the representations is no
  equivariantization.
* A constant pseudofunctor at the representations is not the equivariantization.
* An equivariantization pseudofunctor is the given functor on underlying objects and separates
  2-cells there; one exists, and induced functors may move equivariant objects.
* Over the representations of the Klein group the canonical comparisons are coherent; changed by
  signs or scalars they fail to be monoidal, to agree with composites or to respect the
  embeddings, and are then not coherent.
* Two de-equivariantizations of one category are equivalent.
* Two equivariantization pseudofunctors are equivalent, compatibly with 2-cells, composition and
  units.
* De-equivariantization and equivariantization are inverse to each other; two crossed categories
  are equivalent when their equivariantizations are. Another choice of the tensor product of modules
  gives the same de-equivariantizations.
* The centralizer of the representations is the equivariantization of the component of degree one of
  the de-equivariantization, and a category is non-degenerate exactly when that component is and the
  grading is faithful.
* The de-equivariantization of the representations of the group is the category of vector spaces.
* A 2-cell has equivariant components between the induced equivariant objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Bicategory

universe w v u v' u'

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w} [Group G]

namespace BraidedFusionContainingRep

/-- Every braided `G`-crossed fusion category over a field of
characteristic zero, `G` finite, has an equivariantization. -/
theorem exists_isEquivariantizationOf [CharZero k] [Finite G]
    (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
    ∃ (Y : BraidedFusionContainingRep.{w, v, max u v w} k G)
      (e : Y.carrier ⥤ Equivariant X.crossed.action) (_ : e.Monoidal),
      Y.IsEquivariantizationOf X e := by
  have : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k X.carrier := IsMultitensor.monoidalLinear
  have hfus : IsFusion k (Equivariant X.crossed.action) := Equivariant.isFusion k X.crossed.action
  let b := X.crossed.equivariantBraidedCategory
  have hb : X.crossed.IsEquivariantBraiding b := fun X' Y' g W hW j =>
    X.crossed.whiskerRight_comp_equivariantBraiding X' Y' hW j
  let F := Gauging.repFunctor (k := k) X.crossed.action
  let hF : F.Braided := repFunctorBraided X.crossed
  obtain ⟨hfull, hfaith⟩ :=
    Gauging.repFunctor_fullyFaithful (k := k) X.crossed.action IsFusion.unit_end
  have hten : IsTensorFunctor k F := isTensorFunctor_repFunctor X.crossed
  have hemb : Equivariant.IsRepEmbedding F := ⟨_, isRepEmbeddingVia_repFunctor X.crossed⟩
  let Y : BraidedFusionContainingRep.{w, v, max u v w} k G :=
    { carrier := Equivariant X.crossed.action
      braiding := b
      isFusion := hfus
      embedding := F
      embeddingBraided := hF
      embedding_isTensorFunctor := hten
      embedding_full := hfull
      embedding_faithful := hfaith }
  refine ⟨Y, 𝟭 _, inferInstance, IsTensorFunctor.id k _, inferInstance, ?_, b, hb,
    fun A B => ?_⟩
  · obtain ⟨e, h₁, h₂, h₃, h₄, h₅⟩ := hemb
    refine ⟨e, h₁, h₂, h₃, h₄.trans (congrArg Subtype.val (show ε F = ε (F ⋙ 𝟭 _) by simp)),
      fun V V' x x' => (h₅ V V' x x').trans ?_⟩
    exact congrArg (fun f => (λ_ (𝟙_ X.carrier)).inv ≫ (e V x ⊗ₘ e V' x') ≫ f)
      (congrArg Subtype.val (show μ F V V' = μ (F ⋙ 𝟭 _) V V' by simp))
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {Y : BraidedFusionContainingRep.{w, v', u'} k G}
  {X : BraidedGCrossedFusion.{w, w, v, u} k G} {e : Y.carrier ⥤ Equivariant X.crossed.action}
  [e.Monoidal]

/-- The braiding of an equivariantization, on a part of degree `g` of the first object, is the
crossed braiding followed by the structure isomorphism of the second object. -/
theorem IsEquivariantizationOf.braiding_part (h : Y.IsEquivariantizationOf X e) (A B : Y.carrier)
    (g : G) (W : X.carrier) (hW : X.crossed.grading.component g W) (j : W ⟶ (e.obj A).obj) :
    j ▷ (e.obj B).obj ≫ (μ e A B ≫ e.map (β_ A B).hom ≫ δ e B A).1 =
      (X.crossed.braiding g W hW (e.obj B).obj).hom ≫ ((e.obj B).u g).hom ▷ W ≫
        (e.obj B).obj ◁ j := by
  obtain ⟨-, -, -, b, hb, hμ⟩ := h
  rw [← Category.assoc (μ e A B), hμ A B, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  exact hb _ _ g W hW j

/-- The braiding of a part of degree `g` with an embedded representation carries each vector `x`
to `g x`, for vectors that exhibit the embedded representation as a multiple of the unit object:
formula (84) of the source. -/
theorem IsEquivariantizationOf.braiding_embedded (h : Y.IsEquivariantizationOf X e) :
    ∃ εY : ∀ V : Rep.FinDim k G,
        V.obj.V →ₗ[k] (𝟙_ X.carrier ⟶ (e.obj (Y.embedding.obj V)).obj),
      (∀ (V : Rep.FinDim k G) (Z : X.carrier), Function.Bijective
        fun f : (e.obj (Y.embedding.obj V)).obj ⟶ Z =>
          (Linear.rightComp k (𝟙_ X.carrier) f).comp (εY V)) ∧
      ∀ (A : Y.carrier) (g : G) (W : X.carrier) (hW : X.crossed.grading.component g W)
        (j : W ⟶ (e.obj A).obj) (V : Rep.FinDim k G) (x : V.obj.V),
        W ◁ εY V x ≫ j ▷ (e.obj (Y.embedding.obj V)).obj ≫
            (μ e A (Y.embedding.obj V) ≫ e.map (β_ A (Y.embedding.obj V)).hom ≫
              δ e (Y.embedding.obj V) A).1 =
          (X.crossed.braiding g W hW (𝟙_ X.carrier)).hom ≫
            (Functor.OplaxMonoidal.η (X.crossed.action.F g) ≫ εY V (V.obj.ρ g x)) ▷ W ≫
              (e.obj (Y.embedding.obj V)).obj ◁ j := by
  obtain ⟨εY, -, hu, hq, -, -⟩ := h.2.2.1
  refine ⟨εY, hu, fun A g W hW j V x => ?_⟩
  have h' : (X.crossed.action.F g).map (εY V x) ≫ ((e.obj (Y.embedding.obj V)).u g).hom =
      Functor.OplaxMonoidal.η (X.crossed.action.F g) ≫ εY V (V.obj.ρ g x) := by
    rw [← cancel_epi (ε (X.crossed.action.F g)), Functor.Monoidal.ε_η_assoc]
    exact hq V g x
  rw [h.braiding_part A (Y.embedding.obj V) g W hW j]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (X.crossed.braiding_naturality_right g W hW (εY V x))).trans ?_
  rw [Category.assoc, ← comp_whiskerRight_assoc, h']

/-- When the embedding of the representations is essentially surjective, an equivariant object
with no maps from the unit object is zero. -/
theorem IsEquivariantizationOf.id_eq_zero (h : Y.IsEquivariantizationOf X e)
    [Y.embedding.EssSurj] (Z : Equivariant X.crossed.action)
    (hZ : ∀ f : 𝟙_ X.carrier ⟶ Z.obj, f = 0) : 𝟙 Z.obj = 0 := by
  obtain ⟨-, he, ⟨ε', -, hb, -⟩, -⟩ := h
  obtain ⟨V, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := Y.embedding ⋙ e) Z
  have hi : i.hom.1 = 0 := (hb V Z.obj).1 (LinearMap.ext fun x => by
    change ε' V x ≫ i.hom.1 = ε' V x ≫ 0
    rw [hZ (ε' V x ≫ i.hom.1), Limits.comp_zero])
  exact (congrArg Subtype.val i.inv_hom_id).symm.trans
    ((congrArg (i.inv.1 ≫ ·) hi).trans Limits.comp_zero)

end BraidedFusionContainingRep

section TwoElements

open groupCohomology VecG

/-- The line of the non-trivial degree in the graded vector spaces of the group with two
elements, with the trivial equivariant structure. -/
abbrev signObject : Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action :=
  Gauging.lineWith (-1) 1

/-- The line of the non-trivial degree has no maps from the unit object and is not zero. -/
theorem signLine_hom_eq_zero :
    (∀ f : 𝟙_ (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).carrier ⟶ signObject.obj, f = 0) ∧
      𝟙 signObject.obj ≠ 0 :=
  ⟨fun f => single_hom_eq_zero (show (1 : ℤˣ) ≠ -1 by decide) f, id_single_ne_zero (-1)⟩

/-- The representations of the group with two elements containing themselves are not the
equivariantization of its graded vector spaces. -/
theorem not_isEquivariantizationOf_vecG
    (e : (BraidedFusionContainingRep.repSelf ℚ ℤˣ).carrier ⥤
      Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action) [e.Monoidal] :
    ¬ (BraidedFusionContainingRep.repSelf ℚ ℤˣ).IsEquivariantizationOf
        (BraidedGCrossedFusion.vecGObj ℚ ℤˣ) e := fun h => by
  have : (BraidedFusionContainingRep.repSelf ℚ ℤˣ).embedding.EssSurj :=
    inferInstanceAs (𝟭 (Rep.FinDim ℚ ℤˣ)).EssSurj
  exact signLine_hom_eq_zero.2 (h.id_eq_zero signObject signLine_hom_eq_zero.1)

/-- An equivariantization of the graded vector spaces of the group with two elements has a pair
of objects with non-trivial double braiding. -/
theorem exists_monodromy_ne_id {Y : BraidedFusionContainingRep.{0, v', u'} ℚ ℤˣ}
    {e : Y.carrier ⥤ Equivariant (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action}
    [e.Monoidal] (h : Y.IsEquivariantizationOf (BraidedGCrossedFusion.vecGObj ℚ ℤˣ) e) :
    ∃ A B : Y.carrier, (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 _ := by
  obtain ⟨-, he, -, b, hb, hμ⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨A, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := e) (Gauging.lineWith (-1) 1)
  obtain ⟨B, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := e) (Gauging.lineWith 1 Gauging.signCharRat)
  refine Gauging.monodromy_lineWith_ne_one b hb ?_
  let _ := b
  have h2 : (β_ (e.obj A) (e.obj B)).hom ≫ (β_ (e.obj B) (e.obj A)).hom = 𝟙 _ := by
    rw [← cancel_mono (μ e A B), Category.assoc, ← hμ B A, ← reassoc_of% hμ A B, ← e.map_comp,
      hc, e.map_id, Category.comp_id, Category.id_comp]
  rw [← cancel_epi (i.hom ⊗ₘ j.hom), BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality, reassoc_of% h2, Category.comp_id]

end TwoElements

open Equivariant.Twisted in
/-- A braided tensor equivalence need not identify the embeddings: with the embedding of the
representations of the Klein group twisted by exchanging the factors, the equivariant graded
vector spaces are not the equivariantization. -/
theorem exists_not_isEquivariantizationOf_twisted :
    ∃ (Y : BraidedFusionContainingRep.{0, 0, 1} ℚ Klein)
      (e : Y.carrier ⥤ Equivariant (BraidedGCrossedFusion.vecGObj ℚ Klein).crossed.action)
      (_ : e.Monoidal), e.IsEquivalence ∧ IsTensorFunctor ℚ e ∧
        (∃ b : BraidedCategory
            (Equivariant (BraidedGCrossedFusion.vecGObj ℚ Klein).crossed.action),
          (BraidedGCrossedFusion.vecGObj ℚ Klein).crossed.IsEquivariantBraiding b ∧
            ∀ A B : Y.carrier, μ e A B ≫ e.map (β_ A B).hom =
              (b.braiding (e.obj A) (e.obj B)).hom ≫ μ e B A) ∧
        ¬ Y.IsEquivariantizationOf (BraidedGCrossedFusion.vecGObj ℚ Klein) e := by
  let X := BraidedGCrossedFusion.vecGObj ℚ Klein
  have : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts ℚ X.carrier
  have : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB ℚ
  have : MonoidalLinear ℚ X.carrier := IsMultitensor.monoidalLinear
  let θ : Klein →* Klein := (MulEquiv.prodComm : Klein ≃* Klein).toMonoidHom
  have hθ : Function.Surjective θ := (MulEquiv.prodComm : Klein ≃* Klein).surjective
  let b := X.crossed.equivariantBraidedCategory
  let F := Gauging.repFunctor (k := ℚ) X.crossed.action
  let hF : F.Braided := repFunctorBraided X.crossed
  obtain ⟨hfull, hfaith⟩ :=
    Gauging.repFunctor_fullyFaithful (k := ℚ) X.crossed.action IsFusion.unit_end
  have := Gauging.full_restriction (k := ℚ) θ hθ
  have := Gauging.faithful_restriction (k := ℚ) θ
  let Y : BraidedFusionContainingRep.{0, 0, 1} ℚ Klein :=
    { carrier := Equivariant X.crossed.action
      braiding := b
      isFusion := Equivariant.isFusion ℚ X.crossed.action
      embedding := Gauging.restriction θ ⋙ F
      embedding_isTensorFunctor := (Gauging.isTensorFunctor_restriction θ).comp
        (isTensorFunctor_repFunctor X.crossed)
      embedding_full := inferInstance
      embedding_faithful := inferInstance }
  refine ⟨Y, 𝟭 _, inferInstance, inferInstance, IsTensorFunctor.id ℚ _,
    ⟨b, fun X' Y' g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding X' Y' hW j,
      fun A B => (Category.id_comp _).trans (Category.comp_id _).symm⟩, fun h => ?_⟩
  obtain ⟨-, -, hemb, -⟩ := h
  have hF' : Equivariant.IsRepEmbedding F := ⟨_, isRepEmbeddingVia_repFunctor X.crossed⟩
  let L := Equivariant.Twisted.signLine (MonoidHom.fst ℤˣ ℤˣ)
  obtain ⟨i⟩ := hemb.nonempty_iso hF' L
  let j : (Gauging.restriction θ).obj L ≅ L := F.preimageIso i
  have h1 := LinearMap.congr_fun (j.hom.hom.hom.isIntertwining' (-1, 1)) (1 : ℚ)
  let c : ℚ := j.hom.hom.hom (1 : ℚ)
  change j.hom.hom.hom ((((1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)) = (((-1 : ℤˣ) : ℤ) : ℚ) • c at h1
  norm_num at h1
  have h1' : c = -c := h1
  have h2 : c = 0 := CharZero.eq_neg_self_iff.mp h1'
  have h3 : j.inv.hom.hom c = (1 : ℚ) :=
    congrArg (fun f => f.hom.hom (1 : ℚ)) j.hom_inv_id
  rw [h2] at h3
  exact zero_ne_one (α := ℚ) ((map_zero j.inv.hom.hom).symm.trans h3)

namespace BraidedGCrossedFusion

variable [Finite G]

/-- Every braided fusion category containing the representations has a de-equivariantization. -/
theorem exists_isDeEquivariantizationOf
    (Y : BraidedFusionContainingRep.{w, v', u'} k G) :
    ∃ X : BraidedGCrossedFusion.{w, w, v', max u' v'} k G, X.IsDeEquivariantizationOf Y := by
  have := Y.embedding_full
  have hι := Y.embedding_isTensorFunctor
  have hfus : @IsFusion k _ (Mod Y.carrier (deEquivAlgebra Y.embedding).X) _ _ _
      (deEquivTensorCategory Y.embedding) :=
    Gauging.braidedViaCenter_eq Y.embedding ▸ Gauging.isFusion_deEquiv Y.embedding hι
  obtain ⟨S, hS⟩ := exists_isDeEquivariantization Y.embedding hι
  let X : BraidedGCrossedFusion.{w, w, v', max u' v'} k G :=
    { carrier := Mod Y.carrier (deEquivAlgebra Y.embedding).X
      monoidal := deEquivTensorCategory Y.embedding
      isFusion := hfus
      crossed := S }
  exact ⟨X, S, hS, @BraidedGCrossed.IsEquivalent.refl _ _ _ _ _ _ _ _
    (deEquivTensorCategory Y.embedding) S⟩

/-- A braided `G`-crossed fusion category equivalent to a de-equivariantization is one. -/
theorem IsDeEquivariantizationOf.of_isEquivalent {X X' : BraidedGCrossedFusion.{w, w, v, u} k G}
    {Y : BraidedFusionContainingRep.{w, v', u'} k G} (h : X.IsDeEquivariantizationOf Y)
    (hX : X.crossed.IsEquivalent X'.crossed) : X'.IsDeEquivariantizationOf Y := by
  obtain ⟨S, hS, hS'⟩ := h
  let := deEquivTensorCategory Y.embedding Y.embedding_isTensorFunctor
  exact ⟨S, hS, hS'.trans hX⟩

/-- Two de-equivariantizations of one category are equivalent: the grading, the action and the
crossed braiding are fixed up to equivalence. -/
theorem IsDeEquivariantizationOf.isEquivalent {X X' : BraidedGCrossedFusion.{w, w, v, u} k G}
    {Y : BraidedFusionContainingRep.{w, v', u'} k G} (h : X.IsDeEquivariantizationOf Y)
    (h' : X'.IsDeEquivariantizationOf Y) : X.crossed.IsEquivalent X'.crossed := by
  let := deEquivTensorCategory Y.embedding Y.embedding_isTensorFunctor
  obtain ⟨S, hS, hX⟩ := h
  obtain ⟨S', hS', hX'⟩ := h'
  suffices S = S' by
    subst this
    exact hX.symm.trans hX'
  obtain ⟨-, hc, hb⟩ := hS.unique hS'
  obtain ⟨gr, act, br, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨gr', act', br', _, _, _, _, _, _, _, _⟩ := S'
  obtain rfl := hS.action_eq
  obtain rfl := hS'.action_eq
  obtain rfl : gr = gr' := by
    obtain ⟨c, _, _, _, _, _, _, _, _, _⟩ := gr
    obtain ⟨c', _, _, _, _, _, _, _, _, _⟩ := gr'
    obtain rfl : c = c' := funext fun g => funext fun M => propext (hc g M)
    rfl
  obtain rfl : @br = @br' := by
    funext g M hM N
    exact Iso.ext (by simpa using hb g M hM hM N)
  rfl

/-- When the braiding of the category with the algebra of functions is symmetric, every object of
the de-equivariantization has degree `1`. -/
theorem component_one_of_symmetric {Y : BraidedFusionContainingRep.{w, v', u'} k G}
    (hY : ∀ A B : Y.carrier, (β_ A B).hom ≫ (β_ B A).hom = 𝟙 _)
    {X : BraidedGCrossedFusion.{w, w, v, u} k G} (h : X.IsDeEquivariantizationOf Y)
    (A : X.carrier) : X.crossed.grading.component 1 A := by
  obtain ⟨S, hS, F, hF, hdeg, η, -, hE, -⟩ := h
  obtain ⟨M, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := F) A
  have hM : deEquivComponent Y.embedding 1 M := by
    change _ ≫ _ ≫ _ = _
    rw [inv_one, reassoc_of% hY _ M.X,
      (deEquivTranslation_eq_id_iff Y.embedding Y.embedding_isTensorFunctor 1).2 rfl]
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  exact (X.crossed.grading.component 1).prop_of_iso i (hdeg 1 M ((hS.component_iff 1 M).2 hM))

/-- The graded vector spaces of the group with two elements are not the de-equivariantization of
its representations, in which every module has degree `1`. -/
theorem not_isDeEquivariantizationOf_repSelf :
    ¬ (vecGObj ℚ ℤˣ).IsDeEquivariantizationOf (BraidedFusionContainingRep.repSelf ℚ ℤˣ) :=
  fun h => by
    have h1 := component_one_of_symmetric
      (fun A B => SymmetricCategory.symmetry (C := Rep.FinDim ℚ ℤˣ) A B) h signObject.obj
    have h2 : (1 : ℤˣ) = -1 := (h1 PUnit.unit).symm
    exact absurd h2 (by decide)

end BraidedGCrossedFusion

/-- The pseudofunctor constant at the representations of the group with two elements is not the
equivariantization. -/
theorem not_isEquivariantizationFunctor_constantAt :
    ¬ IsEquivariantizationFunctor
      (constantAt (B := BraidedGCrossedFusion.{0, 0, 0, 1} ℚ ℤˣ)
        (BraidedFusionContainingRep.repSelf ℚ ℤˣ)) := by
  rintro ⟨e, he, hobj, -⟩
  exact @not_isEquivariantizationOf_vecG (e _) (he _) (hobj (BraidedGCrossedFusion.vecGObj ℚ ℤˣ))

/-- Over an algebraically closed field of characteristic zero and for a finite group the
equivariantization is such a pseudofunctor. -/
theorem exists_isEquivariantizationFunctor [IsAlgClosed k] [CharZero k] [Finite G] :
    ∃ Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ
      BraidedFusionContainingRep.{w, v, max u v w} k G, IsEquivariantizationFunctor Φ :=
  ⟨_, Gauging.isEquivariantizationFunctor_equivariantization⟩

/-- On underlying objects an equivariantization pseudofunctor sends each functor to that functor,
and it separates transformations on the underlying objects of equivariant objects. -/
theorem IsEquivariantizationFunctor.underlying
    {Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ BraidedFusionContainingRep.{w, v', u'} k G}
    (h : IsEquivariantizationFunctor Φ) :
    ∃ e : ∀ X, (Φ.obj X).carrier ⥤ Equivariant X.crossed.action,
      (∀ X, (e X).IsEquivalence) ∧
      (∀ X X' (F : X ⟶ X'), Nonempty
        ((Φ.map F).functor ⋙ e X' ⋙ Equivariant.forget X'.crossed.action ≅
          e X ⋙ Equivariant.forget X.crossed.action ⋙ F.functor)) ∧
      ∀ X X' (F F' : X ⟶ X') (τ τ' : F ⟶ F'), Φ.map₂ τ = Φ.map₂ τ' →
        ∀ A : Equivariant X.crossed.action, τ.app.app A.obj = τ'.app.app A.obj := by
  obtain ⟨e, _, hobj, -, -, i, -, hnat, -⟩ := h
  refine ⟨e, fun X => (hobj X).2.1, fun X X' F => ⟨Functor.isoWhiskerRight (i X X' F)
    (Equivariant.forget X'.crossed.action)⟩, fun X X' F F' τ τ' hττ A => ?_⟩
  have := (hobj X).2.1
  obtain ⟨B, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := e X) A
  have h₁ : ((i X X' F).hom.app B).1 ≫ τ.app.app ((e X).obj B).obj =
      ((i X X' F).hom.app B).1 ≫ τ'.app.app ((e X).obj B).obj :=
    (hnat X X' F F' τ B).symm.trans
      ((congrArg (fun t => ((e X').map (t.app.app B)).1 ≫ ((i X X' F').hom.app B).1) hττ).trans
        (hnat X X' F F' τ' B))
  have hm : IsIso ((i X X' F).hom.app B).1 :=
    inferInstanceAs (IsIso ((Equivariant.forget X'.crossed.action).map ((i X X' F).hom.app B)))
  have h₂ := (cancel_epi ((i X X' F).hom.app B).1).1 h₁
  have hj : j.inv.1 ≫ j.hom.1 = 𝟙 A.obj := congrArg Subtype.val j.inv_hom_id
  have n₁ := τ.app.naturality j.hom.1
  have n₂ := τ'.app.naturality j.hom.1
  rw [← Category.id_comp (τ.app.app A.obj), ← Category.id_comp (τ'.app.app A.obj),
    ← F.functor.map_id, ← hj, Functor.map_comp, Category.assoc, Category.assoc, n₁, n₂, h₂]

section Uniqueness

variable {Φ Φ' : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ
  BraidedFusionContainingRep.{w, v', u'} k G}

/-- Two equivariantization pseudofunctors are equivalent on objects, naturally in 1-cells and
2-cells and compatibly with the isomorphisms for composites and identities. -/
theorem IsEquivariantizationFunctor.exists_compatible_equivalence
    (h : IsEquivariantizationFunctor Φ) (h' : IsEquivariantizationFunctor Φ') :
    ∃ E : ∀ X, (Φ.obj X).carrier ⥤ (Φ'.obj X).carrier, (∀ X, (E X).IsEquivalence) ∧
      ∃ θ : ∀ (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X'),
          (Φ.map F).functor ⋙ E X' ≅ E X ⋙ (Φ'.map F).functor,
        (∀ X X' (F F' : X ⟶ X') (τ : F ⟶ F') (A : (Φ.obj X).carrier),
          (E X').map ((Φ.map₂ τ).app.app A) ≫ (θ X X' F').hom.app A =
            (θ X X' F).hom.app A ≫ (Φ'.map₂ τ).app.app ((E X).obj A)) ∧
        (∀ X X' X'' (F : X ⟶ X') (F' : X' ⟶ X'') (A : (Φ.obj X).carrier),
          (θ X X'' (F ≫ F')).hom.app A ≫ (Φ'.mapComp F F').hom.app.app ((E X).obj A) =
            (E X'').map ((Φ.mapComp F F').hom.app.app A) ≫
              (θ X' X'' F').hom.app ((Φ.map F).functor.obj A) ≫
                (Φ'.map F').functor.map ((θ X X' F).hom.app A)) ∧
        ∀ X (A : (Φ.obj X).carrier),
          (θ X X (𝟙 X)).hom.app A ≫ (Φ'.mapId X).hom.app.app ((E X).obj A) =
            (E X).map ((Φ.mapId X).hom.app.app A) := by
  obtain ⟨e, he, hobj, -, -, i, -, hnat, hcomp, hid, -⟩ := h
  obtain ⟨e', he', hobj', -, -, i', -, hnat', hcomp', hid', -⟩ := h'
  have : ∀ X, (e X).IsEquivalence := fun X => (hobj X).2.1
  have : ∀ X, (e' X).IsEquivalence := fun X => (hobj' X).2.1
  let E : ∀ X, (Φ.obj X).carrier ⥤ (Φ'.obj X).carrier := fun X => e X ⋙ (e' X).inv
  let j : ∀ X, E X ⋙ e' X ≅ e X := fun X => Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (e X) (e' X).asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  let ψ : ∀ (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X'),
      ((Φ.map F).functor ⋙ E X') ⋙ e' X' ≅ (E X ⋙ (Φ'.map F).functor) ⋙ e' X' := fun X X' F =>
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (j X') ≪≫ i X X' F ≪≫
      Functor.isoWhiskerRight (j X).symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (i' X X' F).symm ≪≫ (Functor.associator _ _ _).symm
  let θ := fun (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X') =>
    ((Functor.FullyFaithful.ofFullyFaithful (e' X')).whiskeringRight _).preimageIso (ψ X X' F)
  -- the underlying morphism of the image of `θ` in the equivariantization
  have key : ∀ X X' (F : X ⟶ X') (A : (Φ.obj X).carrier),
      ((e' X').map ((θ X X' F).hom.app A)).1 =
        ((j X').hom.app ((Φ.map F).functor.obj A)).1 ≫ ((i X X' F).hom.app A).1 ≫
          F.functor.map ((j X).inv.app A).1 ≫ ((i' X X' F).inv.app ((E X).obj A)).1 := by
    intro X X' F A
    have hθ : (e' X').map ((θ X X' F).hom.app A) = (ψ X X' F).hom.app A := by
      simp [θ]
    rw [hθ]
    simp only [ψ, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Category.id_comp,
      Category.comp_id]
    rfl
  refine ⟨E, fun X => inferInstanceAs (e X ⋙ (e' X).inv).IsEquivalence, θ, ?_, ?_, ?_⟩
  · intro X X' F F' τ A
    refine (e' X').map_injective (Equivariant.hom_ext ?_)
    rw [Functor.map_comp, Functor.map_comp]
    refine ((congrArg (((e' X').map ((E X').map _)).1 ≫ ·) (key X X' F' A)).trans ?_).trans
      (congrArg (· ≫ ((e' X').map _).1) (key X X' F A)).symm
    exact Gauging.square_transfer
      (congrArg Subtype.val ((j X').hom.naturality ((Φ.map₂ τ).app.app A)))
      (hnat X X' F F' τ A) (τ.app.naturality ((j X).inv.app A).1)
      (Gauging.inv_square (congrArg Subtype.val ((i' X X' F).inv_hom_id_app ((E X).obj A)))
        (congrArg Subtype.val ((i' X X' F').hom_inv_id_app ((E X).obj A)))
        (hnat' X X' F F' τ ((E X).obj A)))
  · intro X X' X'' F F' A
    refine (e' X'').map_injective (Equivariant.hom_ext ?_)
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    refine (congrArg (· ≫ ((e' X'').map _).1) (key X X'' (F ≫ F') A)).trans (Eq.trans ?_
      (congrArg (fun t => ((e' X'').map ((E X'').map _)).1 ≫ t ≫ ((e' X'').map _).1)
        (key X' X'' F' ((Φ.map F).functor.obj A))).symm)
    exact Gauging.composite_transfer F'.functor
      (congrArg Subtype.val ((j X'').hom.naturality ((Φ.mapComp F F').hom.app.app A)))
      (hcomp X X' X'' F F' A) (hcomp' X X' X'' F F' ((E X).obj A))
      (congrArg Subtype.val ((i' X X'' (F ≫ F')).inv_hom_id_app ((E X).obj A)))
      (congrArg Subtype.val ((i' X X' F).hom_inv_id_app ((E X).obj A)))
      (congrArg Subtype.val ((i' X' X'' F').hom_inv_id_app ((Φ'.map F).functor.obj ((E X).obj A))))
      (congrArg Subtype.val ((i' X' X'' F').inv.naturality ((θ X X' F).hom.app A)))
      (key X X' F A) (congrArg Subtype.val ((j X').inv_hom_id_app ((Φ.map F).functor.obj A)))
  · intro X A
    refine (e' X).map_injective (Equivariant.hom_ext ?_)
    erw [Functor.map_comp]
    refine (congrArg (· ≫ ((e' X).map _).1) (key X X (𝟙 X) A)).trans ?_
    exact Gauging.unit_transfer
      (congrArg Subtype.val ((j X).hom.naturality ((Φ.mapId X).hom.app.app A)))
      (hid X A) (hid' X ((E X).obj A))
      (congrArg Subtype.val ((i' X X (𝟙 X)).inv_hom_id_app ((E X).obj A)))
      (congrArg Subtype.val ((j X).hom_inv_id_app A))

end Uniqueness

section Equivalence

variable {C : Type u} [Category.{v'} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- An equivalence of braided `G`-crossed categories induces an equivalence of their
equivariantizations. -/
theorem BraidedGCrossed.Hom.isEquivalence_equivariantFunctor (F : BraidedGCrossed.Hom S S')
    [F.functor.IsEquivalence] : F.equivariantFunctor.IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => Equivariant.hom_ext
    (F.functor.map_injective (congrArg Subtype.val h))⟩
  full := ⟨fun {A B} f => by
    obtain ⟨f₀, h₀⟩ := F.functor.map_surjective (X := A.obj) (Y := B.obj) f.1
    refine ⟨⟨f₀, fun g => F.functor.map_injective ?_⟩, Equivariant.hom_ext h₀⟩
    have h : (S'.action.F g).map (F.functor.map f₀) ≫ (F.η g).inv.app B.obj ≫
        F.functor.map (B.u g).hom =
          ((F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom) ≫ F.functor.map f₀ :=
      h₀ ▸ f.2 g
    have n := (F.η g).inv.naturality f₀
    simp only [Functor.comp_map] at n
    rw [reassoc_of% n, Category.assoc, cancel_epi] at h
    rw [F.functor.map_comp, F.functor.map_comp, h]⟩
  essSurj := ⟨fun Z => by
    let A := F.functor.objPreimage Z.obj
    let i : F.functor.obj A ≅ Z.obj := F.functor.objObjPreimageIso Z.obj
    let w (g : G) : F.functor.obj ((S.action.F g).obj A) ≅ F.functor.obj A :=
      (F.η g).app A ≪≫ (S'.action.F g).mapIso i ≪≫ Z.u g ≪≫ i.symm
    have hw (g : G) : F.functor.map (F.functor.preimageIso (w g)).hom =
        (F.η g).hom.app A ≫ (S'.action.F g).map i.hom ≫ (Z.u g).hom ≫ i.inv :=
      F.functor.map_preimage _
    let B : Equivariant S.action :=
      { obj := A
        u := fun g => F.functor.preimageIso (w g)
        comm := fun g h => F.functor.map_injective (by
          have n := (F.η g).hom.naturality (F.functor.preimageIso (w h)).hom
          have m := (S'.action.γ g h).hom.naturality i.hom
          simp only [Functor.comp_map, Functor.comp_obj] at n m
          rw [F.functor.map_comp, F.functor.map_comp, hw g, hw (g * h), reassoc_of% n, hw h,
            ← reassoc_of% (F.η_γ g h A), ← reassoc_of% m, ← reassoc_of% Z.comm g h]
          simp) }
    exact ⟨B, ⟨Equivariant.isoMk (X := F.equivariantFunctor.obj B) (Y := Z) i fun g => by
      change _ = ((F.η g).inv.app A ≫ F.functor.map (F.functor.preimageIso (w g)).hom) ≫ i.hom
      rw [hw]
      simp
      rfl⟩⟩⟩

end Equivalence

section Isomorphic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {T : GroupAction G C}

/-- A monoidal functor isomorphic to an embedding of the representations is one. -/
theorem Equivariant.IsRepEmbedding.of_iso {F F' : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    [F'.Monoidal] (θ : F ≅ F') [NatTrans.IsMonoidal θ.hom] (h : IsRepEmbedding F') :
    IsRepEmbedding F := by
  obtain ⟨e, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hθ (V : Rep.FinDim k G) : (θ.inv.app V).1 ≫ (θ.hom.app V).1 = 𝟙 _ :=
    congrArg Subtype.val (θ.inv_hom_id_app V)
  have hθ' (V : Rep.FinDim k G) : (θ.hom.app V).1 ≫ (θ.inv.app V).1 = 𝟙 _ :=
    congrArg Subtype.val (θ.hom_inv_id_app V)
  have hm : NatTrans.IsMonoidal θ.inv := inferInstance
  refine ⟨fun V => (Linear.rightComp k (𝟙_ C) (θ.inv.app V).1).comp (e V),
    fun V V' f x => ?_, fun V X => ?_, fun V g x => ?_, ?_, fun V V' x x' => ?_⟩
  · change e V' (f.hom.hom x) ≫ (θ.inv.app V').1 = (e V x ≫ (θ.inv.app V).1) ≫ (F.map f).1
    rw [h₁, Category.assoc, Category.assoc]
    exact congrArg (e V x ≫ ·) (congrArg Subtype.val (θ.inv.naturality f))
  · constructor
    · intro f f' hf
      have : (θ.inv.app V).1 ≫ f = (θ.inv.app V).1 ≫ f' := (h₂ V X).1 (LinearMap.ext fun x =>
        (Category.assoc _ _ _).symm.trans
          ((LinearMap.congr_fun hf x).trans (Category.assoc _ _ _)))
      rw [← Category.id_comp f, ← Category.id_comp f', ← hθ' V, Category.assoc, Category.assoc,
        this]
    · intro l
      obtain ⟨f, hf⟩ := (h₂ V X).2 l
      refine ⟨(θ.hom.app V).1 ≫ f, LinearMap.ext fun x => Eq.trans ?_ (LinearMap.congr_fun hf x)⟩
      change (e V x ≫ (θ.inv.app V).1) ≫ (θ.hom.app V).1 ≫ f = e V x ≫ f
      rw [Category.assoc, reassoc_of% hθ V]
  · change ε (T.F g) ≫ (T.F g).map (e V x ≫ (θ.inv.app V).1) ≫ ((F.obj V).u g).hom =
      e V (V.obj.ρ g x) ≫ (θ.inv.app V).1
    rw [Functor.map_comp, Category.assoc, (θ.inv.app V).2 g, ← h₃, Category.assoc, Category.assoc]
  · change e (𝟙_ (Rep.FinDim k G)) (1 : k) ≫ (θ.inv.app _).1 = (ε F).1
    rw [h₄]
    exact congrArg Subtype.val hm.unit
  · change e (V ⊗ V') (x ⊗ₜ[k] x') ≫ (θ.inv.app _).1 =
      (λ_ (𝟙_ C)).inv ≫ (e V x ≫ (θ.inv.app V).1 ⊗ₘ e V' x' ≫ (θ.inv.app V').1) ≫ (μ F V V').1
    rw [h₅, Category.assoc, Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc]
    refine congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e V' x') ≫ t) ?_
    exact (congrArg Subtype.val (hm.tensor V V')).trans
      (congrArg (· ≫ (μ F V V').1) (Equivariant.tensorHom_val _ _))

end Isomorphic

section Monodromy

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {b : BraidedCategory (Equivariant S.action)}

/-- The double braiding of a part `W` of degree `g` of an equivariant object with an invariant
vector of another one, up to the action of `g`. -/
theorem BraidedGCrossed.IsEquivariantBraiding.monodromy_part (hb : S.IsEquivariantBraiding b)
    (Z V : Equivariant S.action) {g : G} {W : C} (hW : S.grading.component g W) (j : W ⟶ Z.obj)
    {x x' : 𝟙_ C ⟶ V.obj} (hx : ε (S.action.F g) ≫ (S.action.F g).map x ≫ (V.u g).hom = x') :
    W ◁ x ≫ j ▷ V.obj ≫ ((b.braiding Z V).hom ≫ (b.braiding V Z).hom).1 =
      W ◁ x' ≫ j ▷ V.obj := by
  have h1 : x' ▷ Z.obj ≫ (b.braiding V Z).hom.1 = ((λ_ Z.obj).hom ≫ (ρ_ Z.obj).inv) ≫
      Z.obj ◁ x' := by
    rw [hb V Z 1 (𝟙_ C) S.grading.unit_mem x', Equivariant.u_one_hom,
      ← S.trivialBraiding_unit_left, BraidedGCrossed.trivialBraiding_hom, Category.assoc]
  have h2 : (S.action.F g).map x ≫ (V.u g).hom = η (S.action.F g) ≫ x' := by
    rw [← hx, Functor.Monoidal.η_ε_assoc]
  change W ◁ x ≫ j ▷ V.obj ≫ (b.braiding Z V).hom.1 ≫ (b.braiding V Z).hom.1 = _
  rw [reassoc_of% hb Z V g W hW j, reassoc_of% S.braiding_naturality_right g W hW x,
    ← comp_whiskerRight_assoc, h2, comp_whiskerRight_assoc, ← whisker_exchange_assoc, h1,
    reassoc_of% S.braiding_unit_right g W hW]
  simp [whisker_exchange]

/-- An equivariant object centralizes a multiple of the unit object exactly when the degree of
each part of the first acts trivially on the vectors of the second. -/
theorem BraidedGCrossed.IsEquivariantBraiding.centralize_iff_part [MonoidalPreadditive C]
    [MonoidalLinear k C] (hb : S.IsEquivariantBraiding b) (Z V : Equivariant S.action)
    {U : Type*} [AddCommGroup U] [Module k U] {v : U →ₗ[k] (𝟙_ C ⟶ V.obj)}
    (hv : Gauging.IsUnitMultiple v) (r : G → U → U)
    (hr : ∀ g x, ε (S.action.F g) ≫ (S.action.F g).map (v x) ≫ (V.u g).hom = v (r g x)) :
    Centralize Z V ↔ ∀ (g : G) (W : C), S.grading.component g W →
      ∀ j : W ⟶ Z.obj, j ≠ 0 → ∀ x, r g x = x := by
  obtain ⟨n, c, π, hπ, htot⟩ := hv
  let f : Z.obj ⊗ V.obj ⟶ Z.obj ⊗ V.obj := ((b.braiding Z V).hom ≫ (b.braiding V Z).hom).1
  have h1 : Centralize Z V ↔ f = 𝟙 _ :=
    ⟨fun h => congrArg Subtype.val h, fun h => Equivariant.hom_ext h⟩
  have h2 (x : U) (i : Fin n) : v x ≫ π i = c.repr x i • 𝟙 (𝟙_ C) :=
    LinearMap.congr_fun (f := (Linear.rightComp k _ (π i)).comp v)
      (g := (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))).comp (c.coord i))
      (c.ext fun l => (hπ l i).trans (by
        change _ = c.repr (c l) i • 𝟙 (𝟙_ C)
        rw [c.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul])) x
  have h3 {g : G} {W : C} (hW : S.grading.component g W) (j : W ⟶ Z.obj) (x : U) :
      W ◁ v x ≫ j ▷ V.obj ≫ f = W ◁ v (r g x) ≫ j ▷ V.obj :=
    hb.monodromy_part Z V hW j (hr g x)
  rw [h1]
  constructor
  · intro h g W hW j hj x
    have h4 := h3 hW j x
    rw [h, Category.comp_id, whisker_exchange, whisker_exchange] at h4
    refine c.ext_elem fun i => ?_
    have h5 := congrArg (· ≫ Z.obj ◁ π i) h4
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h2,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
      Category.comp_id] at h5
    have h6 : j ▷ 𝟙_ C ≠ 0 := fun h => hj (by
      rw [← cancel_epi (ρ_ W).hom, ← rightUnitor_naturality, h, Limits.zero_comp,
        Limits.comp_zero])
    exact (smul_left_injective k h6 h5).symm
  · intro h
    obtain ⟨m, g, W, j, p, hW, hj⟩ := Gauging.exists_homogeneous_sum S.grading Z.obj
    have h4 (i : Fin m) : j i ▷ V.obj ≫ f = j i ▷ V.obj := by
      by_cases h0 : j i = 0
      · rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
      · rw [← Category.id_comp (j i ▷ V.obj), ← MonoidalCategory.whiskerLeft_id, ← htot,
          whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, h3 (hW i), h _ _ (hW i) _ h0]
    rw [← Category.id_comp f, ← id_whiskerRight, ← hj, sum_whiskerRight, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [comp_whiskerRight, Category.assoc, h4]

end Monodromy

namespace BraidedFusionContainingRep

variable {Y : BraidedFusionContainingRep.{w, v', u'} k G}
  {X : BraidedGCrossedFusion.{w, w, v, u} k G} {e : Y.carrier ⥤ Equivariant X.crossed.action}
  [e.Monoidal]

/-- An object of an equivariantization centralizes a representation exactly when the degrees of
its parts act trivially on the representation. -/
theorem IsEquivariantizationOf.centralize_embedding_iff (h : Y.IsEquivariantizationOf X e)
    (A : Y.carrier) (V : Rep.FinDim k G) :
    Centralize A (Y.embedding.obj V) ↔ ∀ (g : G) (W : X.carrier),
      X.crossed.grading.component g W → ∀ j : W ⟶ (e.obj A).obj, j ≠ 0 → V.obj.ρ g = 1 := by
  obtain ⟨hT, hE, ⟨v, -, hu, hr, -, -⟩, b, hb, hμ⟩ := h
  have : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k X.carrier := IsMultitensor.monoidalLinear
  let _ : e.Braided := { (inferInstance : e.Monoidal) with braided := hμ }
  have : Module.Finite k V.obj.V := V.property
  refine (centralize_map_iff e).symm.trans ((hb.centralize_iff_part (e.obj A)
    (e.obj (Y.embedding.obj V)) (Gauging.isUnitMultiple_of_bijective (v V) (hu V))
      (fun g => V.obj.ρ g) (hr V)).trans ?_)
  exact forall₅_congr fun g W hW j hj => ⟨fun h => LinearMap.ext h, fun h x => by rw [h]; rfl⟩

/-- An object of an equivariantization centralizes the representations exactly when it has degree
`1`: the centralizer of the representations is the equivariantization of the trivial component. -/
theorem IsEquivariantizationOf.centralize_iff_component_one [Finite G]
    (h : Y.IsEquivariantizationOf X e) (A : Y.carrier) :
    (∀ V, Centralize A (Y.embedding.obj V)) ↔ X.crossed.grading.component 1 (e.obj A).obj := by
  simp only [h.centralize_embedding_iff]
  constructor
  · intro h1
    refine X.crossed.grading.of_forall_hom_to_eq_zero fun g W hg hW j => by_contra fun hj => hg ?_
    classical
    have h2 := h1 (Rep.FinDim.regularAlgebraMon k G).X g W hW j hj
    have h3 : (Pi.single 1 1 : G → k) (g⁻¹ * g) = (Pi.single 1 1 : G → k) g :=
      congrFun (LinearMap.congr_fun h2 (Pi.single 1 1 : G → k)) g
    simpa [Pi.single_apply] using h3
  · intro h1 V g W hW j hj
    obtain rfl : g = 1 := by_contra fun hg =>
      hj (X.crossed.grading.eq_zero_of_ne hg hW h1 j)
    exact map_one _

/-- A representation is transparent in an equivariantization exactly when the degrees of the
non-zero objects act trivially on it. -/
theorem IsEquivariantizationOf.mugerCenter_embedding_iff [Finite G]
    (h : Y.IsEquivariantizationOf X e) (V : Rep.FinDim k G) :
    mugerCenter Y.carrier (Y.embedding.obj V) ↔ ∀ (g : G) (W : X.carrier),
      X.crossed.grading.component g W → ¬ Limits.IsZero W → V.obj.ρ g = 1 := by
  have := Fintype.ofFinite G
  have : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have := h.2.1
  rw [mugerCenter_iff]
  constructor
  · intro h1 g W hW h0
    obtain ⟨A, ι, π, hι, -⟩ := Equivariant.exists_induced X.crossed.action W
    obtain ⟨B, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := e) A
    refine (h.centralize_embedding_iff B V).1 (h1 B).symm g W hW
      (X.crossed.action.unitIso.inv.app W ≫ ι 1 ≫ i.inv.1) fun h2 => h0
        ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    have hi : i.inv.1 ≫ i.hom.1 = 𝟙 A.obj := congrArg Subtype.val i.inv_hom_id
    have h3 := congrArg (· ≫ i.hom.1 ≫ π 1 ≫ X.crossed.action.unitIso.hom.app W) h2
    simpa [reassoc_of% hi, reassoc_of% hι 1] using h3
  · intro h1 B
    exact ((h.centralize_embedding_iff B V).2 fun g W hW j hj =>
      h1 g W hW fun h0 => hj (h0.eq_of_src j 0)).symm

/-- An object of an equivariantization centralizes the centralizer of the representations exactly
when it is transparent in the trivial component. -/
theorem IsEquivariantizationOf.double_centralizer_iff [Finite G]
    (h : Y.IsEquivariantizationOf X e) (A : Y.carrier) :
    letI := X.crossed.trivialComponentBraided
    centralizer (centralizer Y.embedding.essImage) A ↔
      ∃ hA : X.crossed.grading.component 1 (e.obj A).obj,
        mugerCenter (X.crossed.grading.component 1).FullSubcategory ⟨(e.obj A).obj, hA⟩ := by
  let S := X.crossed
  let _ := S.trivialComponentBraided
  have := Fintype.ofFinite G
  have : Limits.HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have h1 := fun B => h.centralize_iff_component_one B
  obtain ⟨hT, hE, -, b, hb, hμ⟩ := h
  let _ : e.Braided := { (inferInstance : e.Monoidal) with braided := hμ }
  have h2 (B : Y.carrier) : centralizer Y.embedding.essImage B ↔
      S.grading.component 1 (e.obj B).obj :=
    Iff.trans ⟨fun h V => h _ (Y.embedding.obj_mem_essImage V),
      fun h B' hB' => (h (Functor.essImage.witness hB')).of_iso_right hB'.getIso⟩ (h1 B)
  have h3 (Z Z' : Equivariant S.action) (hZ : S.grading.component 1 Z.obj)
      (hZ' : S.grading.component 1 Z'.obj) : Centralize Z Z' ↔
        (S.trivialBraiding Z.obj hZ Z'.obj).hom ≫ (S.trivialBraiding Z'.obj hZ' Z.obj).hom =
          𝟙 (Z.obj ⊗ Z'.obj) := by
    rw [S.centralize_iff_val, S.braiding_val_of_component_one hb Z Z' hZ,
      S.braiding_val_of_component_one hb Z' Z hZ']
  have h4 (Z Z' : (S.grading.component 1).FullSubcategory) : Centralize Z Z' ↔
      (S.trivialBraiding Z.obj Z.property Z'.obj).hom ≫
        (S.trivialBraiding Z'.obj Z'.property Z.obj).hom = 𝟙 (Z.obj ⊗ Z'.obj) :=
    ⟨fun h => congrArg (fun f => f.hom) h, fun h => ObjectProperty.hom_ext _ h⟩
  constructor
  · intro h5
    have hV (V V' : Rep.FinDim k G) : Centralize V V' := SymmetricCategory.symmetry V V'
    have hA := (h1 A).1 fun V => h5 _ fun B' hB' =>
      ((hV V (Functor.essImage.witness hB')).map Y.embedding).of_iso_right hB'.getIso
    refine ⟨hA, (mugerCenter_iff _).2 fun Z => (h4 _ _).2 ?_⟩
    obtain ⟨I, ι, π, hι, -, htot, -⟩ := Equivariant.exists_induced S.action Z.obj
    have hI := S.grading.of_total ι π htot fun g => S.component_one_map g Z.property
    obtain ⟨B, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := e) I
    have h6 := h5 B ((h2 B).2 ((S.grading.component 1).prop_of_iso
      ((Equivariant.forget S.action).mapIso i.symm) hI))
    have h7 := (h3 _ _ hA hI).1 ((h6.map e).of_iso_right i)
    let f : Z.obj ⟶ I.obj := S.action.unitIso.inv.app Z.obj ≫ ι 1
    have hf : f ≫ π 1 ≫ S.action.unitIso.hom.app Z.obj = 𝟙 _ := by
      simp [f, reassoc_of% hι 1]
    have h8 := congrArg (· ≫ (e.obj A).obj ◁ (π 1 ≫ S.action.unitIso.hom.app Z.obj))
      (S.monodromy_naturality_right hA Z.property hI f)
    simp only [h7, Category.comp_id, Category.assoc] at h8
    rw [← MonoidalCategory.whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_id] at h8
    simpa using h8.symm
  · rintro ⟨hA, h5⟩ B hB
    exact (centralize_map_iff e).1 ((h3 _ _ hA ((h2 B).1 hB)).2
      ((h4 _ _).1 ((mugerCenter_iff _).1 h5 ⟨(e.obj B).obj, (h2 B).1 hB⟩)))

end BraidedFusionContainingRep

namespace BraidedGCrossedFusion

/-- The choice of the tensor product over the algebra of functions does not matter: with any other
one, `X` is the de-equivariantization of `Y` exactly when it is equivalent to the modules with the
structure given by the same conditions. -/
theorem isDeEquivariantizationOf_iff_of_choice [Finite G]
    (X : BraidedGCrossedFusion.{w, w, v, u} k G) (Y : BraidedFusionContainingRep.{w, v', u'} k G)
    (c : TensorChoice Y.embedding Y.embedding_isTensorFunctor) :
    X.IsDeEquivariantizationOf Y ↔ ∃ S : BraidedGCrossed k G c.Modules,
      c.IsDeEquivariantization S ∧ S.IsEquivalent X.crossed :=
  exists_isDeEquivariantization_isEquivalent_iff c X.crossed

section Inverse

variable [IsAlgClosed k] [CharZero k] [Finite G]
  {X X' : BraidedGCrossedFusion.{w, w, w, max u w} k G}
  {Y : BraidedFusionContainingRep.{w, w, max u w} k G}

omit [IsAlgClosed k] in
/-- A braided fusion category containing the representations is an equivariantization of `X`
exactly when it is equivalent to the one given by the pseudofunctor. -/
theorem exists_isEquivariantizationOf_iff :
    (∃ (e : Y.carrier ⥤ Equivariant X.crossed.action) (_ : e.Monoidal),
      Y.IsEquivariantizationOf X e) ↔
      Bicategory.Equivalent _ Y (Gauging.equivariantization.obj X) := by
  constructor
  · rintro ⟨e, he, hT, hE, hR, b, hb, hμ⟩
    let E : Y.carrier ⥤ (Gauging.equivariantization.obj X).carrier := e
    let _ : E.Monoidal := he
    have hb' := BraidedGCrossed.IsEquivariantBraiding.unique hb
      (b' := X.crossed.equivariantBraidedCategory)
      fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j
    let _ : E.Braided :=
      { braided := fun A B => (hμ A B).trans
          (congrArg (· ≫ μ e B A) (congrArg Iso.hom (hb' (e.obj A) (e.obj B)))) }
    have : E.IsEquivalence := hE
    obtain ⟨θ, hθ⟩ := hR.exists_iso
      (⟨_, Gauging.Equivariantization.repFunctor_vec X⟩ :
        Equivariant.IsRepEmbedding (Gauging.repFunctor (k := k) X.crossed.action))
    exact (BraidedFusionContainingRep.equivalent_of_isEquivalence
      (X := Y) (Y := Gauging.equivariantization.obj X) E hT θ (hθ := hθ)).1
  · rintro ⟨f, g, ⟨u⟩, ⟨c⟩⟩
    have hE : f.functor.IsEquivalence := (CategoryTheory.Equivalence.mk f.functor g.functor
      ⟨u.hom.app, u.inv.app, congrArg BraidedFusionContainingRep.Hom₂.app u.hom_inv_id,
        congrArg BraidedFusionContainingRep.Hom₂.app u.inv_hom_id⟩
      ⟨c.hom.app, c.inv.app, congrArg BraidedFusionContainingRep.Hom₂.app c.hom_inv_id,
        congrArg BraidedFusionContainingRep.Hom₂.app c.inv_hom_id⟩).isEquivalence_functor
    let e : Y.carrier ⥤ Equivariant X.crossed.action := f.functor
    let _ : e.Monoidal := f.braided.toMonoidal
    let θ : Y.embedding ⋙ e ≅ Gauging.repFunctor (k := k) X.crossed.action := f.compIso
    have : NatTrans.IsMonoidal θ.hom := f.compIso_monoidal
    exact ⟨e, inferInstance, f.isTensorFunctor, hE,
      .of_iso θ ⟨_, Gauging.Equivariantization.repFunctor_vec X⟩,
      X.crossed.equivariantBraidedCategory,
      fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j,
      fun A B => f.braided.braided A B⟩

/-- Braided `G`-crossed fusion categories are equivalent exactly when their equivariantizations
are. -/
theorem equivalent_equivariantization_iff :
    Bicategory.Equivalent _ (Gauging.equivariantization.obj X)
      (Gauging.equivariantization.obj X') ↔ X.crossed.IsEquivalent X'.crossed := by
  let Φ : BraidedGCrossedFusion.{w, w, w, max u w} k G ⥤ᵖ
    BraidedFusionContainingRep.{w, w, max u w} k G := Gauging.equivariantization
  constructor
  · rintro ⟨f, g, ⟨η₁⟩, ⟨η₂⟩⟩
    have := Gauging.isEquivalence_mapFunctor_equivariantization X X'
    have := Gauging.isEquivalence_mapFunctor_equivariantization X' X
    have := Gauging.isEquivalence_mapFunctor_equivariantization X X
    have := Gauging.isEquivalence_mapFunctor_equivariantization X' X'
    obtain ⟨F, ⟨a⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ.mapFunctor X X') f
    obtain ⟨F', ⟨a'⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ.mapFunctor X' X) g
    let u : 𝟙 X ≅ F ≫ F' := (Φ.mapFunctor X X).preimageIso
      (Φ.mapId X ≪≫ η₁ ≪≫ Bicategory.whiskerRightIso a.symm g ≪≫
        Bicategory.whiskerLeftIso (Φ.map F) a'.symm ≪≫ (Φ.mapComp F F').symm)
    let c : F' ≫ F ≅ 𝟙 X' := (Φ.mapFunctor X' X').preimageIso
      (Φ.mapComp F' F ≪≫ Bicategory.whiskerRightIso a' (Φ.map F) ≪≫
        Bicategory.whiskerLeftIso g a ≪≫ η₂ ≪≫ (Φ.mapId X').symm)
    have hF : F.functor.IsEquivalence := (CategoryTheory.Equivalence.mk F.functor F'.functor
      ⟨u.hom.app, u.inv.app, congrArg BraidedGCrossed.Hom₂.app u.hom_inv_id,
        congrArg BraidedGCrossed.Hom₂.app u.inv_hom_id⟩
      ⟨c.hom.app, c.inv.app, congrArg BraidedGCrossed.Hom₂.app c.hom_inv_id,
        congrArg BraidedGCrossed.Hom₂.app c.inv_hom_id⟩).isEquivalence_functor
    exact (BraidedGCrossed.isEquivalent_iff_exists_hom _ _).2 ⟨F, hF⟩
  · intro h
    obtain ⟨F, hF⟩ := (BraidedGCrossed.isEquivalent_iff_exists_hom _ _).1 h
    have : (Φ.map F).functor.IsEquivalence := F.isEquivalence_equivariantFunctor
    exact ⟨Φ.map F, BraidedFusionContainingRep.isEquivalence_of_isEquivalence_functor _⟩

/-- **De-equivariantization is inverse to equivariantization**: `X` is the de-equivariantization of
`Y` exactly when `Y` is the equivariantization of `X`.  The right side rests on no choice of a
tensor product of modules, so neither does the left. -/
theorem isDeEquivariantizationOf_iff :
    X.IsDeEquivariantizationOf Y ↔
      ∃ (e : Y.carrier ⥤ Equivariant X.crossed.action) (_ : e.Monoidal),
        Y.IsEquivariantizationOf X e := by
  rw [exists_isEquivariantizationOf_iff]
  obtain ⟨X', hX', f, g, ⟨u⟩, ⟨c⟩⟩ := Gauging.exists_isDeEquivariantizationOf_equivalent Y
  constructor
  · intro h
    obtain ⟨f', hf'⟩ := equivalent_equivariantization_iff.2 (hX'.isEquivalent h)
    exact ⟨g ≫ f', Bicategory.IsEquivalence.comp ⟨f, ⟨c.symm⟩, ⟨u.symm⟩⟩ hf'⟩
  · rintro ⟨g', hg'⟩
    exact hX'.of_isEquivalent (equivalent_equivariantization_iff.1
      ⟨f ≫ g', Bicategory.IsEquivalence.comp ⟨g, ⟨u⟩, ⟨c⟩⟩ hg'⟩)

/-- In terms of the de-equivariantization `X` of `Y`, on the equivariant objects of `X`: an object
centralizes the representations of `G` exactly when it has degree `1`; it centralizes all objects
which do so exactly when it is, moreover, transparent in the trivial component; and a representation
is transparent exactly when the degrees of the non-zero objects act trivially on it. -/
theorem IsDeEquivariantizationOf.exists_centralize_iff (h : X.IsDeEquivariantizationOf Y) :
    letI := X.crossed.trivialComponentBraided
    ∃ (e : Y.carrier ⥤ Equivariant X.crossed.action) (_ : e.Monoidal),
      Y.IsEquivariantizationOf X e ∧
      (∀ A, (∀ V, Centralize A (Y.embedding.obj V)) ↔
        X.crossed.grading.component 1 (e.obj A).obj) ∧
      (∀ A, centralizer (centralizer Y.embedding.essImage) A ↔
        ∃ hA : X.crossed.grading.component 1 (e.obj A).obj,
          mugerCenter (X.crossed.grading.component 1).FullSubcategory ⟨(e.obj A).obj, hA⟩) ∧
      ∀ V, mugerCenter Y.carrier (Y.embedding.obj V) ↔ ∀ (g : G) (W : X.carrier),
        X.crossed.grading.component g W → ¬ Limits.IsZero W → V.obj.ρ g = 1 :=
  let ⟨e, he, h'⟩ := isDeEquivariantizationOf_iff.{w, u}.1 h
  ⟨e, he, h', h'.centralize_iff_component_one, h'.double_centralizer_iff,
    h'.mugerCenter_embedding_iff⟩

/-- A category is non-degenerate exactly when its de-equivariantization has a faithful grading and a
non-degenerate component of degree `1`. -/
theorem IsDeEquivariantizationOf.hasTrivialMugerCenter_iff (h : X.IsDeEquivariantizationOf Y) :
    letI := X.crossed.trivialComponentBraided
    HasTrivialMugerCenter Y.carrier ↔ X.crossed.grading.IsFaithful ∧
      HasTrivialMugerCenter (X.crossed.grading.component 1).FullSubcategory := by
  obtain ⟨e, he, hT, hE, -, b, hb, hμ⟩ := isDeEquivariantizationOf_iff.{w, u}.1 h
  let _ := b
  let _ : e.Braided := { he with braided := hμ }
  have h1 : IsBraidedEquivalent k Y.carrier (Equivariant X.crossed.action) :=
    ⟨e, inferInstance, hT, hE⟩
  let _ := X.crossed.trivialComponentBraided
  exact h1.hasTrivialMugerCenter_iff.trans
    (X.crossed.hasTrivialMugerCenter_equivariant_iff hb fun _ _ => rfl)

end Inverse

section Vect

variable (k : Type w) [Field k] (G : Type w) [Group G]

/-- The vector spaces, all of degree `1`, with the trivial action of `G`. -/
def vect : BraidedGCrossedFusion.{w, w, w, w + 1} k G where
  carrier := FGModuleCat.{w} k
  isFusion := fgModuleCat_isFusion
  crossed := BraidedGCrossed.concentrated k G (FGModuleCat.{w} k)

/-- The de-equivariantization of the representations of `G`, as a category containing themselves, is
the category of vector spaces with everything in degree `1` and the trivial action. -/
theorem isDeEquivariantizationOf_vect [IsAlgClosed k] [CharZero k] [Finite G] :
    (vect k G).IsDeEquivariantizationOf (BraidedFusionContainingRep.repSelf k G) := by
  let e := Equivariant.vectFunctor k G
  have hE : e.IsEquivalence := Equivariant.vectFunctor_isEquivalence k G
  have : e.Additive := { }
  have : e.Linear k := { }
  have hR : Equivariant.IsRepEmbedding (𝟭 (Rep.FinDim k G) ⋙ e) :=
    .of_iso (Functor.leftUnitor e) (Equivariant.isRepEmbedding_vectFunctor k G)
  have hT : IsTensorFunctor k e := .of_isEquivalence e
  have hb : (BraidedGCrossed.concentrated k G (FGModuleCat.{w} k)).IsEquivariantBraiding
      (BraidedGCrossed.trivialEquivariantBraided G (FGModuleCat.{w} k)) :=
    (BraidedGCrossed.isEquivariantBraiding_ofBraided_iff k _ _ (fun _ => Or.inl rfl) _).2
      fun _ _ => rfl
  exact (isDeEquivariantizationOf_iff.{w, w + 1}).2 ⟨e, Equivariant.vectFunctor_monoidal k G, hT,
    hE, hR, _, hb,
    fun _ _ => Equivariant.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))⟩

end Vect

end BraidedGCrossedFusion

/-- A braided `G`-crossed fusion category is the de-equivariantization of its
equivariantization. -/
theorem exists_equivariantization_isDeEquivariantizationOf [IsAlgClosed k] [CharZero k] [Finite G] :
    ∃ Φ : BraidedGCrossedFusion.{w, w, w, max u w} k G ⥤ᵖ
        BraidedFusionContainingRep.{w, w, max u w} k G,
      IsEquivariantizationFunctor Φ ∧
        ∀ X : BraidedGCrossedFusion.{w, w, w, max u w} k G,
          X.IsDeEquivariantizationOf (Φ.obj X) := by
  have h := Gauging.isEquivariantizationFunctor_equivariantization.{w, w, max u w} (k := k) (G := G)
  obtain ⟨e, he, hobj, -⟩ := id h
  exact ⟨_, h, fun X =>
    BraidedGCrossedFusion.isDeEquivariantizationOf_iff.{w, u}.2 ⟨e X, he X, hobj X⟩⟩

section Induced

open BraidedGCrossed.Hom (equivariantFunctor)

variable {X Y : BraidedGCrossedFusion.{w, w, v, u} k G}

/-- The components of a 2-cell are morphisms of the induced equivariant objects. -/
theorem equivariantFunctor_twoCell {F F' : X ⟶ Y} (τ : F ⟶ F') (A : Equivariant X.crossed.action) :
    Equivariant.IsHom ((equivariantFunctor F).obj A) ((equivariantFunctor F').obj A)
      (τ.app.app A.obj) := fun g => by
  change (Y.crossed.action.F g).map (τ.app.app A.obj) ≫ (F'.η g).inv.app A.obj ≫
      F'.functor.map (A.u g).hom =
    ((F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom) ≫ τ.app.app A.obj
  rw [← cancel_epi ((F.η g).hom.app A.obj), reassoc_of% τ.comm g A.obj,
    Iso.hom_inv_id_app_assoc, Category.assoc, Iso.hom_inv_id_app_assoc, τ.app.naturality]

end Induced

section Comparison

open Gauging.Tampered

/-- The canonical comparisons of the representations of the Klein group, restricted to the first
factor, are coherent. -/
theorem isCoherentComparison_canonical :
    IsCoherentComparison Gauging.Tampered.Φ functor vec (comparison (1, -1) fun _ _ => 1) :=
  ⟨isMonoidal _ _ fun _ _ => Or.inl rfl, natural _ _, composite _ _ fun _ _ _ => (mul_one 1).symm,
    identity _ _ fun _ => rfl, embedded _ _ (Or.inl rfl)⟩

/-- Changed by a sign on one factor, the comparisons do not respect the embeddings. -/
theorem not_isCoherentComparison_embeddingSign :
    ¬ IsCoherentComparison Gauging.Tampered.Φ functor vec (comparison (-1, 1) embeddingSign) :=
  fun h => not_embedded h.2.2.2.2

/-- Changed by the scalar `2` on one summand, the comparisons are not monoidal. -/
theorem not_isCoherentComparison_monoidalScale :
    ¬ IsCoherentComparison Gauging.Tampered.Φ functor vec (comparison (1, -1) monoidalScale) :=
  fun h => not_isMonoidal h.1

/-- Changed by signs that are not multiplicative, the comparisons do not agree with composites. -/
theorem not_isCoherentComparison_compositionSign :
    ¬ IsCoherentComparison Gauging.Tampered.Φ functor vec (comparison (1, -1) compositionSign) :=
  fun h => not_composite h.2.2.1

end Comparison

end TensorCat

end
