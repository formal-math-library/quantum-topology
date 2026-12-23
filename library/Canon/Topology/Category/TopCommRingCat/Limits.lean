import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Topology.Category.TopCommRingCat
import Mathlib.Topology.Sheaves.Forget

universe u

namespace TopCommRingLimits

open CategoryTheory Limits

/-- The product fan of a family of topological commutative rings: the product ring `∏ⱼ Rⱼ`
with the product topology, and the evaluations as projections.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def piFan {J : Type u} (F : J → TopCommRingCat.{u}) : Fan F :=
  Fan.mk (TopCommRingCat.of (∀ j, F j)) fun j =>
    ⟨Pi.evalRingHom (fun j => (F j : Type u)) j, continuous_apply j⟩

/-- The product fan is a limit: a family of continuous ring maps `B → Rⱼ` assembles to one
continuous ring map `B → ∏ⱼ Rⱼ`, and uniquely.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def piFanIsLimit {J : Type u} (F : J → TopCommRingCat.{u}) : IsLimit (piFan F) :=
  Fan.IsLimit.mk _
    (fun s => ⟨RingHom.pi fun j => (s.proj j).1, continuous_pi fun j => (s.proj j).2⟩)
    (fun _ _ => rfl)
    (fun _ _ hm => Subtype.ext (RingHom.ext fun x => funext fun j =>
      DFunLike.congr_fun (congrArg Subtype.val (hm j)) x))

/-- `TopCommRingCat` has all small products.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance hasProducts : HasProducts.{u} TopCommRingCat.{u} :=
  hasProducts_of_limit_fans (fun F => piFan F) (fun F => piFanIsLimit F)

/-- The equalizer fork of two maps `f, g : R ⟶ S` of topological commutative rings: the subring
`{x ∈ R | f x = g x}` with the subspace topology, and its inclusion into `R`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def equalizerFork {R S : TopCommRingCat.{u}} (f g : R ⟶ S) : Fork f g :=
  Fork.ofι (P := TopCommRingCat.of (f.1.eqLocus g.1))
    ⟨(f.1.eqLocus g.1).subtype, continuous_subtype_val⟩
    (Subtype.ext (RingHom.ext fun x => x.2))

/-- The equalizer fork is a limit: a continuous ring map `h : B → R` with `f ∘ h = g ∘ h` factors
uniquely through `{x | f x = g x}`, continuously for the subspace topology.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def equalizerForkIsLimit {R S : TopCommRingCat.{u}} (f g : R ⟶ S) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk' _ fun s =>
    ⟨⟨s.ι.1.codRestrict _ fun x => DFunLike.congr_fun (congrArg Subtype.val s.condition) x,
      s.ι.2.subtype_mk _⟩, rfl, fun hm => Subtype.ext (RingHom.ext fun x => Subtype.ext
        (DFunLike.congr_fun (congrArg Subtype.val hm) x))⟩

/-- `TopCommRingCat` has all equalizers.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance hasEqualizers : HasEqualizers TopCommRingCat.{u} :=
  @hasEqualizers_of_hasLimit_parallelPair _ _ fun {_ _ f g} =>
    HasLimit.mk ⟨equalizerFork f g, equalizerForkIsLimit f g⟩

/-- `TopCommRingCat` has all small limits: a limit of a diagram may be built as the subring of
the product cut out by the compatibilities, with the subspace topology of the product topology.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance hasLimits : HasLimits TopCommRingCat.{u} :=
  has_limits_of_hasEqualizers_and_products

/-- Ind-topological rings have all small limits; in particular the equalizer of products of
sections exists in `Ind TopCommRingCat`; no colimit over covers is built here.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem hasLimits_ind : HasLimits (Ind TopCommRingCat.{u}) :=
  inferInstance

/-- The underlying space of the product fan is the product in `TopCat`: the product topology is
the limit topology of the underlying spaces.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def forgetPiFanIsLimit {J : Type u} (F : J → TopCommRingCat.{u}) :
    IsLimit ((forget₂ TopCommRingCat.{u} TopCat.{u}).mapCone (piFan F)) where
  lift s := TopCat.ofHom ⟨fun x j => s.π.app ⟨j⟩ x,
    continuous_pi fun j => (s.π.app ⟨j⟩).hom.continuous⟩
  fac s j := by
    ext x
    rfl
  uniq s m hm := by
    ext x
    funext j
    exact ConcreteCategory.congr_hom (hm ⟨j⟩) x

/-- The underlying space of the equalizer fork is the equalizer in `TopCat`: the subspace
topology on `{x | f x = g x}` is the limit topology of the underlying spaces.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def forgetEqualizerForkIsLimit {R S : TopCommRingCat.{u}} (f g : R ⟶ S) :
    IsLimit ((forget₂ TopCommRingCat.{u} TopCat.{u}).mapCone (equalizerFork f g)) where
  lift s := TopCat.ofHom ⟨fun x => ⟨s.π.app .zero x,
      (ConcreteCategory.congr_hom (s.w .left) x).trans
        (ConcreteCategory.congr_hom (s.w .right) x).symm⟩,
    (s.π.app .zero).hom.continuous.subtype_mk _⟩
  fac s j := by
    cases j
    · ext x
      rfl
    · ext x
      exact ConcreteCategory.congr_hom (s.w .left) x
  uniq s m hm := by
    ext x
    exact Subtype.ext (ConcreteCategory.congr_hom (hm .zero) x)

/-- Forgetting the ring structure preserves products of topological commutative rings.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance preservesLimit_forget₂_discrete {J : Type u} (F : J → TopCommRingCat.{u}) :
    PreservesLimit (Discrete.functor F) (forget₂ TopCommRingCat.{u} TopCat.{u}) :=
  preservesLimit_of_preserves_limit_cone (piFanIsLimit F) (forgetPiFanIsLimit F)

/-- Forgetting the ring structure preserves equalizers of topological commutative rings.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance preservesLimit_forget₂_parallelPair {R S : TopCommRingCat.{u}} (f g : R ⟶ S) :
    PreservesLimit (parallelPair f g) (forget₂ TopCommRingCat.{u} TopCat.{u}) :=
  preservesLimit_of_preserves_limit_cone (equalizerForkIsLimit f g)
    (forgetEqualizerForkIsLimit f g)

/-- The forgetful functor from topological commutative rings to topological spaces preserves all
small limits.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
instance preservesLimits_forget₂_topCat :
    PreservesLimits (forget₂ TopCommRingCat.{u} TopCat.{u}) :=
  have : ∀ J : Type u, PreservesLimitsOfShape (Discrete J)
      (forget₂ TopCommRingCat.{u} TopCat.{u}) := fun _ =>
    preservesLimitsOfShape_of_discrete _
  have : PreservesLimitsOfShape WalkingParallelPair (forget₂ TopCommRingCat.{u} TopCat.{u}) :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoParallelPair K).symm⟩
  preservesLimits_of_preservesEqualizers_and_products _

/-- A presheaf of topological commutative rings on a space is a sheaf if and only if its
underlying presheaf of topological spaces is one (the forgetful functor preserves limits and
reflects isomorphisms).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem isSheaf_iff_isSheaf_forget₂ {X : TopCat.{u}} (F : TopCat.Presheaf TopCommRingCat.{u} X) :
    F.IsSheaf ↔ TopCat.Presheaf.IsSheaf (F ⋙ forget₂ TopCommRingCat.{u} TopCat.{u}) :=
  TopCat.Presheaf.isSheaf_iff_isSheaf_comp _ F

end TopCommRingLimits
