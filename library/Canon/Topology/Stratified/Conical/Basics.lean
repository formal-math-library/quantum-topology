/-
The category and ∞-category of basics.
-/
import Canon.Topology.Stratified.Conical.Map
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Family
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Singular manifolds and basics

Singular manifolds with their open embeddings form a category, and a simplicial category in which
a `p`-simplex of morphisms from `X` to `Y` is a conically smooth open embedding
`X × Δ^p_e → Y × Δ^p_e` over the extended simplex `Δ^p_e`, which is `ℝ^p` by its barycentric
coordinates other than the first.

## Main definitions

* `Topology.Snglr`, `Topology.BscCat`: singular manifolds, and the full subcategory of basics.
* `Topology.embeddingSpace X Y`: the simplicial set of conically smooth open embeddings.
* `Topology.SnglrInfty`, `Topology.BscInfty`: the simplicial categories.
* `Topology.Bsc`: the category and the ∞-category of basics with their inclusions.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Set

noncomputable section

namespace Topology

/-- A basic: a singular manifold of the form `ℝ^k × C(L)` with `L` a compact conically smooth
stratified space. It is given by a chart of the atlas whose image is the whole space: the
dimension of the chart is `k` and its link is `L`.

See more: ayala-francis-primer p.42
See more: ayala-francis-tanaka-stratified p.7
See more: ayala-francis-primer p.42, ayala-francis-tanaka-stratified p.7 -/
def ConicallySmoothStratifiedSpace.IsBasic (X : ConicallySmoothStratifiedSpace) : Prop :=
  ∃ φ ∈ X.charts, range φ.map = univ

/-- The category `Snglr` of singular manifolds: conically smooth stratified spaces, with the
conically smooth open embeddings as morphisms. -/
def Snglr : Type 1 :=
  ConicallySmoothStratifiedSpace

namespace Snglr

/-- The conically smooth stratified space of an object. -/
def toSpace (X : Snglr) : ConicallySmoothStratifiedSpace :=
  X

/-- A conically smooth stratified space as an object. -/
def of (X : ConicallySmoothStratifiedSpace) : Snglr :=
  X

instance category : LargeCategory Snglr where
  Hom X Y := {f : X.toSpace.carrier → Y.toSpace.carrier // IsConicallySmoothOpenEmbedding f}
  id _ := ⟨id, isConicallySmoothOpenEmbedding_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩

end Snglr

/-- The category of basics: the full subcategory of `Snglr` on the basics. -/
def BscCat : Type 1 :=
  ObjectProperty.FullSubcategory fun X : Snglr => X.toSpace.IsBasic

instance : LargeCategory BscCat :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- The inclusion `ι : Bsc ⊂ Snglr`. -/
def BscCat.ι : BscCat ⥤ Snglr :=
  ObjectProperty.ι _

/-- The barycentric coordinates of a point of the extended simplex `ℝ^p`. -/
def barycentric {p : ℕ} (s : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.cons (1 - ∑ i, s i) s

/-- The affine map of extended simplices which takes the `j`-th vertex to vertex `θ j`. -/
def simplexMap {p q : ℕ} (θ : Fin (q + 1) → Fin (p + 1)) (s : Fin q → ℝ) : Fin p → ℝ :=
  fun i => ∑ j, if θ j = i.succ then barycentric s j else 0

theorem sum_barycentric {p : ℕ} (s : Fin p → ℝ) : ∑ j, barycentric s j = 1 := by
  simp [barycentric, Fin.sum_univ_succ]

theorem barycentric_simplexMap {p q : ℕ} (θ : Fin (q + 1) → Fin (p + 1)) (s : Fin q → ℝ)
    (a : Fin (p + 1)) :
    barycentric (simplexMap θ s) a = ∑ j, if θ j = a then barycentric s j else 0 := by
  induction a using Fin.cases with
  | succ i => simp [barycentric, simplexMap]
  | zero =>
    have h : ∑ a, ∑ j, (if θ j = a then barycentric s j else 0) = 1 := by
      rw [Finset.sum_comm]
      simp [sum_barycentric]
    rw [Fin.sum_univ_succ] at h
    show 1 - ∑ i, simplexMap θ s i = _
    simp only [simplexMap]
    linarith

theorem simplexMap_id {p : ℕ} (s : Fin p → ℝ) : simplexMap id s = s := by
  funext i
  simp [simplexMap, barycentric]

theorem simplexMap_comp {p q r : ℕ} (θ : Fin (q + 1) → Fin (p + 1))
    (η : Fin (r + 1) → Fin (q + 1)) (s : Fin r → ℝ) :
    simplexMap (θ ∘ η) s = simplexMap θ (simplexMap η s) := by
  funext i
  simp only [simplexMap, Function.comp_apply, barycentric_simplexMap]
  calc ∑ j, (if θ (η j) = i.succ then barycentric s j else 0)
      = ∑ j, ∑ a, (if η j = a then if θ a = i.succ then barycentric s j else 0 else 0) := by
        simp
    _ = ∑ a, ∑ j, (if η j = a then if θ a = i.succ then barycentric s j else 0 else 0) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

theorem contDiff_simplexMap {p q : ℕ} (θ : Fin (q + 1) → Fin (p + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (simplexMap θ) := by
  refine contDiff_pi.2 fun i => ContDiff.sum fun j _ => ?_
  by_cases h : θ j = i.succ
  · simp only [h, if_true]
    induction j using Fin.cases with
    | zero => exact contDiff_const.sub (ContDiff.sum fun a _ => contDiff_apply ℝ ℝ a)
    | succ a => exact contDiff_apply ℝ ℝ a
  · simp only [h, if_false]
    exact contDiff_const

/-- The space of conically smooth open embeddings of `X` into `Y`: the simplicial set whose
`p`-simplices are the conically smooth open embeddings `X × Δ^p_e → Y × Δ^p_e` over `Δ^p_e`, each
given by its component in `Y`, with the simplicial operators pulling back along the affine maps
of extended simplices. -/
def embeddingSpace (X Y : ConicallySmoothStratifiedSpace) : SSet.{0} where
  obj n := {f : (Fin n.unop.len → ℝ) × X.carrier → Y.carrier //
    IsOpenEmbeddingFamily (Fin n.unop.len → ℝ) f}
  map θ := TypeCat.ofHom fun f =>
    ⟨fun z => f.1 (simplexMap (⇑θ.unop.toOrderHom) z.1, z.2),
      f.2.pullback (contDiff_simplexMap _)⟩
  map_id n := by
    ext f z
    exact congrArg (fun s => f.1 (s, z.2)) (simplexMap_id z.1)
  map_comp θ η := by
    ext f z
    exact congrArg (fun s => f.1 (s, z.2))
      (simplexMap_comp (⇑θ.unop.toOrderHom) (⇑η.unop.toOrderHom) z.1)

/-- The family which is constantly the identity. -/
def embeddingSpace.id (X : ConicallySmoothStratifiedSpace) : 𝟙_ SSet.{0} ⟶ embeddingSpace X X where
  app _ := TypeCat.ofHom fun _ => ⟨fun z => z.2, isOpenEmbeddingFamily_id⟩
  naturality _ _ _ := rfl

/-- Composition of embeddings, parameter by parameter. -/
def embeddingSpace.comp (X Y Z : ConicallySmoothStratifiedSpace) :
    embeddingSpace X Y ⊗ embeddingSpace Y Z ⟶ embeddingSpace X Z where
  app _ := TypeCat.ofHom fun f => ⟨fun z => f.2.1 (z.1, f.1.1 z), f.2.2.comp f.1.2⟩
  naturality _ _ _ := rfl

/-- The ∞-category `Snglr^∞` as a simplicial category: its objects are the singular manifolds and
its space of morphisms from `X` to `Y` is the space of conically smooth open embeddings
`embeddingSpace X Y`, composed parameter by parameter. -/
def SnglrInfty : Type 1 :=
  ConicallySmoothStratifiedSpace

/-- The singular manifold of an object. -/
def SnglrInfty.space (X : SnglrInfty) : ConicallySmoothStratifiedSpace :=
  X

instance : EnrichedCategory SSet.{0} SnglrInfty where
  Hom X Y := embeddingSpace X.space Y.space
  id X := embeddingSpace.id X.space
  comp X Y Z := embeddingSpace.comp X.space Y.space Z.space
  id_comp _ _ := by
    ext n f
    rfl
  comp_id _ _ := by
    ext n f
    rfl
  assoc _ _ _ _ := by
    ext n f
    rfl

/-- The ∞-category of basics, as a simplicial category: the full ∞-subcategory of `Snglr^∞` on
the basics, with all of the space of conically smooth open embeddings between two basics. -/
def BscInfty : Type 1 :=
  {X : SnglrInfty // X.space.IsBasic}

/-- The object of `Snglr^∞`. -/
def BscInfty.toSnglr (X : BscInfty) : SnglrInfty :=
  X.1

instance : EnrichedCategory SSet.{0} BscInfty where
  Hom X Y := embeddingSpace X.toSnglr.space Y.toSnglr.space
  id X := embeddingSpace.id X.toSnglr.space
  comp X Y Z := embeddingSpace.comp X.toSnglr.space Y.toSnglr.space Z.toSnglr.space
  id_comp _ _ := by
    ext n f
    rfl
  comp_id _ _ := by
    ext n f
    rfl
  assoc _ _ _ _ := by
    ext n f
    rfl

/-- The inclusion in `Snglr^∞` of the ∞-category of basics. -/
def BscInfty.ι : EnrichedFunctor SSet.{0} BscInfty SnglrInfty where
  obj X := X.toSnglr
  map _ _ := 𝟙 _
  map_id X := Category.comp_id _
  map_comp _ _ _ := by
    ext n f
    rfl

/-- `Bsc`, the category and the ∞-category of basics with their inclusions `ι` in singular
manifolds. First: the category whose objects are the basics `ℝ^k × C(L)`, `L` a compact singular
manifold, and whose morphisms are all conically smooth open embeddings between them, with the
inclusion functor into `Snglr`. Second: the simplicial category with the same objects and the
spaces of conically smooth open embeddings, with the inclusion into `Snglr^∞`.

See more: ayala-francis-tanaka-stratified p.9
See more: ayala-francis-tanaka-stratified p.8
See more: ayala-francis-tanaka-stratified p.22
See more: ayala-francis-tanaka-stratified p.9
Convention: basics are taken up to isomorphism, as singular manifolds with a chart onto the whole space; an ∞-category is given by a category enriched in simplicial sets, as in the source's construction, the Kan property of its morphism spaces being a theorem there; `Δ^p_e` is `ℝ^p` by barycentric coordinates, conical smoothness out of `X × Δ^p_e` is read in the products of charts with `ℝ^p`, and open embeddings have conically smooth inverses on their images. -/
def Bsc : (Σ C : Cat.{0, 1}, C ⥤ Snglr) ×
    (Σ' (C : Type 1) (_ : EnrichedCategory SSet.{0} C), EnrichedFunctor SSet.{0} C SnglrInfty) :=
  (⟨Cat.of BscCat, BscCat.ι⟩, ⟨BscInfty, inferInstance, BscInfty.ι⟩)

end Topology
