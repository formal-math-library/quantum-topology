/-
Right modules over the little discs operad.
-/
import Canon.Lemmas.Links2.LittleDiscs.Active
import Canon.Published2.EmbeddingSpace
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Right modules over the little discs operad

A right module over the little discs operad has a space of families of `n` discs for every `n`.  A
configuration of smaller discs inside `n` unit discs acts on it: it sends a family of `n` discs to
the family of the smaller discs in them.  In other words a right module is a presheaf of spaces on
the category of discs.  The main example consists of the discs embedded in an oriented manifold.

## Main definitions

* `Published2.LittleDiscs.Discs ρ`: the category of discs and their embeddings by dilations,
  translations and frames.
* `Published2.LittleDiscs.RightModule ρ`: the category of right modules over the little discs.
* `Published2.LittleDiscs.RightModule.embeddings`: the right module of the discs embedded in an
  oriented manifold.
* `Published2.LittleDiscs.RightModule.pushforward`: the map of right modules induced by an embedding
  of oriented manifolds.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open Manifold (Orientation)
open scoped Manifold

namespace Published2.LittleDiscs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : Type*} [Group G]

/-- The *category of discs*.  An object is a number `n`, which stands for the disjoint union of `n`
unit discs of the space `E`.  A morphism from `m` discs to `n` discs is an operation of the little
discs operad, with frames in the group `G`, which forgets no disc: it embeds the `m` discs in the
`n` discs without overlap.

See more: lurie-ha p.932
Convention: the group `G` acts by any linear isometries `ρ`, in the source by rotations; only the operations that forget no disc are kept, which the source calls active. -/
structure Discs (ρ : G →* (E ≃ₗᵢ[ℝ] E)) where
  /-- The number of discs. -/
  card : ℕ

variable (ρ : G →* (E ≃ₗᵢ[ℝ] E))

/-- Embeddings of discs are composed as operations of the little discs operad. -/
instance : Category (Discs ρ) where
  Hom m n := {c : Operation E G (Fin m.card) (Fin n.card) // ∀ i, (c.slot i).isSome}
  id _ := ⟨.ofEquiv (.refl _), fun _ => rfl⟩
  comp c c' := ⟨c'.1.comp ρ c.1, Operation.isSome_comp ρ c'.2 c.2⟩
  id_comp c := Subtype.ext (Operation.comp_ofEquiv_refl ρ c.1)
  comp_id c := Subtype.ext (Operation.ofEquiv_refl_comp ρ c.1)
  assoc c c' c'' := Subtype.ext (Operation.comp_assoc ρ c''.1 c'.1 c.1).symm

variable [TopologicalSpace G]

/-- The embeddings of `m` discs in `n` discs form a space. -/
instance (m n : Discs ρ) : TopologicalSpace (m ⟶ n) :=
  instTopologicalSpaceSubtype

/-- The category of *right modules over the little discs operad*, with frames in `G`: the presheaves
`M` of spaces on the category of discs on which the embeddings of discs act continuously.  A
morphism is a family of continuous maps `M n → N n` that commutes with the embeddings of discs.

See more: kapranov-rozansky-witten-invariants p.14
See more: ayala-francis-factorization-homology p.14
Convention: a right module has spaces instead of vector spaces, and operations are inserted in all places at once, together with the permutations, by the embeddings of `m` discs in `n` discs. -/
abbrev RightModule : Type _ :=
  ObjectProperty.FullSubcategory fun M : (Discs ρ)ᵒᵖ ⥤ TopCat.{u} =>
    ∀ m n : Discs ρ, Continuous fun p : (m ⟶ n) × M.obj (op n) => M.map p.1.op p.2

namespace RightModule

variable {n : ℕ} {ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {N M : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The right module of the *discs embedded in the oriented manifold* `M`: its space of families of
`k` discs is the space of the embeddings in `M` of `k` copies of the open unit ball that preserve
the orientation, and an embedding of smaller discs in these is composed with the given one.  The
frames have to preserve the orientation of `ℝⁿ`, too.

See more: ayala-francis-factorization-homology p.14
Convention: the presheaf is restricted to the embeddings of discs in discs by dilations, translations and frames; only oriented manifolds with a differentiable structure are considered. -/
def embeddings (hρ : Continuous fun p : G × EuclideanSpace ℝ (Fin n) => ρ p.1 p.2)
    (hdet : ∀ g, 0 < LinearMap.det (ρ g).toLinearEquiv.toLinearMap) (oM : Orientation I M) :
    RightModule.{u} ρ where
  obj :=
    { obj k := .of (EmbeddingSpace (Fin k.unop.card)
        ((Orientation.euclidean n).restrictOpens (unitBall n)) oM)
      map c := TopCat.ofHom
        { toFun e := ⟨e.1.comp (Operation.wholeMap ρ c.unop),
            e.2.1.comp (Operation.isOpenEmbedding_whole c.unop.2), fun s _ y hf hs => e.2.2 _ _ y
              ((continuous_snd.comp ((Operation.wholeMap ρ c.unop).continuous.comp
                (.prodMk_right s))).continuousAt.comp hf)
              (Operation.hasLocalSign_whole hdet c.unop.2 s hf hs)⟩
          continuous_toFun := .subtype_mk ((Operation.continuous_comp_wholeMap hρ).comp
            (continuous_const.prodMk continuous_subtype_val)) _ }
      map_id _ := TopCat.ext fun e => Subtype.ext <| ContinuousMap.ext fun p =>
        congrArg e.1 (Operation.whole_ofEquiv_refl p)
      map_comp c c' := TopCat.ext fun e => Subtype.ext <| ContinuousMap.ext fun p =>
        congrArg e.1 (Operation.whole_comp c.unop.2 c'.unop.2 p) }
  property _ _ := .subtype_mk ((Operation.continuous_comp_wholeMap hρ).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- The map of right modules that an orientation-preserving embedding `g` of `N` in `M` induces: it
sends a family of discs in `N` to its image in `M`.

See more: ayala-francis-factorization-homology p.14 -/
def pushforward (hρ : Continuous fun p : G × EuclideanSpace ℝ (Fin n) => ρ p.1 p.2)
    (hdet : ∀ g, 0 < LinearMap.det (ρ g).toLinearEquiv.toLinearMap) {oN : Orientation I' N}
    {oM : Orientation I M} (g : EmbeddingSpace Unit oN oM) :
    embeddings hρ hdet oN ⟶ embeddings hρ hdet oM :=
  ObjectProperty.homMk { app _ := TopCat.ofHom (EmbeddingSpace.pushforward g) }

end RightModule

end Published2.LittleDiscs

end
