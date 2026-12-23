import Canon.HigherCat.CoherentNat
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Enriched.FunctorCategory

/-!
# Strict natural transformations as homotopy coherent ones

Two diagrams `F`, `G` of simplicial sets on a small category `D` have a simplicial set of strict
natural transformations `Map(F, G)`, the hom object of the category of diagrams enriched over
simplicial sets: an `m`-simplex of it is a natural transformation `F × Δ[m] ⟶ G`.  They also have
a simplicial set of homotopy coherent natural transformations `HigherCat.coherentNat F G`.  A
strict transformation is a coherent one all of whose homotopies are constant.

## Main definitions

* `Published2.StrictTransformation.toCoherent F G`: the comparison map from `Map(F, G)` to the
  simplicial set of homotopy coherent natural transformations.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Enriched.FunctorCategory (enrichedHom enrichedHomπ enrichedHom_condition)

noncomputable section

namespace Published2.StrictTransformation

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The map `F(d) × Δ[m] ⟶ G(d)` at an object `d` of an `m`-simplex of `Map(F, G)`. -/
private def component {Δ : SimplexCategoryᵒᵖ} (φ : (enrichedHom SSet.{u} F G).obj Δ) (d : D) :
    F.obj d ⊗ SSet.stdSimplex.obj Δ.unop ⟶ G.obj d where
  app k := ↾fun a => ((enrichedHomπ SSet.{u} F G d).app Δ φ).app k
    (SSet.stdSimplex.objEquiv a.2).op a.1
  naturality k l f := by
    ext ⟨x, s⟩
    exact ConcreteCategory.congr_hom (((enrichedHomπ SSet.{u} F G d).app Δ φ).naturality f
      (SSet.stdSimplex.objEquiv s).op) x

/-- The maps of a simplex of `Map(F, G)` are natural in the object of `D`. -/
private theorem component_naturality {Δ : SimplexCategoryᵒᵖ}
    (φ : (enrichedHom SSet.{u} F G).obj Δ) {d e : D} (f : d ⟶ e) (l : SimplexCategoryᵒᵖ)
    (x : (F.obj d).obj l) (s : (SSet.stdSimplex.obj Δ.unop).obj l) :
    (G.map f).app l ((component φ d).app l ⟨x, s⟩) =
      (component φ e).app l ⟨(F.map f).app l x, s⟩ :=
  ConcreteCategory.congr_hom (Functor.HomObj.congr_app (ConcreteCategory.congr_hom
    (NatTrans.congr_app (enrichedHom_condition SSet.{u} F G f) Δ) φ) l
      (SSet.stdSimplex.objEquiv s).op) x

/-- The maps of a restriction of a simplex of `Map(F, G)` are the restrictions of its maps. -/
private theorem component_map {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (φ : (enrichedHom SSet.{u} F G).obj Δ) (d : D) :
    component ((enrichedHom SSet.{u} F G).map f φ) d =
      F.obj d ◁ SSet.stdSimplex.map f.unop ≫ component φ d := by
  ext l ⟨x, s⟩
  exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app
    (NatTrans.naturality_apply (enrichedHomπ SSet.{u} F G d) f φ) l
      (SSet.stdSimplex.objEquiv s).op) x

/-- The coherent family with constant homotopies of a simplex `φ` of `Map(F, G)`: its map of a
chain `σ = (d₀ ⟶ ⋯ ⟶ dₙ)` forgets the coordinate in `Δ[n]` and applies `F(d₀ ⟶ dₙ)` followed by
the map of `φ` at `dₙ`. -/
private def family {Δ : SimplexCategoryᵒᵖ} (φ : (enrichedHom SSet.{u} F G).obj Δ) :
    HigherCat.CoherentFamily F G (SSet.stdSimplex.obj Δ.unop) :=
  fun n σ => (F.map σ.hom ⊗ₘ snd Δ[n] _) ≫ component φ σ.right

private theorem family_isCoherent {Δ : SimplexCategoryᵒᵖ}
    (φ : (enrichedHom SSet.{u} F G).obj Δ) : (family φ).IsCoherent := by
  intro k n θ σ
  ext l ⟨x, t, s⟩
  refine (component_naturality φ _ l _ s).trans ?_
  refine congrArg (fun y => (component φ σ.right).app l ⟨y, s⟩) ?_
  have h : σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫ ((nerve D).map θ.op σ).hom ≫
      σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) = σ.hom :=
    (congrArg (_ ≫ ·) (σ.map_comp _ _).symm).trans (σ.map_comp _ _).symm
  have h' := (congrArg F.map h).symm.trans
    ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h' l) x).symm

variable (F G)

/-- The **comparison map from strict to homotopy coherent natural transformations** of diagrams
`F`, `G` of simplicial sets on a small category `D`.  Its source is the simplicial set
`Map(F, G)` of strict natural transformations, an `m`-simplex of which is a natural
transformation `φ` from `F × Δ[m]` to `G`.  The map regards `φ` as a coherent transformation with
constant homotopies: to a chain `d₀ ⟶ ⋯ ⟶ dₙ` it assigns the map `F(d₀) × Δ[n] × Δ[m] ⟶ G(dₙ)`
that sends `(x, t, s)` to the value of `φ` at the image of `x` in `F(dₙ)` and at `s`.

Original citation: Riehl (2014), Categorical homotopy theory, p.109.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 10.2, Lemma 9.9; Loregian, Coend calculus, arXiv:1501.02503, Definition 7.2.17; Shulman,
All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004
Convention: coherent transformations are the maps out of the bar resolution B(D, D, F) of F, and the comparison map is restriction along its projection to F, written out on chains. -/
def toCoherent : enrichedHom SSet.{u} F G ⟶ HigherCat.coherentNat F G where
  app Δ := ↾fun φ => ⟨family φ, family_isCoherent φ⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    funext n σ
    ext l ⟨x, t, s⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (component_map f φ σ.right) l)
      (⟨(F.map σ.hom).app l x, s⟩ : (F.obj σ.right ⊗ SSet.stdSimplex.obj _).obj l)

end Published2.StrictTransformation

end
