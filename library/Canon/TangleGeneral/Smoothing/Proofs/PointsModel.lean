import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Marked.Simplex

/-!
# Subdiagrams of marked curves as cut models of marked members

A condition on the horizontal points of marked curves is read by a condition on marked members
when a curve meets it exactly if all its members do.  If the latter is open, the curves with such
points are then the smooth families of the model of marked members at every multi-index, and
restricting them to topological simplices is natural in the intervals: it maps them to the diagram
of the cut model, by a weak equivalence at every level.

## Main definitions

* `TangleGeneral.Generation.IsReadBy P G`: the hypothesis.
* `TangleGeneral.Generation.pointsSmoothIso`: the curves as smooth families.
* `TangleGeneral.Generation.markedContIso`: continuous families as the level of the cut model.
* `TangleGeneral.Generation.pointsToDiagram`: the restriction.

## Main results

* `TangleGeneral.Generation.pointsToDiagram_app`: it factors through these at every level.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex baseMap)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The condition on marked members holds along the family of a marked curve exactly when its
horizontal points satisfy the condition on points. -/
def IsReadBy (P : PointCondition k) (G : MarkCondition k 1 (Fin (k + 1) → ℝ)) : Prop :=
  ∀ {l : ℕ} {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l),
    IsMarkedFamily (π := baseMap 0 k 1) G (simplexMembers (n := 1) σ.toLabelled) ↔ σ.HasPoints P

variable {P : PointCondition k} {hP : IsLocalCondition P}
  {G : MarkCondition k 1 (Fin (k + 1) → ℝ)} (hG : G.IsOpenCondition) (h : IsReadBy P G)

/-- The curves with such points as smooth families of members meeting the condition. -/
def pointsSmooth (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (pointsSub P hP).toDiagram.obj K ⟶
      (markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len).smooth where
  app _ := ↾fun z ↦ ⟨simplexMembers (k := k) (MarkedSimplex.toLabelled z.1),
    ⟨isTangFamily_simplexMembers _, stableTuple z.1.toPBordSimplex, rfl⟩,
    ((h z.1).2 z.2).good⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    ((congrArg simplexMembers (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)).trans
      (simplexMembers_spatial f.unop.toOrderHom (MarkedSimplex.toLabelled z.1)))

/-- They are all these families. -/
theorem isIso_pointsSmooth (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    IsIso (pointsSmooth (hP := hP) hG h K) := by
  have : ∀ L, IsIso ((pointsSmooth (hP := hP) hG h K).app L) := fun L ↦
    (isIso_iff_bijective _).2
      ⟨fun z z' hz ↦ Subtype.ext ((mono_iff_injective (((markedIso k).hom.app K).app L)).1
          inferInstance (simplexMembers_injective (congrArg Subtype.val hz :))),
        fun ⟨v, ⟨hv, hT⟩, hgood⟩ ↦ by
          obtain ⟨ρ, rfl⟩ := exists_simplexMembers_eq hv hT
          have hρ : MarkedSimplex.toLabelled (MarkedSimplex.ofLabelled ρ) = ρ :=
            LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl
          refine ⟨⟨MarkedSimplex.ofLabelled ρ, (h _).1 ?_⟩,
            Subtype.ext (congrArg simplexMembers hρ)⟩
          rw [hρ]
          exact ⟨hv, hgood⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The curves with such points are the smooth families of marked members. -/
def pointsSmoothIso (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (pointsSub P hP).toDiagram.obj K ≅
      (markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len).smooth :=
  have := isIso_pointsSmooth (hP := hP) hG h K
  asIso (pointsSmooth hG h K)

/-- The continuous families of the model of marked members form the level of the cut model. -/
def markedContIso (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len).cont ≅
      (markedCutModel G (baseMap 0 k 1)).diagram.obj K :=
  Iso.refl _

/-- The curves with such points restricted to continuous families of marked members, naturally in
the intervals. -/
def pointsToDiagram :
    (pointsSub P hP).toDiagram ⟶ (markedCutModel G (baseMap 0 k 1)).diagram where
  app K := (pointsSmoothIso hG h K).hom ≫
    (markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len).restrict ≫ (markedContIso hG K).hom
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext <| funext fun s ↦
      (congrFun (congrArg simplexMembers (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl))
        (stdToExt s)).trans (congrFun (simplexMembers_reindex (fun i ↦ (g.unop i).toOrderHom)
          (MarkedSimplex.toLabelled z.1)) (stdToExt s))

/-- At every level it is the restriction of smooth families. -/
theorem pointsToDiagram_app (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (pointsToDiagram (hP := hP) hG h).app K = (pointsSmoothIso hG h K).hom ≫
      (markedModel G hG (baseMap 0 k 1) fun i ↦ (K.unop i).len).restrict ≫
        (markedContIso hG K).hom :=
  rfl

end TangleGeneral.Generation
