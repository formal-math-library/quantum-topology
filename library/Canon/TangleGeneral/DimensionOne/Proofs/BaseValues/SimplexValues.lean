import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Families
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ValueAtLabel

/-!
# Values at simplices of configurations with intervals of time

A configuration with intervals of time at a multi-index gives a map out of the diagram which this
index corepresents, and a simplex of configurations a family of them.  A face which is constant in
a direction of space has no points, so on a part of such faces the maps are empty: the maps out of
configurations constant at an object on the empty ones have values at simplices of configurations,
constant at the object on such a part, and the values at the ends of an edge are homotopic.

## Main definitions

* `TangleGeneral.DimensionOne.HasConstant S`: every member is constant in a direction of space.
* `TangleGeneral.DimensionOne.elementMap z`, `elementPointMap z`: the maps of simplices and points.
* `TangleGeneral.DimensionOne.elementValue`: the values at a configuration.

## Main results

* `TangleGeneral.DimensionOne.reindex_M_eq_empty`: constant selections leave no point.
* `TangleGeneral.DimensionOne.isHomotopic_elementValue`: the values at the ends of an edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HigherBord HigherTangle
open Canon (mapSpace)
open TangleGeneral.Labels (LabelledSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- **A selection constant in a direction of space leaves no point.** -/
theorem reindex_M_eq_empty {K K' : Fin (k + 0) → ℕ} {l : ℕ} (σ : LabelledSimplex a K l)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (i : Fin (k + 0)) (h : ∀ p q, g i p = g i q) :
    (σ.reindex g).M = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨h₁, h₂⟩ := hz.2 i
  dsimp only [IntSimplex.reindex] at h₁ h₂
  rw [← h 0 (Fin.last _)] at h₂
  exact σ.toPBordSimplex.not_mem_interval i (by omega) (g i 0) hz.1 ⟨h₁.le, h₂.le⟩

/-- The intervals of a configuration with intervals of time, direction by direction. -/
def timedFamily {K : Fin (k + (0 + 1)) → SimplexCategory} {L : ℕ}
    (I : ∀ i : Fin (k + 0), IntSimplex (K i.castSucc).len L)
    (T : IntSimplex (K (Fin.last (k + 0))).len L) :
    ∀ i : Fin (k + (0 + 1)), IntSimplex (K i).len L :=
  IntSimplex.snocFamily (K := fun i : Fin (k + 0 + 1) ↦ (K i).len) I T

/-- The families are natural in the simplices. -/
theorem timedFamily_spatial {K : Fin (k + (0 + 1)) → SimplexCategory} {L L' : ℕ}
    (I : ∀ i : Fin (k + 0), IntSimplex (K i.castSucc).len L)
    (T : IntSimplex (K (Fin.last (k + 0))).len L) (f : Fin (L' + 1) → Fin (L + 1))
    (i : Fin (k + (0 + 1))) :
    timedFamily (fun i ↦ (I i).spatial f) (T.spatial f) i = (timedFamily I T i).spatial f := by
  induction i using Fin.lastCases (n := k + 0) <;> simp [timedFamily]

/-- The families are natural in the selections. -/
theorem timedFamily_reindex {K K' : Fin (k + (0 + 1)) → SimplexCategory} {L : ℕ}
    (I : ∀ i : Fin (k + 0), IntSimplex (K i.castSucc).len L)
    (T : IntSimplex (K (Fin.last (k + 0))).len L) (g : K' ⟶ K) (i : Fin (k + (0 + 1))) :
    timedFamily (fun i ↦ (I i).reindex (g i.castSucc).toOrderHom)
        (T.reindex (g (Fin.last (k + 0))).toOrderHom) i =
      (timedFamily I T i).reindex (g i).toOrderHom := by
  induction i using Fin.lastCases (n := k + 0) <;> simp [timedFamily]

/-- The intervals of configurations with intervals of time. -/
def timedIntervals : timedLabelled a ⟶ IntN (k + (0 + 1)) where
  app K :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ timedFamily (K := K.unop) z.1.I z.2
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        funext fun i ↦ timedFamily_spatial (K := K.unop) z.1.I z.2 f.unop.toOrderHom i }
  naturality K K' g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    funext fun i ↦ timedFamily_reindex (K := K.unop) (K' := K'.unop) z.1.I z.2 g.unop i

/-- A configuration without points is the empty one with its intervals. -/
theorem timedEmpty_timedIntervals {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((timedLabelled a).obj K).obj L) (hz : z.1.M = ∅) :
    ((timedEmpty a).app K).app L (((timedIntervals (a := a)).app K).app L z) = z := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (LabelledSimplex.eq_empty _ hz).symm
    exact congrArg (LabelledSimplex.empty a) (funext fun i ↦ IntSimplex.snocFamily_castSucc
      (K := fun i : Fin (k + 0 + 1) ↦ (K.unop i).len) z.1.I z.2 i)
  · exact IntSimplex.snocFamily_last (K := fun i : Fin (k + 0 + 1) ↦ (K.unop i).len) z.1.I z.2

variable {R : Fin (k + (0 + 1)) → SimplexCategory}

/-- Every member of a part of the diagram of an index is constant in a direction of space. -/
abbrev HasConstant (S : Local.Sub (mapSpace.corep (op R))) : Prop :=
  ∀ {J : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((mapSpace.corep (op R)).obj J).obj l), S.Mem f →
      ∃ i : Fin (k + 0), ∀ p q,
        ((f : op R ⟶ J).unop i.castSucc).toOrderHom p =
          ((f : op R ⟶ J).unop i.castSucc).toOrderHom q

/-- **A simplex of configurations at an index, as a family of maps.** -/
abbrev elementMap {l : ℕ} (z : ((timedLabelled a).obj (op R)) _⦋l⦌) :
    mapSpace.corep (op R) ⋙ tensorRight Δ[l] ⟶ timedLabelled a :=
  (mapSpace.evalCorep (op R) (timedLabelled a)).inv.app (op ⦋l⦌) z

/-- The point of the point. -/
abbrev elementVertex : (Δ[0] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 0

/-- **A configuration at an index, as a map.** -/
abbrev elementPointMap (z : ((timedLabelled a).obj (op R)) _⦋0⦌) :
    mapSpace.corep (op R) ⟶ timedLabelled a :=
  Local.insertAt _ elementVertex ≫ elementMap z

/-- The map of a configuration sends a face to its selection. -/
theorem elementPointMap_apply (z : ((timedLabelled a).obj (op R)) _⦋0⦌)
    {J : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((mapSpace.corep (op R)).obj J).obj l) :
    ((elementPointMap z).app J).app l f = ((timedLabelled a).map (f : op R ⟶ J)).app l
      (((timedLabelled a).obj (op R)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op z) := by
  change ((timedLabelled a).map _).app l (((timedLabelled a).obj _).map
    (SSet.stdSimplex.objEquiv _).op z) = _
  refine congrArg (fun t ↦ ((timedLabelled a).map (f : op R ⟶ J)).app l
    (((timedLabelled a).obj (op R)).map t z)) (congrArg Quiver.Hom.op ?_)
  exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The map of a face of a simplex of configurations. -/
theorem insertAt_elementMap {l : ℕ} (z : ((timedLabelled a).obj (op R)) _⦋l⦌) (v : Fin (l + 1)) :
    Local.insertAt _ (SSet.stdSimplex.obj₀Equiv.symm v) ≫ elementMap z =
      elementPointMap (((timedLabelled a).obj (op R)).map
        (SimplexCategory.const ⦋0⦌ ⦋l⦌ v).op z) := by
  refine diagram_hom_ext fun K L f ↦ ?_
  rw [elementPointMap_apply, ← Functor.map_comp_apply, ← op_comp]
  change ((timedLabelled a).map _).app L (((timedLabelled a).obj _).map
    (SSet.stdSimplex.objEquiv _).op z) = _
  refine congrArg (fun t ↦ ((timedLabelled a).map (f : op R ⟶ K)).app L
    (((timedLabelled a).obj (op R)).map (Quiver.Hom.op t) z)) ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable (S : Local.Sub (mapSpace.corep (op R)))

/-- The intervals of a simplex of configurations on a part of its faces. -/
abbrev elementBase {l : ℕ} (z : ((timedLabelled a).obj (op R)) _⦋l⦌) :
    S.toDiagram ⋙ tensorRight Δ[l] ⟶ IntN (k + (0 + 1)) :=
  Functor.whiskerRight S.ι (tensorRight Δ[l]) ≫ elementMap z ≫ timedIntervals

variable {S} (hS : HasConstant S)

include hS in
/-- **Simplices of configurations are empty on faces constant in a direction of space.** -/
theorem elementBase_timedEmpty {l : ℕ} (z : ((timedLabelled a).obj (op R)) _⦋l⦌) :
    Functor.whiskerRight S.ι (tensorRight Δ[l]) ≫ elementMap z =
      elementBase S z ≫ timedEmpty a := by
  refine diagram_hom_ext fun K L f ↦ (timedEmpty_timedIntervals _ ?_).symm
  obtain ⟨i, hi⟩ := hS f.1.1 f.1.2
  exact reindex_M_eq_empty _ _ i hi

variable {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))} (x : C.Obj)

/-- **The value at a configuration** of maps constant at an object on the empty ones. -/
abbrev elementValue (z : ((timedLabelled a).obj (op R)) _⦋0⦌) :
    constFibre (timedEmpty a) x ⟶ constFibre S.ι x :=
  constFibreMap (Local.insertAt _ elementVertex ≫ elementBase S z) (elementPointMap z)
    (by rw [← reassoc_of% Local.whiskerRight_insertAt, elementBase_timedEmpty hS,
      Category.assoc, Category.assoc]; rfl) x

/-- **The values at the ends of an edge of configurations are homotopic.** -/
theorem isHomotopic_elementValue (z : ((timedLabelled a).obj (op R)) _⦋1⦌) :
    Canon.IsHomotopic
      (elementValue hS x (((timedLabelled a).obj (op R)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z))
      (elementValue hS x
        (((timedLabelled a).obj (op R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op z)) := by
  let F := boundaryFamilies (elementBase S z) (elementMap z) (elementBase_timedEmpty hS z) x
  have key : ∀ v : Fin 2,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ (β_ _ _).hom ≫ uncurry F =
        elementValue hS x (((timedLabelled a).obj (op R)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op z) := fun v ↦ by
    rw [lift_braiding_hom_assoc, ← Local.comp_evVertex, boundaryFamilies_evVertex]
    refine (cancel_mono (constFibreι S.ι x)).1 ?_
    rw [constFibreMap_ι, constFibreMap_ι, insertAt_elementMap]
  exact Canon.IsHomotopic.of_homotopy ((β_ _ _).hom ≫ uncurry F) (key 0) (key 1)

end TangleGeneral.DimensionOne
