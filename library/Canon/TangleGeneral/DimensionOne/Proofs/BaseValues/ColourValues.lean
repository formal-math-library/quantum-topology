import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Families
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TwoColours
import Canon.TangleGeneral.Local.Proofs.AttachMono

/-!
# The values in two colours of configurations with intervals of time

Off the boundary of the cell the point with a label determines the cell and its label, and it is
not empty.  So the empty configurations and the points with all labels are a part of the labelled
configurations with intervals of time, and for two colours the two values are a trivial fibration.

## Main results

* `TangleGeneral.DimensionOne.mono_timedPoints`: the empty configurations and the points are a
  part.
* `TangleGeneral.DimensionOne.rlp_timedColours`: the values in two colours are a trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.DimensionZero (apply_eq_basePoint)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
  {K : Fin (k + 0) → ℕ} {g g' : ∀ i, Fin (K i + 1) →o Fin ((cellIndex (k + 0) k i).len + 1)}
  {u u' : C(ExtSimplex l, P)}

/-- The selection of a point with a label. -/
abbrev selectPoint (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))
    (g : ∀ i, Fin (K i + 1) →o Fin ((cellIndex (k + 0) k i).len + 1))
    (u : C(ExtSimplex l, P)) : LabelledSimplex a K l :=
  (LabelledSimplex.pointFamily a u (fun _ ↦ apply_eq_basePoint a _)
    fun i ↦ (cellIndex (k + 0) k i).len).reindex g

/-- The origin is a point of a selection which reaches both sides in every direction. -/
theorem origin_mem_selectPoint (hg : ∀ i, Function.Surjective (g i)) (s : ExtSimplex l) :
    (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))) ∈ fibre (selectPoint a g u).M s := by
  have hc : ∀ i, (cellIndex (k + 0) k i).len = 1 := fun i ↦ by
    simp [cellIndex]
  have h0 : ∀ i, (g i 0 : ℕ) = 0 := fun i ↦ by
    obtain ⟨x, hx⟩ := hg i 0
    exact Nat.le_zero.1 ((Fin.le_def.1 ((g i).monotone (Fin.zero_le x))).trans
      (le_of_eq (congrArg Fin.val hx)))
  have h1 : ∀ i, (g i (Fin.last _) : ℕ) = 1 := fun i ↦ by
    obtain ⟨x, hx⟩ := hg i (Fin.last _)
    refine le_antisymm (Nat.lt_succ_iff.1 ((g i (Fin.last _)).isLt.trans_le
      (by rw [hc]))) ?_
    exact le_of_eq_of_le ((congrArg Fin.val hx).trans (hc i)).symm
      (Fin.le_def.1 ((g i).monotone (Fin.le_last x)))
  refine ⟨⟨rfl, fun b ↦ rfl, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · constructor <;> simp [standardIntervals, cellIndex]
  · constructor <;>
      simp [LabelledSimplex.pointFamily, IntSimplex.reindex, TangSimplex.point,
        standardIntervals, h0, h1]

/-- A selection of a point with a label determines itself, off the boundary of the cell. -/
theorem selectPoint_injective (hg : ∀ i, Function.Surjective (g i))
    (e : selectPoint a g u = selectPoint a g' u') : g = g' ∧ u = u' := by
  refine ⟨funext fun i ↦ OrderHom.ext _ _ (funext fun j ↦ Fin.ext ?_),
    ContinuousMap.ext fun s ↦ ?_⟩
  · have h := congrArg (fun σ : LabelledSimplex a K l ↦ (σ.I i).a j (ExtSimplex.vertex 0)) e
    have h' : 4 * (((g i j : Fin _) : ℕ) : ℝ) - 3 = 4 * (((g' i j : Fin _) : ℕ) : ℝ) - 3 := h
    exact_mod_cast (by linarith : (((g i j : Fin _) : ℕ) : ℝ) = (((g' i j : Fin _) : ℕ) : ℝ))
  · have hq := origin_mem_selectPoint (a := a) (u := u) hg s
    exact label_eq e (0, s) hq (e ▸ hq)

variable (a)

/-- A point with a label off the boundary of the cell reaches both sides in every direction. -/
theorem surjective_of_not_mem_range
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((representable.{0} (cellIndex (k + (0 + 1)) k) ⋙
      tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P)).obj K).obj L)
    (hz : z ∉ Set.range (((Functor.whiskerRight
      (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P))).app K).app L))
    (i : Fin (k + 0)) :
    Function.Surjective
      ((z.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down i.castSucc).toOrderHom := by
  by_contra h
  exact hz ⟨(⟨z.1, (mem_cubeBoundary_iff _).2 ⟨i.castSucc, i.isLt, h⟩⟩, z.2), rfl⟩

/-- **The empty configurations and the points with labels are a part.** -/
instance mono_timedPoints :
    Mono (pushout.desc (timedEmpty a) (timedPointFamily a) (timedBoundary_timedEmpty a).symm) := by
  refine Local.mono_pushout_desc _ (fun {K L} z z' hz _ e ↦ ?_) (fun {K L} z I hz e ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := selectPoint_injective
      (g := fun i ↦ ((z.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down
        i.castSucc).toOrderHom)
      (g' := fun i ↦ ((z'.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down
        i.castSucc).toOrderHom)
      (u := z.2) (u' := z'.2)
      (fun i ↦ surjective_of_not_mem_range z hz i) (congrArg Prod.fst e :)
    refine Prod.ext (ULift.down_injective (funext fun i ↦ ?_)) h₂
    refine Fin.lastCases (n := k + 0) ?_ (fun j ↦ SimplexCategory.Hom.ext _ _ (congrFun h₁ j)) i
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (by
      have hc : (cellIndex (k + (0 + 1)) k (Fin.last (k + 0))).len = 0 := by simp [cellIndex]
      have h₁ := (((z.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down
        (Fin.last (k + 0))).toOrderHom x).isLt
      have h₂ := (((z'.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down
        (Fin.last (k + 0))).toOrderHom x).isLt
      omega)))
  · have hq := origin_mem_selectPoint (a := a)
      (g := fun i ↦ ((z.1 : ULift.{0} (K.unop ⟶ cellIndex (k + (0 + 1)) k)).down
        i.castSucc).toOrderHom)
      (u := z.2) (fun i ↦ surjective_of_not_mem_range z hz i) (ExtSimplex.vertex 0)
    have e' := congrArg LabelledSimplex.toPBordSimplex (congrArg Prod.fst e :)
    exact ((congrArg (fun σ ↦ fibre σ.M (ExtSimplex.vertex 0)) e').le hq).elim

variable (C : NUpleSimplicialSpace.{0} (k + (0 + 1))) (x : C.Obj)

/-- **The values in two colours are a trivial fibration.** -/
theorem rlp_timedColours (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x true)
        (colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x false)) :=
  rlp_twoValues (timedBoundary_timedEmpty (basePlanes k Bool)) x hK
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_timedValues (basePlanes k Bool) C x hC hK))

end TangleGeneral.DimensionOne
