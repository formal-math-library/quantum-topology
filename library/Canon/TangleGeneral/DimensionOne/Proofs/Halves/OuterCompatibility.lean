import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Boundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MarkedSlices
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Strand
import Canon.TangleGeneral.Generation.Proofs.Classes.MovedMarks

/-!
# Curves which are products of labelled points with time

The outer parts of the halves consist of vertical strands.  A family of curves is the product of a
labelled configuration with intervals of time when it has its intervals, the points over its
points, and their paths of planes; with zero marks this is an equality of marked curves.  A
translation in time moves such a product to the product with the moved intervals.

## Main results

* `TangleGeneral.DimensionOne.eq_suspTimed`: when a family of curves is such a product.
* `TangleGeneral.DimensionOne.eq_markedSlices`: the same for marked curves.
* `TangleGeneral.DimensionOne.moveMarked_markedSlices`: moved products.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (Turn MarkedSimplex BoxMove boxVector)
open TangleGeneral.Slices (SlicedLabel labelPlane)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}
  {c : C(P, SlicedLabel 0 k 0)} {hc : ∀ p, labelPlane 0 k 0 (c p) = a p}
  {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {y : ((timedLabelled a).obj K).obj L}

/-- **A family of curves is the product of a labelled configuration with intervals of time** when
it has the intervals of both, its points are those over the points of the configuration, and its
planes are the paths of their labels. -/
theorem eq_suspTimed {σ : TangSimplex 0 k (0 + 1) (fun i ↦ (K.unop i).len) L.unop.len}
    (hI : σ.I = IntSimplex.snocFamily (K := fun i ↦ (K.unop i).len) y.1.I y.2)
    (hM : ∀ x, x ∈ σ.M ↔ x.initBox ∈ y.1.M ∧ x.2 ∈ boxFamily σ.I)
    (hF : ∀ s v (hv : v ∈ fibre σ.M s)
      (hw : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v ∈
        fibre y.1.M s) t,
      (σ.framing s).toFun ⟨v, hv⟩ t = (c (y.1.label ⟨(_, s), hw⟩)).1.2 t) :
    σ = (((timedMap c hc ≫ suspTimed k 0).app K).app L y).1 := by
  have hIe : σ.I = (((timedMap c hc ≫ suspTimed k 0).app K).app L y).1.I := hI
  refine TangSimplex.ext_framing (PBordSimplex.ext hIe (Set.ext fun x ↦ ?_))
    fun s v hv hv' t ↦ ?_
  · rw [hM, hIe]
    rfl
  · have hw : Slices.dropTime v ∈ fibre y.1.M s := hv'.1
    have hw' : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v ∈
        fibre y.1.M s := (Slices.adjoint_inclTime v).symm ▸ hw
    exact (hF s v hv hw' t).trans (framing_suspTimed c hc y s v hv' hw' t).symm

/-- **Marked curves are labelled slices with times** when their curves are and their marks
vanish. -/
theorem eq_markedSlices {μ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len}
    (h : μ.toTangSimplex = (((timedMap c hc ≫ suspTimed k 0).app K).app L y).1)
    (hz : ∀ q, μ.mark q = 0) :
    μ = (((timedMap c hc ≫ markedSlices k).app K).app L y).1 :=
  MarkedSimplex.ext_mark h fun q hq _ ↦ hz ⟨q, hq⟩

/-- The turning vector of a strand is that of the label of its end. -/
theorem boxVector_strandLine {l : ℕ} (B : C(ExtSimplex l, Turn 0 k)) (b : Bool)
    (q : ℝ × ExtSimplex l × unitInterval) :
    boxVector (strandLine B b q) = endLine ((B q.2.1, b), q.2.2) :=
  Generation.boxVector_eq _

/-- **A product moved by a translation in time** is the product with the moved intervals. -/
theorem moveMarked_markedSlices (φ : BoxMove (k + 1) L.unop.len)
    (h₀ : ∀ (i : Fin k) s t, φ.toFun i.castSucc s t = t)
    (hd : ∀ s t, deriv (φ.toFun (Fin.last k) s) t = 1) :
    φ.moveMarked ((((timedMap c hc ≫ markedSlices k).app K).app L y).1 :
        MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len) =
      (((timedMap c hc ≫ markedSlices k).app K).app L
        (y.1, φ.intervals (IntSimplex.snocFamily (K := fun i ↦ (K.unop i).len) y.1.I y.2)
          (Fin.last k))).1 := by
  have hinv : ∀ (i : Fin k) s u, φ.inv i.castSucc s u = u := fun i s u ↦
    (h₀ i s _).symm.trans (φ.toFun_inv i.castSucc s u)
  have hderiv : ∀ i s t, deriv (φ.toFun i s) t = 1 := fun i s t ↦ by
    cases i using Fin.lastCases with
    | cast i => rw [show φ.toFun i.castSucc s = fun t ↦ t from funext (h₀ i s), deriv_id'']
    | last => exact hd s t
  refine eq_markedSlices (eq_suspTimed ?_ (fun x ↦ ?_) fun s v hv hw t ↦ ?_) fun q ↦ ?_
  · funext i
    cases i using Fin.lastCases with
    | cast i =>
      refine Eq.trans ?_
        (IntSimplex.snocFamily_castSucc (K := fun i ↦ (K.unop i).len) y.1.I _ i).symm
      refine Eq.trans ?_
        (IntSimplex.snocFamily_castSucc (K := fun i ↦ (K.unop i).len) y.1.I y.2 i)
      exact IntSimplex.ext (funext fun j ↦ funext fun s ↦ hinv i s _)
        (funext fun j ↦ funext fun s ↦ hinv i s _)
    | last =>
      exact (IntSimplex.snocFamily_last (K := fun i ↦ (K.unop i).len) y.1.I _).symm
  · have he : (φ.pullback x).initBox = x.initBox :=
      Prod.ext rfl (Prod.ext (funext fun i ↦ h₀ i x.2.2 _) rfl)
    change (φ.pullback x).initBox ∈ y.1.M ∧ (φ.pullback x).2 ∈ boxFamily _ ↔ _
    rw [he, ← φ.mem_boxFamily_intervals]
    exact Iff.rfl
  · have hw' : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap
        (φ.mapV s v) = ContinuousLinearMap.adjoint
          (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v := by
      rw [Slices.adjoint_inclTime, Slices.adjoint_inclTime]
      ext (i | i)
      · exact i.elim0
      · exact h₀ i s _
    have h1 : ∀ u, Generation.diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) u = u := fun u ↦ by
      ext (i | i)
      · exact i.elim0
      · simp [BoxMove.stretch, hderiv]
    change RealGrassmannian.mapEquiv _
      (((((timedMap c hc ≫ suspTimed k 0).app K).app L y).1.framing s).toFun ⟨φ.mapV s v, _⟩ t) = _
    rw [RealGrassmannian.mapEquiv_of_forall_apply_eq _ h1]
    refine (framing_suspTimed c hc y s (φ.mapV s v) _ (hw'.symm ▸ hw) t).trans ?_
    exact congrArg (fun z ↦ (c (y.1.label z)).1.2 t) (Subtype.ext (Prod.ext hw' rfl))
  · exact funext fun i ↦ mul_zero _

end TangleGeneral.DimensionOne
