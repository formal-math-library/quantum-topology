import Canon.TangleGeneral.DimensionOne.Proofs.Generators
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Local.Proofs.Replacement
import Canon.TangleGeneral.Smoothing.Proofs.Forget

/-!
# Evaluation at the origin from the classes of marked curves

The zero mark gives every framed curve marks.  So the empty tangles and the framed point, which
has no horizontal point, lie among the marked curves without horizontal points, and the filtration
of marked curves gives the generators of the tangles of dimension one.

## Main definitions

* `TangleGeneral.DimensionOne.regularAttachedPoint`: the empty tangles with the framed point
  attached, among the marked curves without horizontal points.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_evOrigin_of_curves`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (Sub classesOver ExtendsOver toPairs)
open TangleGeneral.Generation (Marked MarkedSimplex regularCurves minimaCurves framedCurves
  regularCurves_le_minimaCurves minimaCurves_le_maximaCurves maximaCurves_le_framedCurves
  IsHorizontal IsCurveAt)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- Forgetting the zero mark gives the curves back. -/
theorem zeroMark_forget (k : ℕ) : Marked.zeroMark k ≫ Marked.forget k = 𝟙 _ :=
  rfl

/-- The empty tangles have no horizontal points. -/
theorem empty_zeroMark_mem {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (I : ((IntN (k + 1)).obj K).obj l) :
    (regularCurves k).Mem (((Tang.empty 0 k 1 ≫ Marked.zeroMark k).app K).app l I) :=
  fun _ hx _ ↦ hx.elim

/-- The framed point has no horizontal point. -/
theorem point_zeroMark_mem :
    (regularCurves k).Mem (((Marked.zeroMark k).app _).app _ (Tang.point 0 k 1)) := by
  intro x hx hh
  obtain ⟨h₁, h₂, h₃⟩ :
      x.1 = 0 ∧ (∀ b : Fin k, x.2.1 (Fin.castAdd 1 b) = 0) ∧
        x.2 ∈ boxFamily (k := fun i ↦ (cellIndex (k + 1) k i).len) fun _ ↦
          standardIntervals _ 0 := hx
  let c : ℝ → Fin (k + 1) → ℝ := fun t ↦ x.2.1 + t • Pi.single (Fin.last k) (1 : ℝ)
  have hd : HasDerivAt c (Pi.single (Fin.last k) (1 : ℝ)) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ)).const_add x.2.1
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0
    (fun i : Fin (k + 1) ↦ standardIntervals (cellIndex (k + 1) k i).len 0)
  have hcont : ContinuousAt (fun t ↦ ((x.1, c t, x.2.2.1) : Ambient 0 (k + 1) 0)) 0 :=
    continuousAt_const.prodMk (hd.continuousAt.prodMk continuousAt_const)
  have hmem : ((x.1, c 0, x.2.2.1) : Ambient 0 (k + 1) 0) ∈ W := (hWI (x.1, c 0, x.2.2)).2 (by
    simp only [c, zero_smul, add_zero]; exact h₃)
  have hc : IsCurveAt ((((Marked.zeroMark k).app _).app _ (Tang.point 0 k 1)).M) x c := by
    refine ⟨?_, by simp [c], ?_, ?_⟩
    · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    · rw [hd.deriv]
      exact fun e ↦ by simpa using congrFun e (Fin.last k)
    · refine (hcont.eventually (hW.mem_nhds hmem)).mono fun t ht ↦ ⟨h₁, fun b ↦ ?_, ?_⟩
      · have : (Fin.castAdd 1 b : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last b
        simp [c, h₂ b, Pi.single_eq_of_ne this]
      · exact (hWI (x.1, c t, x.2.2)).1 ht
  have h := hh _ hc.mem_verticalSpace
  simp [hd.deriv] at h

/-- The empty tangles with the framed point attached, among the marked curves without horizontal
points. -/
def regularAttachedPoint (k : ℕ) :
    pushout (representableBoundaryι (cellIndex (k + 1) k) ≫
        representable.desc (Tang.pointIntervals k 1))
      (representableBoundaryι (cellIndex (k + 1) k)) ⟶ (regularCurves k).toDiagram :=
  pushout.desc (Sub.lift (Tang.empty 0 k 1 ≫ Marked.zeroMark k) _ empty_zeroMark_mem)
    (representable.desc (C := (regularCurves k).toDiagram)
      ⟨((Marked.zeroMark k).app _).app _ (Tang.point 0 k 1), point_zeroMark_mem⟩)
    ((cancel_mono (regularCurves k).ι).1 (by
      rw [Category.assoc, Category.assoc, Sub.lift_ι]
      refine (congrArg (· ≫ Marked.zeroMark k) (Tang.cellBoundary_point 0 k 1)).symm.trans ?_
      rfl))

/-- Forgetting the marks gives the empty tangles with the framed point attached. -/
theorem regularAttachedPoint_forget (k : ℕ) :
    regularAttachedPoint k ≫ (regularCurves k).ι ≫ Marked.forget k =
      pushout.desc (Tang.empty 0 k 1) (representable.desc (Tang.point 0 k 1))
        (Tang.cellBoundary_point 0 k 1).symm := by
  refine pushout.hom_ext ?_ ?_
  · rw [regularAttachedPoint, pushout.inl_desc_assoc, pushout.inl_desc, ← Category.assoc,
      Sub.lift_ι, Category.assoc, zeroMark_forget, Category.comp_id]
  · rw [regularAttachedPoint, pushout.inr_desc_assoc, pushout.inr_desc]
    rfl

/-- **Tangles of dimension one from their generators.** Let the minimum be attached to the
curves without horizontal points, the framed functions be seen as all tangles, and `S` be
components of the pairs of a map without horizontal points and a minimum over which maps extend to
the framed functions and into which every map restricts.  If evaluation on these pairs is a weak
equivalence, evaluation at the origin is one. -/
theorem isWeakEquivalence_evOrigin_of_curves {C : NUpleSimplicialSpace.{0} (k + 1)}
    (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    {A B : Local.Diagram (k + 1)} {v : A ⟶ (regularCurves k).toDiagram} {i : A ⟶ B} [Mono i]
    {cap : B ⟶ (minimaCurves k).toDiagram}
    (h : v ≫ Sub.homOfLE (regularCurves_le_minimaCurves k) = i ≫ cap)
    (hattach : Local.IsLocal (pushout.desc (Sub.homOfLE (regularCurves_le_minimaCurves k)) cap h))
    (hall : Local.IsLocal ((framedCurves k).ι ≫ Marked.forget k))
    (S : Set (SSet.π₀ (pullback (mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) : SSet.{0})))
    (hext : ExtendsOver _ (SSet.mapπ₀ (toPairs (Canon.InjectiveReplacement.obj C) h) ⁻¹' S)
      (Sub.homOfLE ((minimaCurves_le_maximaCurves k).trans (maximaCurves_le_framedCurves k))))
    (hforced : ∀ y : (mapSpace (framedCurves k).toDiagram
        (Canon.InjectiveReplacement.obj C)) _⦋0⦌, SSet.π₀.mk y ∈
      classesOver _ (Sub.homOfLE
        ((minimaCurves_le_maximaCurves k).trans (maximaCurves_le_framedCurves k)))
          (SSet.mapπ₀ (toPairs (Canon.InjectiveReplacement.obj C) h) ⁻¹' S))
    (hbase : Canon.IsWeakEquivalence ((componentsSubcomplex _ S).ι ≫ pullback.fst _ _ ≫
      mapSpace.precomp (regularAttachedPoint k) (Canon.InjectiveReplacement.obj C)))
    (x : C.Obj) : IsWeakEquivalence (evOrigin k 1 C x) :=
  have hT := Local.isTarget_replacement hC hK
  isWeakEquivalence_evOrigin_of_generators hK (regularAttachedPoint_forget k) (hall _ hT) _ hext
    hforced (isWeakEquivalence_minima_of_pairs hT.fibrant h (hattach _ hT) S hbase) x

end TangleGeneral.DimensionOne
