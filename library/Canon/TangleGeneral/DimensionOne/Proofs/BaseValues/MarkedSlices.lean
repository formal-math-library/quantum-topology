import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.Slices.Proofs.Slice
import Canon.TangleGeneral.Smoothing.Proofs.Forget

/-!
# Labelled slices with times as marked curves without horizontal points

The intervals in one direction form contractible spaces, so products of labelled configurations
with any intervals of the last time are, like those with the interval of the framed point, levelwise
the curves without horizontal points.  These take the zero mark, and marks are contractible.  So
restriction of maps constant on the empty tangles to the labelled slices with times is a weak
equivalence.

## Main definitions

* `TangleGeneral.DimensionOne.markedSlices`: labelled slices with times, with the zero mark.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_markedSlices_app`: a levelwise weak equivalence.
* `TangleGeneral.DimensionOne.isWeakEquivalence_constFibreMap`: restriction along levelwise weak
  equivalences under one base, on maps constant at an object.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherBord HigherTangle
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (Marked regularCurves regularCurves_eq_preimage)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- Products with any intervals of time are a levelwise weak equivalence. -/
theorem isWeakEquivalence_suspTimed_app (K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((suspTimed k 0).app K) := by
  refine (isWeakEquivalence_withPointTime (Slices.labelPlane 0 k 0) K).of_comp_left ?_
  rw [← NatTrans.comp_app, withPointTime_suspTimed]
  exact Slices.isWeakEquivalence_toRegular_app 0 k 0 K

variable (k) in
/-- The curves without critical points, with the zero mark. -/
def regularMark : (Slices.regularSub 0 k 0).toDiagram ⟶ (regularCurves k).toDiagram :=
  Sub.lift ((Slices.regularSub 0 k 0).ι ≫ Marked.zeroMark k) (regularCurves k) fun z ↦ by
    rw [regularCurves_eq_preimage]
    exact z.2

/-- Taking the zero mark is a levelwise weak equivalence. -/
theorem isWeakEquivalence_regularMark_app (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((regularMark k).app K) := by
  have h : ∀ (S : Sub (Marked k)),
      S = Sub.preimage (Marked.forget k) (Slices.regularSub 0 k 0) →
        ∀ (f : S.toDiagram ⟶ (Slices.regularSub 0 k 0).toDiagram),
          f ≫ (Slices.regularSub 0 k 0).ι = S.ι ≫ Marked.forget k →
            HigherCat.IsWeakEquivalence (f.app K) := by
    rintro S rfl f hf
    obtain rfl : f = Marked.forgetOn _ := (cancel_mono (Slices.regularSub 0 k 0).ι).1 hf
    exact Marked.isWeakEquivalence_forgetOn _ K
  let back : (regularCurves k).toDiagram ⟶ (Slices.regularSub 0 k 0).toDiagram :=
    Sub.lift ((regularCurves k).ι ≫ Marked.forget k) _ fun z ↦ by
      change (Sub.preimage (Marked.forget k) (Slices.regularSub 0 k 0)).Mem z.1
      rw [← regularCurves_eq_preimage]
      exact z.2
  have hb := h _ (regularCurves_eq_preimage k) back (Sub.lift_ι _ _ _)
  refine hb.of_comp_right ?_
  rw [← NatTrans.comp_app, show regularMark k ≫ back = 𝟙 _ from rfl, NatTrans.id_app]
  exact HigherCat.isWeakEquivalence_id _

variable (k) in
/-- **Labelled slices with times, as marked curves without horizontal points.** -/
def markedSlices : timedLabelled (Slices.labelPlane 0 k 0) ⟶ (regularCurves k).toDiagram :=
  suspTimed k 0 ≫ regularMark k

/-- **Labelled slices with times are levelwise the marked curves without horizontal points.** -/
theorem isWeakEquivalence_markedSlices_app (K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((markedSlices k).app K) :=
  (isWeakEquivalence_suspTimed_app K).comp (isWeakEquivalence_regularMark_app K)

/-- **Restriction along a levelwise weak equivalence under one base** is a weak equivalence on
the maps constant at an object on the base. -/
theorem isWeakEquivalence_constFibreMap {N : ℕ} {C : HigherCat.NUpleSimplicialSpace.{0} N}
    (hS : HigherCat.IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    {A₀ A B : Local.Diagram N} {g : A₀ ⟶ A} {g' : A₀ ⟶ B} [Mono g] [Mono g'] {f : B ⟶ A}
    (w : g' ≫ f = 𝟙 A₀ ≫ g) (hf : ∀ d, HigherCat.IsWeakEquivalence (f.app d)) (x : C.Obj) :
    Canon.IsWeakEquivalence (constFibreMap (𝟙 A₀) f w x) := by
  have hT := Local.isTarget_replacement hS hK
  have := Canon.mapSpace.fibration_precomp g hT.fibrant
  have := Canon.mapSpace.fibration_precomp g' hT.fibrant
  have := Canon.mapSpace.kanComplex (X := A) hT.fibrant
  have := Canon.mapSpace.kanComplex (X := B) hT.fibrant
  have := Canon.mapSpace.kanComplex (X := A₀) hT.fibrant
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  have h := Canon.IsWeakEquivalence.pullback_map
    (f := mapSpace.precomp g (Canon.InjectiveReplacement.obj C))
    (g := Pointed.constPoint A₀ C x)
    (f' := mapSpace.precomp g' (Canon.InjectiveReplacement.obj C))
    (g' := Pointed.constPoint A₀ C x)
    (a := mapSpace.precomp f (Canon.InjectiveReplacement.obj C)) (b := 𝟙 _) (c := 𝟙 _)
    (by rw [Category.comp_id, ← Canon.mapSpace.precomp_comp, w, Category.id_comp])
    (by simp)
    (Local.isLocal_of_levelwise (fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hf d))
      _ hT) (.of_isIso _) (.of_isIso _)
  convert h using 1
  refine pullback.hom_ext ?_ ?_ <;>
    simp [constFibreMap, pullback.map, pullback.lift_fst, pullback.lift_snd]

end TangleGeneral.DimensionOne
