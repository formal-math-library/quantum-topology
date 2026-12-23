import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmallPieces
import Canon.TangleGeneral.Generation.Proofs.StepLocal.WindowMargin
import Canon.TangleGeneral.Excision.Proofs.Margins.Tower

/-!
# Locality of the members with one extremum, in every dimension

Let a cut model of members of positive dimension have stable extrema of the height and let its
members be determined by their times.  A member thin over its half window has pieces with one
extremum over small boxes, so some trimming of it is in the last stage of the tower over the
families with one extremum.  So if, thin members being trimmable, the families move, fixed over
the boundary, to trimmable members, as by thinning, the families with one extremum include
locally in all.

## Main results

* `TangleGeneral.Higher.hasMargin_lastStage_oneExtremumSub`.
* `TangleGeneral.Higher.isLocal_oneExtremumSub_ι`: the locality, from thinning motions.
-/

open CategoryTheory Simplicial Opposite Set
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (IsLocal)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {n k : ℕ} [NeZero n] {M : CutModel n (k + 1)} {ε : ℝ}

/-- The last stage over the families with one extremum has margins. -/
theorem hasMargin_lastStage_oneExtremumSub (hM : M.HasStableExtrema) (hε : ε = 1 ∨ ε = -1) :
    M.trimming.HasMargin (lastStage (M.oneExtremumSub ε)) :=
  hasMargin_stageTower (hM.hasWindowMargin_smallBase hε)

/-- **Locality of one extremum.** When, thin members being trimmable, each family whose boundary is
robust moves, fixed over the boundary, to trimmable members, as by thinning, the families with one
extremum include locally in all families. -/
theorem isLocal_oneExtremumSub_ι (hM : M.HasStableExtrema) (hε : ε = 1 ∨ ε = -1)
    (hinj : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
      M.IsFamily v → ∀ s, InjOn Prod.snd ((M.base (v s)).part 0))
    (hKan : ∀ K, SSet.KanComplex (M.diagram.obj K))
    (hmove : (∀ {d : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌),
        IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) →
          M.trimming.IsTrimmable (lastStage (M.oneExtremumSub ε)) v) →
      ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (M.diagram.obj K) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (M.trimming.robustUnion (lastStage (M.oneExtremumSub ε))).Mem
          ((M.diagram.obj K).map α.op x)) →
      ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a, I × Canon.TopologicalSimplex l) →
          (M.diagram.obj K) _⦋a⦌,
        (∀ {a b : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
          (w : C(Canon.TopologicalSimplex b, I × Canon.TopologicalSimplex l)),
          (M.trimming.pullbacks K).pull u (Φ w) = Φ (w.comp u)) ∧
        (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (M.trimming.pullbacks K).pull u x) ∧
        (∀ s : Canon.TopologicalSimplex l, M.trimming.IsTrimmable (lastStage (M.oneExtremumSub ε))
          (Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), s)))) ∧
        ∀ (t : I) (s : Canon.TopologicalSimplex l), (∃ i, s.1 i = 0) →
          Φ (ContinuousMap.const (Canon.TopologicalSimplex 0) (t, s)) =
            (M.trimming.pullbacks K).pull
              (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x) :
    IsLocal (M.oneExtremumSub ε).ι :=
  isLocal_ι_of_motions (M.isHereditary_oneExtremumSub ε)
    (hasMargin_lastStage_oneExtremumSub hM hε) hKan
    (hmove fun v hv ↦ hM.isTrimmable_oneExtremumSub_of_isThinWindow hinj ε v hv)

end TangleGeneral.Higher
