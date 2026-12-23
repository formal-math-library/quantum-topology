import Canon.TangleGeneral.Excision.Proofs.Margins.Tower
import Canon.TangleGeneral.Excision.Proofs.Top
import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmallPieces
import Canon.TangleGeneral.Generation.Proofs.StepLocal.WindowMargin

/-!
# Members with one extremum are local

In a cut model with stable extrema whose members are determined by their times, the families each
member of which has one extremum of a given sign include locally in all families: small boxes see
one extremum of each sign, and whether a member in a box has one is stable in parameters.

## Main results

* `TangleGeneral.Excision.CutModel.HasStableExtrema.isLocal_oneExtremumSub_ι`.
-/

open Set
open TangleGeneral.Local (IsLocal)

noncomputable section

namespace TangleGeneral.Excision.CutModel.HasStableExtrema

variable {k : ℕ} {M : CutModel 1 (k + 1)}

/-- **Locality of one extremum.** With stable extrema and members determined by their times the
families with one extremum in each member include locally in all families. -/
theorem isLocal_oneExtremumSub_ι (hM : M.HasStableExtrema)
    (hinj : ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K},
      M.IsFamily v → ∀ s, InjOn Prod.snd ((M.base (v s)).part 0))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsLocal (M.oneExtremumSub ε).ι :=
  isLocal_ι_of_isTrimmable (M.isHereditary_oneExtremumSub ε)
    (hasMargin_stageTower (hM.hasWindowMargin_smallBase hε))
    (hM.isTrimmable_oneExtremumSub hinj ε)

end TangleGeneral.Excision.CutModel.HasStableExtrema
