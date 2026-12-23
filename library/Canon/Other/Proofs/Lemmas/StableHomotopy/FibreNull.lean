import Canon.Other.Proofs.StableHomotopy.HomotopyFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass
import Mathlib.Topology.Algebra.Algebra

/-!
# Homotopy fibres with trivial stable homotopy

The homotopy fibre of an identity map is stably trivial: its paths can be shrunk to their source.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval
open CategoryTheory

/-- The homotopy fibre of an identity map is stably trivial. -/
theorem subsingleton_stableHomotopy_fibre_id (E : Spectrum) (k : ℤ) :
    Subsingleton ((homotopyFibre (𝟙 E)).StableHomotopyGroup k) := by
  refine subsingleton_stableHomotopyGroup fun a => ⟨0, ?_⟩
  change GenLoop.Homotopic a.loop GenLoop.const
  obtain ⟨n, m, h, f⟩ := a
  let g : (Fin m → I) → FibreSpace (𝟙 E) n := fun y => f y
  have hg : Continuous g := f.1.continuous
  have hp : Continuous fun y => (g y).1.2 :=
    (continuous_snd.comp continuous_subtype_val).comp hg
  let F : I × (Fin m → I) → FibreSpace (𝟙 E) n := fun q =>
    ⟨((g q.2).1.2 (unitInterval.symm q.1),
      ⟨fun s => (g q.2).1.2 (unitInterval.symm q.1 * s),
        (map_continuous _).comp (continuous_const.mul continuous_id)⟩),
      by
        refine ⟨?_, ?_⟩
        · exact (congrArg (g q.2).1.2 (mul_zero _)).trans (g q.2).2.1
        · exact congrArg (g q.2).1.2 (mul_one _)⟩
  have hF : Continuous F := by
    refine (Continuous.prodMk ?_ ?_).subtype_mk _
    · exact (hp.comp continuous_snd).eval (unitInterval.continuous_symm.comp continuous_fst)
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (hp.comp (continuous_snd.comp continuous_fst)).eval
        ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).mul continuous_snd)
  refine ⟨⟨⟨⟨F, hF⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change (g y).1.2 (unitInterval.symm 0) = (g y).1.1
      rw [unitInterval.symm_zero]
      exact (g y).2.2
    · change (g y).1.2 (unitInterval.symm 0 * s) = (g y).1.2 s
      rw [unitInterval.symm_zero, one_mul]
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change (g y).1.2 (unitInterval.symm 1) = E.base n
      rw [unitInterval.symm_one]
      exact (g y).2.1
    · change (g y).1.2 (unitInterval.symm 1 * s) = E.base n
      rw [unitInterval.symm_one, zero_mul]
      exact (g y).2.1
  · have hb : g y = (homotopyFibre (𝟙 E)).base n := f.2 y hy
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change (g y).1.2 (unitInterval.symm t) = (g y).1.1
      rw [hb]; rfl
    · change (g y).1.2 (unitInterval.symm t * s) = (g y).1.2 s
      rw [hb]; rfl

end Spectrum

end StableHomotopy

end Canon

end
