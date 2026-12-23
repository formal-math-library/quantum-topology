import Canon.TangleGeneral.Generation.Proofs.Pair.DataCentre
import Canon.TangleGeneral.Generation.Proofs.Pair.DataMoves

/-!
# Deforming the marks of pair data to the velocities

The marks of pair data are deformed linearly to the velocities: positive marks form a convex set
and the velocities are positive on themselves.

## Main definitions

* `TangleGeneral.Generation.PairData.marksTo`: the data with the blended marks.
* `TangleGeneral.Generation.markDeformation`: the deformation.

## Main results

* `TangleGeneral.Generation.PairData.marksTo_zero`, `marksTo_one`: its two ends.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

namespace PairData

variable (D : PairData kk c l) (w : Fin (l + 1) → ℝ)

/-- **The data whose marks are blended with the velocities.** -/
def marksTo : PairData kk c l :=
  D.withMark
    (fun p ↦ (1 - vertexRamp w p.2.1) • D.mark p + vertexRamp w p.2.1 • D.arc.velocity p.2 p.1)
    (by
      have hw : Continuous fun p : ℝ × ExtSimplex l ↦ vertexRamp w p.2.1 :=
        (contDiff_vertexRamp w).continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub hw).continuousOn.smul D.continuousOn_mark).add
        (hw.continuousOn.smul D.arc.continuousOn_velocity))
    fun s v hv ↦ D.mark_pos_convexCombination (vertexRamp_mem w s.1) (D.mark_pos s v hv)
      (D.velocityMarked.mark_pos s v hv)

/-- **At `0` the data are the given ones.** -/
theorem marksTo_zero : (D.marksTo fun _ ↦ 0).Agree D :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp [marksTo, withMark],
    fun _ _ _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩⟩

/-- **At `1` the data are those marked by the velocities.** -/
theorem marksTo_one : (D.marksTo fun _ ↦ 1).Agree D.velocityMarked :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ by simp [marksTo, withMark, velocityMarked],
    fun _ _ _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩⟩

variable {D}

/-- Agreeing data have agreeing blends. -/
theorem Agree.marksTo {D' : PairData kk c l} (h : D.Agree D') (w : Fin (l + 1) → ℝ) :
    (D.marksTo w).Agree (D'.marksTo w) :=
  ⟨h.I_eq, h.up_eq, h.times_eq, h.path_eq, fun s v hv ↦ by
    change (1 - vertexRamp w s.1) • D.mark (v, s) + vertexRamp w s.1 • D.arc.velocity s v =
      (1 - vertexRamp w s.1) • D'.mark (v, s) + vertexRamp w s.1 • D'.arc.velocity s v
    rw [h.mark_eq s v hv, h.velocity_eq (s := s) (v := v) hv],
    h.turn_eq⟩

variable (D)

/-- **Blending the marks commutes with maps of vertices.** -/
theorem marksTo_comap (f : Fin (m + 1) → Fin (l + 1)) :
    ((D.marksTo w).comap f).Agree ((D.comap f).marksTo (w ∘ f)) :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun s v _ ↦ by
    change (1 - vertexRamp w (ExtSimplex.pushforward f s.1)) • _ +
        vertexRamp w (ExtSimplex.pushforward f s.1) • _ =
      (1 - vertexRamp (w ∘ f) s.1) • _ + vertexRamp (w ∘ f) s.1 • _
    rw [vertexRamp_comp]
    rfl, fun _ _ _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩⟩

end PairData

variable (kk c) in
/-- **The deformation of the marks to the velocities.** -/
def markDeformation (J : Set ℝ) : PairDeformation kk c J where
  deform w D := D.marksTo w
  agree w _ _ _ h := h.marksTo w
  comap f w D _ := D.marksTo_comap w f
  slopes _ _ hD := hD

end TangleGeneral.Generation
