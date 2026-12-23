/-
The rescaling of a section which is carried to a flat curve of vacua never vanishes.
-/
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# The rescaling in Laszlo's theorem never vanishes

A horizontal curve of the WZW connection of the projectivised vacua consists of non-zero vectors.
Hence the scalars by which a section is multiplied in `CarriesToWZWFlatSection` are non-zero at
every time, and a section which is carried to a flat section is itself nowhere zero along paths.

## Main results

* `FarTopology.ConformalBlocks.scaling_ne_zero`: the scalars have no zero.
* `FarTopology.ConformalBlocks.exists_ne_zero_scaling`: the rescaling can be read with values in
  the non-zero scalars.
* `FarTopology.ConformalBlocks.not_carriesToWZWFlatSection`: a section with a zero on a path is
  not carried to a flat section.
-/

noncomputable section

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

namespace FarTopology.ConformalBlocks

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}
  {s : ∀ h hh, Q.verlindeFibre k h hh}

/-- A horizontal curve which is a multiple of another curve is a non-zero multiple at each time. -/
theorem scaling_ne_zero {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    {a : ℝ → ℂ} {Φ : ℝ → Module.Dual ℂ (vacuumModule hN k)}
    (h : IsWZWHorizontal hN k c fun t => a t • Φ t) (t : ℝ) : a t ≠ 0 :=
  left_ne_zero_of_smul (h.1 t).2

/-- A section carried to a flat section is so by scalars none of which is zero. -/
theorem exists_ne_zero_scaling (h : Q.CarriesToWZWFlatSection hN k e s)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) :
    ∃ a : ℝ → ℂ, (∀ t, a t ≠ 0) ∧ IsWZWHorizontal hN k (fun t => mirrorMarking (c t))
      fun t => a t • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t))) :=
  let ⟨a, ha⟩ := h c hc
  ⟨a, scaling_ne_zero ha, ha⟩

/-- A section which vanishes at a point of a path is not carried to a flat section. -/
theorem not_carriesToWZWFlatSection {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {t : ℝ} (hs : s (c t) (hc.1 t) = 0) :
    ¬ Q.CarriesToWZWFlatSection hN k e s := fun h => by
  obtain ⟨a, ha⟩ := h c hc
  exact (ha.1 t).2 (by simp [hs])

end FarTopology.ConformalBlocks

end
