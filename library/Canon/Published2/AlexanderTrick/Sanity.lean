import Canon.Lemmas.Braid.Homological.Winding
import Canon.Published2.AlexanderTrick
import Canon.Lemmas.Links2.AlexanderTrick.Twist
import Canon.Topology.IsotopyClasses
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CompactOpen

/-!
# Tests of the Alexander isotopy
-/

namespace Published2.AlexanderTrick.Sanity

open Metric

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f g : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1})

/-- The isotopy performs a small copy of `f`: at time `t` it moves `t • x` to `t • f x`. -/
theorem isotopy_smul (t : unitInterval) {x y : closedBall (0 : E) 1}
    (h : (y : E) = (t : ℝ) • (x : E)) : ((isotopy f t).1 y : E) = (t : ℝ) • (f.1 x : E) := by
  rw [coe_isotopy_apply, h]
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · rw [h0, _root_.AlexanderTrick.family_zero, zero_smul, zero_smul]
  · rw [_root_.AlexanderTrick.family_of_ne_zero _ h0, inv_smul_smul₀ h0,
      _root_.AlexanderTrick.ext_of_norm_le _ (mem_closedBall_zero_iff.1 x.2)]

/-- At time `t` the isotopy rests outside the disc of radius `t`. -/
theorem isotopy_apply_of_le {t : unitInterval} {x : closedBall (0 : E) 1} (h : t ≤ ‖(x : E)‖) :
    (isotopy f t).1 x = x := by
  refine Subtype.ext ?_
  rw [coe_isotopy_apply]
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · rw [h0, _root_.AlexanderTrick.family_zero]
  · have h1 : 1 ≤ ‖(t : ℝ)⁻¹ • (x : E)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
      exact (one_le_inv_mul₀ (lt_of_le_of_ne t.2.1 h0.symm)).2 h
    rw [_root_.AlexanderTrick.family_of_ne_zero _ h0, _root_.AlexanderTrick.ext_of_one_le f.2 h1,
      smul_inv_smul₀ h0]

/-- The isotopy starts at the identity. -/
theorem isotopy_zero : isotopy f 0 = 1 :=
  Subtype.ext <| Homeomorph.ext fun _ => isotopy_apply_of_le f (norm_nonneg _)

/-- The isotopy ends at `f`. -/
theorem isotopy_one : isotopy f 1 = f :=
  Subtype.ext <| Homeomorph.ext fun x => Subtype.ext <| by
    rw [isotopy_smul f 1 (x := x) (one_smul ℝ _).symm]
    exact one_smul ℝ _

/-- The isotopy is continuous in the time and the point together. -/
theorem continuous_isotopy :
    Continuous fun p : unitInterval × closedBall (0 : E) 1 => (isotopy f p.1).1 p.2 := by
  have h : Continuous fun p : unitInterval × closedBall (0 : E) 1 =>
      _root_.AlexanderTrick.family f.1 ((p.1 : ℝ), (p.2 : E)) :=
    (_root_.AlexanderTrick.continuous_family f.1.continuous).comp (by fun_prop)
  exact continuous_induced_rng.2 (h.congr fun p => (coe_isotopy_apply f p.1 p.2).symm)

/-- Every stage is multiplicative in `f`. -/
theorem isotopy_mul (t : unitInterval) : isotopy (f * g) t = isotopy f t * isotopy g t :=
  Subtype.ext <| Homeomorph.ext fun x => Subtype.ext <| by
    change _ = ((isotopy f t).1 ((isotopy g t).1 x) : E)
    rw [coe_isotopy_apply, coe_isotopy_apply, coe_isotopy_apply,
      _root_.AlexanderTrick.family_comp f.2 g.2]
    rfl

/-- The Alexander trick: every homeomorphism of the disc that fixes the sphere pointwise is
isotopic to the identity through such homeomorphisms. -/
theorem isotopicThrough_one :
    Homeomorph.IsotopicThrough (Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1})
      1 f.1 :=
  Homeomorph.isotopicThrough_iff.2 ⟨⟨_, continuous_isotopy f⟩,
    fun x => congrArg (fun h => h.1 x) (isotopy_zero f),
    fun x => congrArg (fun h => h.1 x) (isotopy_one f),
    fun t => ⟨_, (isotopy f t).2, fun _ => rfl⟩⟩

/-- The group of homeomorphisms of the disc that fix the sphere carries the compact-open
topology. -/
local instance [ProperSpace E] :
    TopologicalSpace (Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1}) :=
  .induced (fun f => (f.1 : C(closedBall (0 : E) 1, closedBall (0 : E) 1))) inferInstance

/-- On the disc of a Euclidean space the isotopy contracts the whole group of homeomorphisms that
fix the sphere: it is continuous in the homeomorphism and the time together. -/
theorem continuous_contraction [ProperSpace E] :
    Continuous fun p : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} ×
      unitInterval => isotopy p.1 p.2 := by
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hi : Continuous fun f : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} =>
      (f.1 : C(closedBall (0 : E) 1, closedBall (0 : E) 1)) := continuous_induced_dom
  have hK : Continuous fun q : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} ×
      closedBall (0 : E) 1 => q.1.1 q.2 := (hi.comp continuous_fst).eval continuous_snd
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  refine continuous_induced_rng.2 ?_
  refine ((_root_.AlexanderTrick.continuous_family_param hK).comp
    (f := fun q : (Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} ×
      unitInterval) × closedBall (0 : E) 1 => (q.1.1, (q.1.2 : ℝ), (q.2 : E)))
    (by fun_prop)).congr fun q => ?_
  exact (coe_isotopy_apply q.1.1 q.1.2 q.2).symm

end General

section Twist

open Complex

/-- Half way through the isotopy the twist is performed at half its size: the point `1 / 4` moves to
`i / 4`. -/
theorem isotopy_twist_quarter {t : unitInterval} (ht : (t : ℝ) = 1 / 2) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = 1 / 4) : ((isotopy twist t).1 z : ℂ) = I / 4 := by
  rw [isotopy_smul twist t (x := ⟨1 / 2, by norm_num⟩) (by rw [hz, ht]; norm_num), twist_half rfl, ht,
    real_smul]
  push_cast
  ring

/-- At the time `1 / 4` the isotopy leaves the point `1 / 2` at rest. -/
theorem isotopy_twist_half {t : unitInterval} (ht : (t : ℝ) = 1 / 4) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = 1 / 2) : (isotopy twist t).1 z = z :=
  isotopy_apply_of_le twist (by rw [hz, ht]; norm_num)

/-- The twist itself, the end of the isotopy, moves the point `1 / 2`. -/
theorem isotopy_twist_one {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 1 / 2) :
    (isotopy twist 1).1 z ≠ z := by
  rw [isotopy_one]
  intro h
  have h1 : (I / 2 : ℂ) = 1 / 2 := (twist_half hz).symm.trans ((congrArg Subtype.val h).trans hz)
  simpa using congrArg im h1

end Twist

end Published2.AlexanderTrick.Sanity
