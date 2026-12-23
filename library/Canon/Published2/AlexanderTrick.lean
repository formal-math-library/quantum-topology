import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Surface.MappingClassGroup

/-!
# The Alexander isotopy

A homeomorphism `f` of the closed unit disc that fixes every point of the unit sphere is joined to
the identity by an explicit isotopy through such homeomorphisms: at time `t` it performs `f` on
the disc of radius `t` and rests outside it.

## Main definitions

* `Published2.AlexanderTrick.isotopy f t`: the stage at time `t` of this isotopy.
-/

open Metric

namespace Published2.AlexanderTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the disc of radius `t` is `t` times a point of the unit disc. -/
private theorem inv_smul_mem {t : unitInterval} {x : E} (h : ‖x‖ ≤ t) :
    (t : ℝ)⁻¹ • x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
  exact inv_mul_le_one_of_le₀ h t.2.1

/-- A multiple by a number of the unit interval of a point of the unit disc lies in the disc. -/
private theorem smul_mem (t : unitInterval) (x : closedBall (0 : E) 1) :
    (t : ℝ) • (x : E) ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
  exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)

/-- The self-map of the closed unit disc that is `x ↦ t • k (t⁻¹ • x)` on the disc of radius `t`
and the identity outside it. -/
noncomputable def rescale (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (t : unitInterval)
    (x : closedBall (0 : E) 1) : closedBall (0 : E) 1 :=
  if h : ‖(x : E)‖ ≤ t then ⟨(t : ℝ) • (k ⟨(t : ℝ)⁻¹ • (x : E), inv_smul_mem h⟩ : E), smul_mem t _⟩
  else x

/-- For a map that fixes the unit sphere, `rescale` is given by the Alexander family. -/
private theorem coe_rescale {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (t : unitInterval)
    (x : closedBall (0 : E) 1) :
    (rescale k t x : E) = _root_.AlexanderTrick.family k ((t : ℝ), (x : E)) := by
  unfold rescale
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · have hf : _root_.AlexanderTrick.family k ((t : ℝ), (x : E)) = x := by
      rw [h0, _root_.AlexanderTrick.family_zero]
    rw [hf]
    split_ifs with h
    · exact (congrArg (· • _) h0).trans
        ((zero_smul ℝ _).trans (norm_le_zero_iff.1 (h.trans h0.le)).symm)
    · rfl
  · rw [_root_.AlexanderTrick.family_of_ne_zero k h0]
    split_ifs with h
    · rw [_root_.AlexanderTrick.ext_of_norm_le k (mem_closedBall_zero_iff.1 (inv_smul_mem h))]
    · have h1 : 1 ≤ ‖(t : ℝ)⁻¹ • (x : E)‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        exact (one_le_inv_mul₀ (lt_of_le_of_ne t.2.1 h0.symm)).2 (not_le.1 h).le
      rw [_root_.AlexanderTrick.ext_of_one_le hk h1, smul_inv_smul₀ h0]

/-- A rescaled continuous map that fixes the unit sphere is continuous, in the time and the point
together. -/
private theorem continuous_rescale {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (hc : Continuous k) :
    Continuous fun p : unitInterval × closedBall (0 : E) 1 => rescale k p.1 p.2 := by
  have h : Continuous fun p : unitInterval × closedBall (0 : E) 1 =>
      _root_.AlexanderTrick.family k ((p.1 : ℝ), (p.2 : E)) :=
    (_root_.AlexanderTrick.continuous_family hc).comp (by fun_prop)
  exact continuous_induced_rng.2 (h.congr fun p => (coe_rescale hk p.1 p.2).symm)

/-- Rescaling two maps that are inverse to each other and fix the unit sphere gives maps that are
inverse to each other. -/
private theorem rescale_rescale {k l : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (hl : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → l x = x) (h : ∀ x, k (l x) = x)
    (t : unitInterval) (x : closedBall (0 : E) 1) : rescale k t (rescale l t x) = x := by
  refine Subtype.ext ?_
  have hkl : k ∘ l = id := funext h
  rw [coe_rescale hk, coe_rescale hl, _root_.AlexanderTrick.family_comp hk hl, hkl]
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · rw [h0, _root_.AlexanderTrick.family_zero]
  · rw [_root_.AlexanderTrick.family_of_ne_zero _ h0, _root_.AlexanderTrick.ext_id,
      smul_inv_smul₀ h0]

/-- The **Alexander isotopy** of a homeomorphism `f` of the closed unit disc that fixes every point
of the unit sphere.  Its stage at time `t` is again such a homeomorphism: it is
`x ↦ t • f (t⁻¹ • x)` on the disc of radius `t` and the identity outside that disc.

See more: fnop-foundations-four-manifolds p.28
Convention: stated for the closed unit disc of any real normed space; the source's disc is that of a Euclidean space of finite dimension. -/
noncomputable def isotopy (f : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1})
    (t : unitInterval) : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} :=
  ⟨{ toFun := rescale f.1 t
     invFun := rescale f⁻¹.1 t
     left_inv := rescale_rescale f⁻¹.2 f.2 f.1.symm_apply_apply t
     right_inv := rescale_rescale f.2 f⁻¹.2 f.1.apply_symm_apply t
     continuous_toFun := (continuous_rescale f.2 f.1.continuous).comp (.prodMk_right t)
     continuous_invFun := (continuous_rescale f⁻¹.2 f⁻¹.1.continuous).comp (.prodMk_right t) },
   fun x hx => Subtype.ext <| (coe_rescale f.2 t x).trans
     (_root_.AlexanderTrick.family_of_norm_eq_one f.2 t.2.1 t.2.2 hx)⟩

/-- The isotopy in one formula: it displaces `x` by `t • d (t⁻¹ • x)`, where `d` is the displacement
of `f`, extended by zero outside the disc. -/
theorem coe_isotopy_apply (f : Homeomorph.fixing {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1})
    (t : unitInterval) (x : closedBall (0 : E) 1) :
    ((isotopy f t).1 x : E) = _root_.AlexanderTrick.family f.1 ((t : ℝ), (x : E)) :=
  coe_rescale f.2 t x

end Published2.AlexanderTrick
