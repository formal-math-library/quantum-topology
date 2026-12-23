import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Homotopies of generalised loops which move the base point

A generalised loop is null-homotopic relative to the boundary of the cube as soon as it is
homotopic, through maps constant on the boundary, to one which is: the path of the base point is
taken up by a collar of the cube and shrunk.
-/

open Set Topology unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace Canon

variable {N X : Type*} [Fintype N] [Nonempty N] [TopologicalSpace X] {x y : X}

/-- A point of the cube in coordinates about the centre. -/
private def centred (w : N → I) : N → ℝ :=
  fun i ↦ 2 * (w i : ℝ) - 1

/-- The cube is stretched about its centre by a factor up to two, and stops at the boundary. -/
private def stretch (t : I) (w : N → I) : N → I :=
  fun i ↦ projIcc 0 1 zero_le_one
    ((1 + min (1 + (t : ℝ)) (1 / max ‖centred w‖ (1 / 2)) * centred w i) / 2)

/-- The height in the homotopy. -/
private def level (t : I) (w : N → I) : I :=
  projIcc 0 1 zero_le_one (min (t : ℝ) (2 * (1 - ‖centred w‖)))

omit [Nonempty N] in
private theorem norm_centred_le (w : N → I) : ‖centred w‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
    abs_le.2
      ⟨by simp only [centred]; linarith [(w i).2.1], by simp only [centred]; linarith [(w i).2.2]⟩

omit [Nonempty N] in
private theorem norm_centred_eq_one {w : N → I} (hw : w ∈ Cube.boundary N) : ‖centred w‖ = 1 := by
  obtain ⟨i, hi⟩ := hw
  refine (norm_centred_le w).antisymm (le_of_eq_of_le ?_ (norm_le_pi_norm _ i))
  rcases hi with hi | hi <;> simp [centred, hi]; norm_num

omit [Nonempty N] in
private theorem stretch_eq_self (t : I) (w : N → I) (h : t = 0 ∨ ‖centred w‖ = 1) :
    stretch t w = w := by
  funext i
  have hle : min (1 + (t : ℝ)) (1 / max ‖centred w‖ (1 / 2)) = 1 := by
    rcases h with rfl | h
    · rw [Icc.coe_zero, add_zero, min_eq_left]
      rw [le_div_iff₀ (lt_max_of_lt_right one_half_pos), one_mul]
      exact max_le (norm_centred_le w) (by norm_num)
    · rw [h, max_eq_left (by norm_num), div_one, min_eq_right]
      linarith [t.2.1]
  rw [stretch, hle, one_mul, centred, show (1 + (2 * (w i : ℝ) - 1)) / 2 = w i by ring,
    projIcc_val]

private theorem stretch_mem_boundary {w : N → I} (h : 1 / 2 ≤ ‖centred w‖) :
    stretch 1 w ∈ Cube.boundary N := by
  have hpos : 0 < ‖centred w‖ := by linarith
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |centred w i|
  have him : |centred w i| = ‖centred w‖ := le_antisymm (norm_le_pi_norm (centred w) i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi)
  have hle : min (1 + ((1 : I) : ℝ)) (1 / max ‖centred w‖ (1 / 2)) = 1 / ‖centred w‖ := by
    rw [max_eq_left h, min_eq_right]
    rw [div_le_iff₀ hpos, Icc.coe_one]
    linarith
  refine ⟨i, ?_⟩
  simp only [stretch, hle]
  rcases le_or_gt 0 (centred w i) with hc | hc
  · right
    rw [abs_of_nonneg hc] at him
    rw [him, one_div, inv_mul_cancel₀ hpos.ne']
    norm_num [projIcc_right]
  · left
    rw [abs_of_neg hc] at him
    rw [show centred w i = -‖centred w‖ by linarith, one_div, mul_neg,
      inv_mul_cancel₀ hpos.ne']
    norm_num [projIcc_left]

omit [Nonempty N] in
private theorem continuous_stretch : Continuous fun p : I × (N → I) ↦ stretch p.1 p.2 := by
  refine continuous_pi fun i ↦ continuous_projIcc.comp ?_
  refine (Continuous.div_const (continuous_const.add (((continuous_const.add
    (continuous_subtype_val.comp continuous_fst)).min (continuous_const.div ?_ fun p ↦ ?_)).mul ?_))
      _)
  · unfold centred; fun_prop
  · exact (lt_max_of_lt_right one_half_pos).ne'
  · unfold centred; fun_prop

omit [Nonempty N] in
private theorem continuous_level : Continuous fun p : I × (N → I) ↦ level p.1 p.2 := by
  refine continuous_projIcc.comp ?_
  unfold centred
  fun_prop

omit [Nonempty N] in
private theorem level_eq_zero (t : I) (w : N → I) (h : t = 0 ∨ ‖centred w‖ = 1) :
    level t w = 0 := by
  refine projIcc_of_le_left _ ?_
  rcases h with rfl | h
  · simp
  · rw [h]; simp

/-- A generalised loop which becomes constant under a homotopy through maps constant on the
boundary is null-homotopic relative to the boundary. -/
theorem homotopic_const_of_moving (u : Ω^ N X x) (H : C(I × (N → I), X)) (γ : C(I, X))
    (h0 : ∀ w, H (0, w) = u w) (hb : ∀ t, ∀ w ∈ Cube.boundary N, H (t, w) = γ t)
    (h1 : ∀ w, H (1, w) = γ 1) : GenLoop.Homotopic u GenLoop.const := by
  have hγ : γ 0 = x := by
    have hw : (fun _ : N ↦ (0 : I)) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
    rw [← hb 0 _ hw, h0]
    exact u.2 _ hw
  let v : C(N → I, X) := ⟨fun w ↦ γ (level 1 w),
    γ.continuous.comp (continuous_level.comp (continuous_const.prodMk continuous_id))⟩
  let F : ContinuousMap.HomotopyRel (u : C(N → I, X)) v (Cube.boundary N) :=
    { toFun := fun p ↦ H (level p.1 p.2, stretch p.1 p.2)
      continuous_toFun := H.continuous.comp (continuous_level.prodMk continuous_stretch)
      map_zero_left := fun w ↦ by
        simp [level_eq_zero 0 w (.inl rfl), stretch_eq_self 0 w (.inl rfl), h0]
      map_one_left := fun w ↦ by
        show H (level 1 w, stretch 1 w) = γ (level 1 w)
        rcases le_total (1 / 2) ‖centred w‖ with h | h
        · exact hb _ _ (stretch_mem_boundary h)
        · rw [show level 1 w = 1 from projIcc_of_right_le _ (le_min (by simp) (by linarith)), h1]
      prop' := fun t w hw ↦ by
        have h : t = 0 ∨ ‖centred w‖ = 1 := .inr (norm_centred_eq_one hw)
        show H (level t w, stretch t w) = u w
        rw [level_eq_zero t w h, stretch_eq_self t w h, h0] }
  let G : ContinuousMap.HomotopyRel v (ContinuousMap.const _ x) (Cube.boundary N) :=
    { toFun := fun p ↦ γ (projIcc 0 1 zero_le_one ((σ p.1 : ℝ) * level 1 p.2))
      continuous_toFun := γ.continuous.comp (continuous_projIcc.comp
        ((continuous_subtype_val.comp (continuous_symm.comp continuous_fst)).mul
          (continuous_subtype_val.comp
            (continuous_level.comp (continuous_const.prodMk continuous_snd)))))
      map_zero_left := fun w ↦ by simp [v]
      map_one_left := fun w ↦ by simp [hγ]
      prop' := fun t w hw ↦ by
        simp [v, level_eq_zero 1 w (.inr (norm_centred_eq_one hw))] }
  exact ⟨F.trans G⟩

/-- A generalised loop is null-homotopic relative to the boundary when it is homotopic, through
maps constant on the boundary, to one which is. -/
theorem homotopic_const_of_homotopic_moving (u : Ω^ N X x) (v : Ω^ N X y)
    (H : ContinuousMap.Homotopy (u : C(N → I, X)) v)
    (hb : ∀ t, ∀ w ∈ Cube.boundary N, ∀ w' ∈ Cube.boundary N, H (t, w) = H (t, w'))
    (hv : GenLoop.Homotopic v GenLoop.const) : GenLoop.Homotopic u GenLoop.const := by
  obtain ⟨G⟩ := hv
  let L := H.trans G.toHomotopy
  have hw₀ : (fun _ : N ↦ (0 : I)) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  refine homotopic_const_of_moving u L.toContinuousMap
    (L.toContinuousMap.comp ⟨fun t ↦ (t, fun _ ↦ 0), by fun_prop⟩) (fun w ↦ L.apply_zero w)
    (fun t w hw ↦ ?_) fun w ↦ by simp [L]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  show L (t, w) = L (t, fun _ ↦ 0)
  simp only [L, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hb _ w hw _ hw₀
  · show G (_, w) = G (_, fun _ ↦ 0)
    rw [G.eq_fst _ hw, G.eq_fst _ hw₀]
    exact (v.2 w hw).trans (v.2 _ hw₀).symm

end Canon
