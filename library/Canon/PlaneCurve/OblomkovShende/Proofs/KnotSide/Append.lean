/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneBraid
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.RootSystem
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.Braid.GammaGroup.Shift

/-!
# Root systems with roots at different points

Two groups of points which a line separates at every time have the braid of the two braids side by
side.  When the roots of two systems start at different points, a translation of one group along a
direction of no difference separates them, so the braid of the joint system is that of the two
systems side by side.

## Main definitions

* `SkeinStructure.PlaneCurve.RootSystem.append`: two systems as one.

## Main results

* `SkeinStructure.PlaneCurve.HasPlaneBraid.append`: two separated loops of points.
* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.append`: the braid of the joint system.
-/

open scoped ContDiff Topology
open Filter

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid Homfly.AnnulusLoop

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {ρ' : Equiv.Perm (Fin m)} {Z : Fin n → ℝ → ℂ}
  {Z' : Fin m → ℝ → ℂ}

/-- Two groups of points which never meet form a loop of points. -/
theorem IsPlaneLoop.append (h : IsPlaneLoop ρ Z) (h' : IsPlaneLoop ρ' Z')
    (hne : ∀ θ a c, Z a θ ≠ Z' c θ) : IsPlaneLoop (sideEquiv ρ ρ') (Fin.append Z Z') where
  contDiff k := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa using h.contDiff a
    · simpa using h'.contDiff c
  injective θ k l := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro e
    · rw [h.injective θ a a' e]
    · exact absurd e (hne θ a c')
    · exact absurd e.symm (hne θ a' c)
    · rw [h'.injective θ c c' e]
  shift k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideEquiv_castAdd, sideEquiv_natAdd, h.shift, h'.shift]

/-- Homotopies of two loops give a homotopy of the loops side by side. -/
theorem confHomotopic_side {r z r₁ z₁ : Fin n → ℝ → ℝ} {r' z' r₁' z₁' : Fin m → ℝ → ℝ}
    (h : ConfHomotopic ρ r z r₁ z₁) (h' : ConfHomotopic ρ' r' z' r₁' z₁') :
    ConfHomotopic (sideEquiv ρ ρ') (sideR r r') (sideZ z z') (sideR r₁ r₁') (sideZ z₁ z₁') := by
  obtain ⟨R, T, hR, hT, hl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨R', T', hR', hT', hl', rfl, rfl, rfl, rfl⟩ := h'
  let c : ℝ → ℝ := fun u => Real.smoothTransition u
  have hc : ∀ u, c u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun u => sideR (R (c u)) (R' (c u)), fun u => sideZ (T (c u)) (T' (c u)),
    fun k => ?_, fun k => ?_, fun u _ => isConfLoop_side (hl _ (hc u)) (hl' _ (hc u)),
    by simp [c], by simp [c], by simp [c, Real.smoothTransition.one_of_one_le le_rfl],
    by simp [c, Real.smoothTransition.one_of_one_le le_rfl]⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp only [sideR, Fin.append_left]
      exact (contDiff_const.mul ((hR a).comp hd)).add contDiff_const
    · simp only [sideR, Fin.append_right]
      exact ((hR' a).comp hd).div (((hR' a).comp hd).add contDiff_const) fun p => by
        have := (hl' _ (hc p.1)).pos a p.2
        exact ne_of_gt (show 0 < R' (c p.1) a p.2 + 2 by linarith)
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simpa only [sideZ, Fin.append_left, Function.comp_def] using (hT a).comp hd
    · simpa only [sideZ, Fin.append_right, Function.comp_def] using (hT' a).comp hd

/-- A separated pair of loops is drawn as the two loops side by side. -/
theorem confHomotopic_side_of_im_lt (h : IsPlaneLoop ρ Z) (h' : IsPlaneLoop ρ' Z')
    (hsep : ∀ θ a c, (Z' c θ).im < (Z a θ).im) :
    ConfHomotopic (sideEquiv ρ ρ') (pageRadius (Fin.append Z Z')) (pageHeight (Fin.append Z Z'))
      (sideR (pageRadius Z) (pageRadius Z')) (sideZ (pageHeight Z) (pageHeight Z')) := by
  have hA := (h.append h' fun θ a c e => (hsep θ a c).ne' (congrArg Complex.im e)).isConfLoop
  have hB := isConfLoop_side h.isConfLoop h'.isConfLoop
  refine ConfHomotopic.of_pattern hA hB.contDiff_r hB.contDiff_z hB.pos hB.shift_r hB.shift_z
    fun θ k l => ?_
  refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
    refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hkl <;>
    simp only [pageRadius, pageHeight, sideR, sideZ, Fin.append_left, Fin.append_right]
  · rcases lt_trichotomy (Real.exp (Z a θ).im) (Real.exp (Z a' θ).im) with hr | hr | hr
    · exact Or.inl (by nlinarith)
    · refine Or.inr (mul_self_pos.2 (sub_ne_zero.2 fun hz => hkl ?_))
      rw [h.injective θ a a' (Complex.ext hz (Real.exp_injective hr))]
    · exact Or.inl (by nlinarith)
  · left
    have hlt := side_radius_lt h.isConfLoop h'.isConfLoop a c' θ
    simp only [sideR, pageRadius, Fin.append_left, Fin.append_right] at hlt
    exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (hsep θ a c'))) (sub_pos.2 hlt)
  · left
    have hlt := side_radius_lt h.isConfLoop h'.isConfLoop a' c θ
    simp only [sideR, pageRadius, Fin.append_left, Fin.append_right] at hlt
    exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 (hsep θ a' c))) (sub_neg.2 hlt)
  · rcases lt_trichotomy (Real.exp (Z' c θ).im) (Real.exp (Z' c' θ).im) with hr | hr | hr
    · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 hr)
        (sub_neg.2 (inner_lt_inner (Real.exp_pos _) hr)))
    · refine Or.inr (mul_self_pos.2 (sub_ne_zero.2 fun hz => hkl ?_))
      rw [h'.injective θ c c' (Complex.ext hz (Real.exp_injective hr))]
    · exact Or.inl (mul_pos (sub_pos.2 hr) (sub_pos.2 (inner_lt_inner (Real.exp_pos _) hr)))

variable {β : BraidGroup n} {β' : BraidGroup m}

/-- **Two groups of points separated by a horizontal line have the braids side by side**, the
upper group on the first strands. -/
theorem HasPlaneBraid.append (hZ : IsPlaneLoop ρ Z) (hZ' : IsPlaneLoop ρ' Z')
    (hsep : ∀ θ a c, (Z' c θ).im < (Z a θ).im) (h : HasPlaneBraid ρ Z β)
    (h' : HasPlaneBraid ρ' Z' β') :
    HasPlaneBraid (sideEquiv ρ ρ') (Fin.append Z Z')
      (BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega) β *
        BraidGroup.shiftHom n (le_refl (n + m)) β') := by
  obtain ⟨e, u, hu, hperm, hh⟩ := h.exists_confHomotopic_strandPos
  obtain ⟨e', v, hv, hperm', hh'⟩ := h'.exists_confHomotopic_strandPos
  have hsymm : ∀ a, (sideEquiv e e').symm (Fin.castAdd m a) = Fin.castAdd m (e.symm a) :=
    fun a => by rw [Equiv.symm_apply_eq, sideEquiv_castAdd, Equiv.apply_symm_apply]
  have hsymm' : ∀ a, (sideEquiv e e').symm (Fin.natAdd n a) = Fin.natAdd n (e'.symm a) :=
    fun a => by rw [Equiv.symm_apply_eq, sideEquiv_natAdd, Equiv.apply_symm_apply]
  refine HasPlaneBraid.of_relabel (σ := sideEquiv (strandPerm u) (strandPerm v))
    (sideEquiv e e') ?_ ?_
  · ext k : 1
    rw [← hperm, ← hperm']
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [Equiv.trans_apply, hsymm, hsymm', sideEquiv_castAdd, sideEquiv_natAdd]
  have hrel : (fun k => Fin.append Z Z' ((sideEquiv e e').symm k)) =
      Fin.append (fun a => Z (e.symm a)) fun c => Z' (e'.symm c) := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;> simp [hsymm, hsymm']
  rw [hrel]
  have hπ := Real.pi_pos
  obtain ⟨r₁, z₁, h₁, -, hr₁, -, hi₁⟩ := exists_delayed_loop (F := Set.univ) (by simp) u
    (le_refl (0 : ℝ)) hπ (by linarith)
  obtain ⟨r₂, z₂, h₂, -, hr₂, hi₂, -⟩ := exists_delayed_loop (F := Set.univ) (by simp) v
    hπ.le (show Real.pi < 2 * Real.pi by linarith) le_rfl
  have hA := confHomotopic_of_readsOn (ClosedBraid.isConfLoop_strandPos u) h₁
    (ClosedBraid.readsOn_strandPos u) (ReadsOn.extend_right hr₁ (by linarith) hi₁)
  have hB := confHomotopic_of_readsOn (ClosedBraid.isConfLoop_strandPos v) h₂
    (ClosedBraid.readsOn_strandPos v) (ReadsOn.extend_left hπ.le hi₂ hr₂)
  refine ⟨sideEquiv (Equiv.refl _) (Equiv.refl _),
    u.map (shiftLetter 0 (show 0 + n ≤ n + m by omega)) ++
      v.map (shiftLetter n (le_refl (n + m))), _, _,
    (confHomotopic_side_of_im_lt ?_ ?_ fun θ a c => hsep θ _ _).trans
      (confHomotopic_side (hh.trans hA) (hh'.trans hB)), ?_, ?_⟩
  · exact ⟨fun a => hZ.contDiff _, fun θ a b h => e.symm.injective (hZ.injective θ _ _ h),
      fun a θ => by rw [hZ.shift, ← hperm]; simp⟩
  · exact ⟨fun a => hZ'.contDiff _, fun θ a b h => e'.symm.injective (hZ'.injective θ _ _ h),
      fun a θ => by rw [hZ'.shift, ← hperm']; simp⟩
  · refine ReadsOn.append (readsOn_side_left h₁ h₂ hr₁ hi₂) ?_
    rw [slotsAfter_side]
    exact readsOn_side_right h₁ h₂ hr₂ hi₁
  · rw [← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_map_shiftLetter]
    obtain ⟨c, hc⟩ := isConj_iff.1 hu
    obtain ⟨d, hd⟩ := isConj_iff.1 hv
    refine isConj_iff.2 ⟨BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega) c *
      BraidGroup.shiftHom n (le_refl (n + m)) d, ?_⟩
    have hcomm := fun x y => commute_shiftHom (s := 0) (t := n) (show 0 + n ≤ n + m by omega)
      (le_refl (n + m)) (by omega) x y
    rw [← hc, ← hd]
    simp only [map_mul, map_inv, mul_inv_rev]
    set a := BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega) c
    set b := BraidGroup.shiftHom n (le_refl (n + m)) d
    set x := BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega)
      (BraidGroup.mk n (FreeGroup.mk u))
    set y := BraidGroup.shiftHom n (le_refl (n + m)) (BraidGroup.mk m (FreeGroup.mk v))
    have hbx : b * x = x * b := (hcomm _ d).eq.symm
    have hay : Commute a (b * y * b⁻¹) :=
      ((hcomm c d).mul_right (hcomm c _)).mul_right (hcomm c d).inv_right
    calc a * b * (x * y) * (b⁻¹ * a⁻¹) = a * (b * x) * (y * b⁻¹) * a⁻¹ := by group
      _ = a * x * ((b * y * b⁻¹) * a⁻¹) := by rw [hbx]; group
      _ = a * x * a⁻¹ * (b * y * b⁻¹) := by rw [← hay.inv_left.eq]; group

namespace RootSystem

variable {S : RootSystem n} {S' : RootSystem m}

/-- Two systems with one `N` and roots at different points, as one system. -/
def append (S : RootSystem n) (S' : RootSystem m) (hN : S.N = S'.N)
    (hne : ∀ i j, S.root i 0 ≠ S'.root j 0) : RootSystem (n + m) where
  N := S.N
  N_pos := S.N_pos
  root := Fin.append S.root S'.root
  perm := sideEquiv S.perm S'.perm
  analyticAt k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using S.analyticAt i
    · simpa using S'.analyticAt j
  shift k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa [sideEquiv_castAdd] using S.shift i
    · simpa [sideEquiv_natAdd, hN] using S'.shift j
  distinct k l := by
    have hev : ∀ i j, ∀ᶠ T in 𝓝[≠] (0 : ℂ), S.root i T ≠ S'.root j T := fun i j =>
      nhdsWithin_le_nhds (((S.analyticAt i).continuousAt.sub
        (S'.analyticAt j).continuousAt).eventually_ne (sub_ne_zero.2 (hne i j)) |>.mono
          fun T hT => sub_ne_zero.1 hT)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro hkl <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact S.distinct i i' fun h => hkl (by rw [h])
    · exact hev i j'
    · exact (hev i' j).mono fun T hT => hT.symm
    · exact S'.distinct j j' fun h => hkl (by rw [h])

/-- **Roots starting at different points have the braids side by side.** -/
theorem HasBraid.append {hN : S.N = S'.N} {hne : ∀ i j, S.root i 0 ≠ S'.root j 0}
    {β : BraidGroup n} {β' : BraidGroup m} (h : S.HasBraid β) (h' : S'.HasBraid β') :
    (S.append S' hN hne).HasBraid
      (BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega) β *
        BraidGroup.shiftHom n (le_refl (n + m)) β') := by
  -- a direction `t + i` in which no difference of starting points lies
  obtain ⟨t, ht⟩ := (Set.finite_range fun p : Fin n × Fin m =>
    (S.root p.1 0 - S'.root p.2 0).re / (S.root p.1 0 - S'.root p.2 0).im).exists_notMem
  let f : ℂ → ℝ := fun w => w.re - t * w.im
  have hf0 : ∀ i j, f (S.root i 0 - S'.root j 0) ≠ 0 := fun i j hf => by
    simp only [f, sub_eq_zero] at hf
    rcases eq_or_ne (S.root i 0 - S'.root j 0).im 0 with him | him
    · exact hne i j (sub_eq_zero.1 (Complex.ext (by rw [hf, him]; simp) (by simpa using him)))
    · exact ht ⟨(i, j), by show _ / _ = t; rw [hf, mul_div_assoc, div_self him, mul_one]⟩
  set M : ℝ := ∑ i, ‖S.root i 0‖ + ∑ j, ‖S'.root j 0‖ + 1 with hM
  have hev : ∀ᶠ T in 𝓝 (0 : ℂ), (∀ i j, f (S.root i T - S'.root j T) ≠ 0) ∧
      (∀ i, ‖S.root i T‖ < M) ∧ ∀ j, ‖S'.root j T‖ < M := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun i => ?_).and (eventually_all.2 fun j => ?_))
    · have hd := (S.analyticAt i).continuousAt.sub (S'.analyticAt j).continuousAt
      exact ((Complex.continuous_re.continuousAt.comp hd).sub (continuousAt_const.mul
        (Complex.continuous_im.continuousAt.comp hd))).eventually_ne (hf0 i j)
    · refine (S.analyticAt i).continuousAt.norm.eventually_lt continuousAt_const ?_
      have h1 := Finset.single_le_sum (fun i _ => norm_nonneg (S.root i 0)) (Finset.mem_univ i)
      have h2 := Finset.sum_nonneg (s := Finset.univ) fun j _ => norm_nonneg (S'.root j 0)
      linarith
    · refine (S'.analyticAt j).continuousAt.norm.eventually_lt continuousAt_const ?_
      have h1 := Finset.single_le_sum (fun j _ => norm_nonneg (S'.root j 0)) (Finset.mem_univ j)
      have h2 := Finset.sum_nonneg (s := Finset.univ) fun i _ => norm_nonneg (S.root i 0)
      linarith
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨δ, hδ⟩ := S.exists_isRadius
  obtain ⟨δ', hδ'⟩ := S'.exists_isRadius
  filter_upwards [h, h', Ioo_mem_nhdsGT hδ₀, Ioo_mem_nhdsGT hδ.pos, Ioo_mem_nhdsGT hδ'.pos]
    with r hr hr' h0 h1 h2
  have hl := S.isPlaneLoop_loop hδ h1.1 h1.2
  have hl' := S'.isPlaneLoop_loop hδ' h2.1 h2.2
  have hparam : ∀ θ, S'.param r θ = S.param r θ := fun θ => by simp only [param, hN]
  have hin : ∀ θ, (∀ i j, f (S.loop r i θ - S'.loop r j θ) ≠ 0) ∧
      (∀ i, ‖S.loop r i θ‖ < M) ∧ ∀ j, ‖S'.loop r j θ‖ < M := fun θ => by
    simp only [loop, hparam]
    exact hball _ (mem_ball_zero_iff.2 (by rw [norm_param, abs_of_pos h0.1]; exact h0.2))
  -- translate the first group
  let K : ℂ := ((2 * M : ℝ) : ℂ) * (t + Complex.I)
  let H : ℝ → Fin n → ℝ → ℂ := fun u i θ => S.loop r i θ + (u : ℂ) * K
  have hH : ∀ u, IsPlaneLoop S.perm (H u) := fun u =>
    ⟨fun i => (hl.contDiff i).add contDiff_const,
      fun θ i j e => hl.injective θ i j (add_right_cancel e),
      fun i θ => by simp only [H, hl.shift]⟩
  have hmeet : ∀ u θ i j, H u i θ ≠ S'.loop r j θ := fun u θ i j e => by
    refine (hin θ).1 i j ?_
    have e' : S.loop r i θ - S'.loop r j θ = -((u : ℂ) * K) := by linear_combination e
    simp only [f, e', K, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 i p.2 := fun i =>
    ((hl.contDiff i).comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hmove : PlaneHomotopic S.perm (S.loop r) (H 1) :=
    ⟨H, hC, fun u _ => hH u, by funext i θ; simp [H], rfl⟩
  have hjoin : PlaneHomotopic (sideEquiv S.perm S'.perm) (Fin.append (S.loop r) (S'.loop r))
      (Fin.append (H 1) (S'.loop r)) := by
    refine ⟨fun u => Fin.append (H u) (S'.loop r), fun k => ?_,
      fun u _ => (hH u).append hl' (hmeet u), ?_, rfl⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using hC i
      · simpa [Function.comp_def] using (hl'.contDiff j).comp contDiff_snd
    · simp [H]
  have hsep : ∀ θ i j, (S'.loop r j θ).im < (H 1 i θ).im := fun θ i j => by
    have e1 := (Complex.abs_im_le_norm (S'.loop r j θ)).trans_lt ((hin θ).2.2 j)
    have e2 := (Complex.abs_im_le_norm (S.loop r i θ)).trans_lt ((hin θ).2.1 i)
    simp [H, K]
    linarith [abs_lt.1 e1, abs_lt.1 e2]
  have hloop : (S.append S' hN hne).loop r = Fin.append (S.loop r) (S'.loop r) := by
    funext k θ
    have hp : (S.append S' hN hne).param r θ = S.param r θ := rfl
    simp only [loop, hp]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      simp [RootSystem.append, loop, hparam]
  rw [hloop]
  exact ((hr.of_homotopic hmove).append (hH 1) hl' hsep hr').of_homotopic hjoin.symm

end RootSystem

end SkeinStructure.PlaneCurve
