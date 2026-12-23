import Canon.Other.Proofs.Lemmas.Topology.SecantTurn

/-!
# Turns of broken paths of loops

Paths of loops of nonzero vectors read off one family without zeros over a convex set of
parameters are homotopic. A broken path through three segments is such a path, and two broken
paths around one half turn are compared in the groupoid of loops.

## Main definitions

* `Canon.stagedSum`: the broken line through four vectors.

## Main results

* `Canon.LoopOffZero.homotopic_of_params`, `Canon.LoopOffZero.homotopic_staged`;
* `Canon.LoopOffZero.homotopic_rotate`, `Canon.LoopOffZero.exchange_turn`.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point at `s` of the broken line that runs through four vectors at the times `0, 1, 2, 3`
and is constant outside `[0, 3]`. -/
def stagedSum (s : ℝ) (x y z w : V) : V :=
  let p : ℕ → ℝ := fun k => projIcc 0 1 zero_le_one (s - k)
  (1 - p 2) • ((1 - p 1) • ((1 - p 0) • x + p 0 • y) + p 1 • z) + p 2 • w

theorem continuous_stagedSum {α : Type*} [TopologicalSpace α] {s : α → ℝ} {x y z w : α → V}
    (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (hw : Continuous w) : Continuous fun a => stagedSum (s a) (x a) (y a) (z a) (w a) := by
  have h : ∀ k : ℕ, Continuous fun a => (projIcc (0 : ℝ) 1 zero_le_one (s a - k) : ℝ) :=
    fun k => continuous_subtype_val.comp (continuous_projIcc.comp (hs.sub continuous_const))
  exact ((continuous_const.sub (h 2)).smul (((continuous_const.sub (h 1)).smul
    (((continuous_const.sub (h 0)).smul hx).add ((h 0).smul hy))).add ((h 1).smul hz))).add
    ((h 2).smul hw)

theorem stagedSum_of_le_one {s : ℝ} (h₀ : 0 ≤ s) (h : s ≤ 1) (x y z w : V) :
    stagedSum s x y z w = (1 - s) • x + s • y := by
  simp [stagedSum, projIcc_of_le_left, projIcc_of_mem, show s - 1 ≤ 0 by linarith,
    show s - 2 ≤ 0 by linarith, h₀, h]

theorem stagedSum_of_mem_one_two {s : ℝ} (h₀ : 1 ≤ s) (h : s ≤ 2) (x y z w : V) :
    stagedSum s x y z w = (1 - (s - 1)) • y + (s - 1) • z := by
  simp [stagedSum, projIcc_of_le_left, projIcc_of_right_le, projIcc_of_mem, h₀,
    show s - 2 ≤ 0 by linarith, show s - 1 ≤ 1 by linarith]

theorem stagedSum_of_mem_two_three {s : ℝ} (h₀ : 2 ≤ s) (h : s ≤ 3) (x y z w : V) :
    stagedSum s x y z w = (1 - (s - 2)) • z + (s - 2) • w := by
  simp [stagedSum, projIcc_of_right_le, projIcc_of_mem, h₀, show 1 ≤ s by linarith,
    show 1 ≤ s - 1 by linarith, show s - 2 ≤ 1 by linarith]

theorem stagedSum_of_le_zero {s : ℝ} (h : s ≤ 0) (x y z w : V) : stagedSum s x y z w = x := by
  simp [stagedSum, projIcc_of_le_left, h, show s - 1 ≤ 0 by linarith,
    show s - 2 ≤ 0 by linarith]

theorem stagedSum_of_three_le {s : ℝ} (h : 3 ≤ s) (x y z w : V) : stagedSum s x y z w = w := by
  simp [stagedSum, projIcc_of_right_le, show 1 ≤ s - 2 by linarith]

/-- The broken line misses zero if its three segments do. -/
theorem stagedSum_ne_zero {x y z w : V}
    (hxy : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x + u • y ≠ 0)
    (hyz : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • y + u • z ≠ 0)
    (hzw : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • z + u • w ≠ 0) (s : ℝ) :
    stagedSum s x y z w ≠ 0 := by
  rcases le_total s 0 with h0 | h0
  · rw [stagedSum_of_le_zero h0]
    simpa using hxy 0 ⟨le_rfl, zero_le_one⟩
  rcases le_total s 1 with h1 | h1
  · rw [stagedSum_of_le_one h0 h1]
    exact hxy s ⟨h0, h1⟩
  rcases le_total s 2 with h2 | h2
  · rw [stagedSum_of_mem_one_two h1 h2]
    exact hyz _ ⟨by linarith, by linarith⟩
  rcases le_total s 3 with h3 | h3
  · rw [stagedSum_of_mem_two_three h2 h3]
    exact hzw _ ⟨by linarith, by linarith⟩
  · rw [stagedSum_of_three_le h3]
    simpa using hzw 1 ⟨zero_le_one, le_rfl⟩

namespace LoopOffZero

variable {x y z w : LoopOffZero V}

omit [NormedSpace ℝ V] in
/-- Paths of loops that are read off one family without zeros over a convex set of parameters are
homotopic, if the parameters agree at the ends. -/
theorem homotopic_of_params {Pm : Type*} [AddCommGroup Pm] [Module ℝ Pm] [TopologicalSpace Pm]
    [IsTopologicalAddGroup Pm] [ContinuousSMul ℝ Pm] {C : Set Pm} (hC : Convex ℝ C)
    {Φ : Pm → ℝ → V} (hΦ : ContinuousOn ↿Φ (C ×ˢ univ)) (hp : ∀ p ∈ C, ∀ t, Φ p (t + 1) = Φ p t)
    (h0 : ∀ p ∈ C, ∀ t, Φ p t ≠ 0) (γ γ' : Path x y) {f g : ℝ → ℝ → Pm} (hf : Continuous ↿f)
    (hg : Continuous ↿g) (hfp : ∀ a t, f a (t + 1) = f a t)
    (hgp : ∀ a t, g a (t + 1) = g a t) (hfC : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, f a t ∈ C)
    (hgC : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, g a t ∈ C) (hγ : ∀ (a : I) t, Φ (f a t) t = (γ a).1 t)
    (hγ' : ∀ (a : I) t, Φ (g a t) t = (γ' a).1 t) (h₀ : ∀ t, f 0 t = g 0 t)
    (h₁ : ∀ t, f 1 t = g 1 t) : γ.Homotopic γ' := by
  let pI : ℝ → ℝ := fun a => (projIcc (0 : ℝ) 1 zero_le_one a : ℝ)
  have hI : Continuous pI := continuous_subtype_val.comp continuous_projIcc
  have hpI : ∀ a, pI a ∈ Icc (0 : ℝ) 1 := fun a => (projIcc (0 : ℝ) 1 zero_le_one a).2
  let τ : ℝ → ℝ → ℝ → Pm := fun u a t =>
    (1 - pI u) • f (pI a) t + pI u • g (pI a) t
  have hτ : Continuous fun p : ℝ × ℝ × ℝ => τ p.1 p.2.1 p.2.2 :=
    ((continuous_const.sub (hI.comp continuous_fst)).smul
      (hf.comp ((hI.comp (continuous_fst.comp continuous_snd)).prodMk (by fun_prop)))).add
      ((hI.comp continuous_fst).smul
        (hg.comp ((hI.comp (continuous_fst.comp continuous_snd)).prodMk (by fun_prop))))
  have hτC : ∀ u a t, τ u a t ∈ C := fun u a t =>
    hC (hfC _ (hpI a) t) (hgC _ (hpI a) t) (sub_nonneg.2 (hpI u).2) (hpI u).1
      (sub_add_cancel 1 (pI u))
  have hτp : ∀ u a t, τ u a (t + 1) = τ u a t := fun u a t => by simp only [τ, hfp, hgp]
  refine homotopic_of_family γ γ' (fun u a t => Φ (τ u a t) t) ?_ (fun u a t => ?_)
    (fun u _ a _ t => h0 _ (hτC u a t) t) (fun a t => ?_) (fun a t => ?_) (fun u t => ?_)
    fun u t => ?_
  · exact hΦ.comp_continuous (hτ.prodMk (by fun_prop)) fun p => ⟨hτC _ _ _, mem_univ _⟩
  · rw [hτp]
    exact hp _ (hτC u a t) t
  · simp only [τ, pI, projIcc_left, projIcc_val]
    simpa using hγ a t
  · simp only [τ, pI, projIcc_right, projIcc_val]
    simpa using hγ' a t
  · have : τ u 0 t = f 0 t := by simp [τ, pI, ← h₀, ← add_smul]
    simpa [this] using hγ 0 t
  · have : τ u 1 t = f 1 t := by simp [τ, pI, ← h₁, ← add_smul]
    simpa [this] using hγ 1 t

/-- A path along the broken line through four loops is the product of the three straight paths. -/
theorem homotopic_staged (hxy : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x.1 t + u • y.1 t ≠ 0)
    (hyz : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • y.1 t + u • z.1 t ≠ 0)
    (hzw : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • z.1 t + u • w.1 t ≠ 0)
    (γ : Path x w) {s : ℝ → ℝ → ℝ} (hs : Continuous ↿s) (hsp : ∀ a t, s a (t + 1) = s a t)
    (hs₀ : ∀ t, s 0 t = 0) (hs₁ : ∀ t, s 1 t = 3)
    (hγ : ∀ (a : I) t, (γ a).1 t = stagedSum (s a t) (x.1 t) (y.1 t) (z.1 t) (w.1 t)) :
    γ.Homotopic (((segmentPath x y hxy).trans (segmentPath y z hyz)).trans
      (segmentPath z w hzw)) := by
  refine homotopic_of_params (C := (univ : Set ℝ)) convex_univ
    (Φ := fun p t => stagedSum p (x.1 t) (y.1 t) (z.1 t) (w.1 t))
    (continuous_stagedSum continuous_fst (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).continuousOn
    (fun p _ t => by simp only [(x.2 t).1, (y.2 t).1, (z.2 t).1, (w.2 t).1])
    (fun p _ t => stagedSum_ne_zero (hxy t) (hyz t) (hzw t) p) γ _
    (g := fun a _ => min (4 * a) (2 * a + 1))
    hs (by fun_prop) hsp (fun _ _ => rfl) (fun a _ t => mem_univ _) (fun a _ t => mem_univ _)
    (fun a t => (hγ a t).symm) (fun a t => ?_) (fun t => ?_) fun t => ?_
  · have ha := a.2
    simp only [Path.trans_apply]
    split_ifs with h h'
    · simp only [segmentPath_apply] at h' ⊢
      rw [min_eq_left (by linarith),
        stagedSum_of_le_one (by linarith [ha.1]) (by linarith)]
      module
    · push Not at h'
      simp only [segmentPath_apply] at h' ⊢
      rw [min_eq_left (by linarith),
        stagedSum_of_mem_one_two (by linarith) (by linarith)]
      module
    · push Not at h
      simp only [segmentPath_apply]
      rw [min_eq_right (by linarith),
        stagedSum_of_mem_two_three (by linarith) (by linarith [ha.2])]
      module
  · norm_num [hs₀]
  · norm_num [hs₁]

/-- Turning through one vector across two others is turning through any other on its side. -/
theorem homotopic_rotate {e' k B : LoopOffZero V}
    (hek : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x.1 t + u • k.1 t ≠ 0)
    (hke : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • k.1 t + u • e'.1 t ≠ 0)
    (heB : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • x.1 t + u • B.1 t ≠ 0)
    (hBe : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • B.1 t + u • e'.1 t ≠ 0) (L : V →L[ℝ] ℝ)
    (hx : ∀ t, L (x.1 t) = 0) (he : ∀ t, L (e'.1 t) = 0) (hk : ∀ t, 0 < L (k.1 t))
    (hB : ∀ t, 0 < L (B.1 t)) :
    ((segmentPath x k hek).trans (segmentPath k e' hke)).Homotopic
      ((segmentPath x B heB).trans (segmentPath B e' hBe)) := by
  refine homotopic_cone _ (fun a t s hs => ?_) heB hBe
  obtain ⟨u, hu, h | h⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      (((segmentPath x k hek).trans (segmentPath k e' hke)) a).1 t =
        (1 - u) • x.1 t + u • k.1 t ∨
      (((segmentPath x k hek).trans (segmentPath k e' hke)) a).1 t =
        (1 - u) • k.1 t + u • e'.1 t := by
    rw [Path.trans_apply]
    split_ifs with hh
    · exact ⟨_, ⟨by linarith [a.2.1], by linarith⟩, .inl (segmentPath_apply _ _ _)⟩
    · exact ⟨_, ⟨by linarith, by linarith [a.2.2]⟩, .inr (segmentPath_apply _ _ _)⟩
  all_goals rw [h]
  · rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using heB t s hs
    · exact combination_ne_zero L (by simpa [hx] using mul_pos hu0 (hk t)) (hB t) hs
  · rcases hu.2.eq_or_lt with rfl | hu1
    · intro h0
      refine hBe t (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ?_
      exact Eq.trans (by module) h0
    · exact combination_ne_zero L (by simpa [he] using mul_pos (sub_pos.2 hu1) (hk t)) (hB t) hs

/-- The comparison of two broken paths around a half turn. -/
theorem exchange_turn {X : Type*} [TopologicalSpace X] {b R S V' W m b' R' S' : X}
    (bR : Path.Homotopic.Quotient b R) (RS : Path.Homotopic.Quotient R S)
    (SV : Path.Homotopic.Quotient S V') (VW : Path.Homotopic.Quotient V' W)
    (SW : Path.Homotopic.Quotient S' W) (Sm : Path.Homotopic.Quotient S m)
    (mS : Path.Homotopic.Quotient m S') (SR : Path.Homotopic.Quotient S' R')
    (Rb : Path.Homotopic.Quotient R b') (bR' : Path.Homotopic.Quotient b' R')
    (hcone : (SV.trans VW).trans SW.symm = Sm.trans mS)
    (hturn : (RS.trans (Sm.trans mS)).trans SR = Rb.trans bR') :
    ((bR.trans RS).trans SV).trans VW =
      (bR.trans Rb).trans ((bR'.trans SR.symm).trans SW) := by
  open Path.Homotopic.Quotient in
  have h := congrArg (fun z => bR.trans ((z.trans SR.symm).trans SW)) hturn
  simp only [← hcone, trans_assoc, trans_symm, symm_trans, trans_refl] at h
  simpa only [trans_assoc] using h

end LoopOffZero

end Canon

end
