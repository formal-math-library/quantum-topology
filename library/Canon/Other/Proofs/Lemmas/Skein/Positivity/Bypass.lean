import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Corner

/-!
# Bypasses along the strands of a diagram

A bypass is a new path with the germs of a curve of a diagram at the ends of an interval of
parameters, which turns at a crossing to the other strand, either for good or, after running along
it, back at a second crossing. Away from the two corners it runs along places of the diagram, and
its value in the fundamental group of the free points is that of the segments along which it runs.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsTrack`.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsTrack.exists_reparam`;
* `Canon.MarkedSurface.CurveDiagram.exists_short_bypass`,
  `Canon.MarkedSurface.CurveDiagram.exists_side_bypass`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S)

/-- Between the parameters `lo` and `hi` the smooth immersed path `f` runs along places in `A` or
through points of `C` off the diagram, and meets itself only along two different places. -/
structure IsTrack (A : Fin D.numCurves → ℝ → Prop) (C : Set S.carrier) (f : ℝ → S.carrier)
    (lo hi : ℝ) : Prop where
  contMDiffAt : ∀ x ∈ Icc lo hi, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f x
  velocity_ne_zero : ∀ x ∈ Icc lo hi, curveVelocityWithin S false f x ≠ 0
  mem_freePoints : ∀ x ∈ Icc lo hi, f x ∈ S.freePoints
  cases : ∀ x ∈ Ioo lo hi,
    (∃ k r, A k r ∧ D.RunsAlong k r f x) ∨ (f x ∈ C ∧ f x ∉ D.image)
  separated : ∀ x ∈ Ioo lo hi, ∀ y ∈ Ioo lo hi, x ≠ y → f x = f y →
    ∃ k r l w, A k r ∧ A l w ∧ D.RunsAlong k r f x ∧ D.RunsAlong l w f y ∧
      ¬(k = l ∧ ∃ z : ℤ, w = r + z)

variable {D}

/-- A track may be read over any interval, translated near the ends. -/
theorem IsTrack.exists_reparam {A : Fin D.numCurves → ℝ → Prop} {C : Set S.carrier}
    {f : ℝ → S.carrier} {lo hi : ℝ} (h : D.IsTrack A C f lo hi) (hlh : lo < hi) {p q : ℝ}
    (hpq : p < q) :
    ∃ g : ℝ → S.carrier, D.IsTrack A C g p q ∧
      (∀ᶠ u in 𝓝 p, g u = f (u + (lo - p))) ∧ (∀ᶠ u in 𝓝 q, g u = f (u + (hi - q))) ∧
      ∀ x₀ : S.freePoints, RunsIn x₀ f (Icc lo hi) →
        RunsIn x₀ g (Icc p q) ∧ segmentValue x₀ g p q = segmentValue x₀ f lo hi := by
  obtain ⟨H, hH, hp, hq, hpos⟩ := exists_increasing_germs (f := fun u => u + (lo - p))
    (g := fun u => u + (hi - q)) hpq isOpen_univ (mem_univ _)
    (contDiff_id.add contDiff_const).contDiffOn isOpen_univ (mem_univ _)
    (contDiff_id.add contDiff_const).contDiffOn (by simp) (by simp) (by linarith)
  have hmono : StrictMonoOn H (Icc p q) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hH.continuous.continuousOn fun x hx =>
      hpos x (interior_subset hx)
  have eP : H p = lo := by rw [hp.eq_of_nhds]; ring
  have eQ : H q = hi := by rw [hq.eq_of_nhds]; ring
  have hp' : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hq' : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  have hmaps : MapsTo H (Icc p q) (Icc lo hi) := fun u hu =>
    ⟨eP ▸ hmono.monotoneOn hp' hu hu.1, eQ ▸ hmono.monotoneOn hu hq' hu.2⟩
  have hmapo : MapsTo H (Ioo p q) (Ioo lo hi) := fun u hu =>
    ⟨eP ▸ hmono hp' (Ioo_subset_Icc_self hu) hu.1, eQ ▸ hmono (Ioo_subset_Icc_self hu) hq' hu.2⟩
  have hd : ∀ u, HasDerivAt H (deriv H u) u := fun u =>
    (hH.differentiable (by simp) u).hasDerivAt
  have hf : ∀ u ∈ Icc p q, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (H u) := fun u hu =>
    (h.contMDiffAt _ (hmaps hu)).mdifferentiableAt (by simp)
  have halong : ∀ {u k r}, u ∈ Ioo p q → D.RunsAlong k r f (H u) →
      D.RunsAlong k r (f ∘ H) u := fun {u _ _} hu hr =>
    hr.comp (hf u (Ioo_subset_Icc_self hu)) (hd u) (hpos u (Ioo_subset_Icc_self hu)).ne'
  refine ⟨f ∘ H, ⟨fun u hu => (h.contMDiffAt _ (hmaps hu)).comp u hH.contMDiff.contMDiffAt,
    fun u hu => ?_, fun u hu => h.mem_freePoints _ (hmaps hu), fun u hu => ?_,
    fun u hu v hv hne he => ?_⟩, hp.mono fun u hu => congrArg f hu,
    hq.mono fun u hu => congrArg f hu, fun x₀ hr => ?_⟩
  · rw [velocity_comp_hasDerivAt (hf u hu) (hd u)]
    exact smul_ne_zero (hpos u hu).ne' (h.velocity_ne_zero _ (hmaps hu))
  · rcases h.cases _ (hmapo hu) with ⟨k, r, hA, hr⟩ | hC
    · exact .inl ⟨k, r, hA, halong hu hr⟩
    · exact .inr hC
  · obtain ⟨k, r, l, w, h1, h2, h3, h4, h5⟩ := h.separated _ (hmapo hu) _ (hmapo hv)
      (fun e => hne (hmono.injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) e)) he
    exact ⟨k, r, l, w, h1, h2, halong hu h3, halong hv h4, h5⟩
  · refine ⟨⟨hr.1.comp hH.continuous.continuousOn hmaps, fun u hu => hr.2 _ (hmaps hu)⟩, ?_⟩
    have hu : uIcc p q = Icc p q := uIcc_of_le hpq.le
    rw [segmentValue_comp hlh.le hr hH.continuous.continuousOn (hu ▸ hmaps), eP, eQ]

variable {φ φ' : EuclideanSpace ℝ (Fin 2) → S.carrier} {m m' : Fin 2} {i j : Fin D.numCurves}
  {a b c d ρ ρ' δ : ℝ}

/-- Parameters of one curve nearer than a period differ by no integer. -/
lemma eq_zero_of_add_eq {r r' : ℝ} {z : ℤ} (he : r' = r + z) (h : |r' - r| < 1) : z = 0 := by
  rw [he, add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h
  exact Int.abs_lt_one_iff.1 h

/-- **A turn at a self crossing**: the middle segment is left out. -/
theorem exists_short_bypass (W : D.IsStrandWindow φ m i a i b ρ) (hδ : 0 < δ) (hδρ : 4 * δ < ρ)
    (hab : a < b) :
    ∃ q : ℝ → S.carrier,
      D.IsTrack (fun k r => k = i ∧ (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)))
        (φ '' {w | w m < 0 ∧ 0 < w (1 - m)}) q (a - δ) (b + δ) ∧
      q =ᶠ[𝓝 (a - δ)] D.curve i ∧ q =ᶠ[𝓝 (b + δ)] D.curve i ∧
      ∀ x₀ : S.freePoints, Joined x₀ ⟨φ 0, W.isPlanarWindow.mem_freePoints 0⟩ →
        RunsIn x₀ q (Icc (a - δ) (b + δ)) ∧ segmentValue x₀ q (a - δ) (b + δ) =
          segmentValue x₀ (D.curve i) (a - δ) a * segmentValue x₀ (D.curve i) b (b + δ) := by
  have hρ := W.radius_pos
  set h₀ := δ / 4 with hh₀
  obtain ⟨γ, hγs, hγv, hγ₁, hγ₂, hγm, hγi⟩ := W.exists_turn (e₁ := 1) (e₂ := 1) (h₀ := h₀)
    (by norm_num) (by norm_num) (by positivity) (by linarith)
  have hI : ∀ x ∈ Icc (h₀ - δ) (δ - h₀), x ∈ Ioo (-(ρ / 2)) (ρ / 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsm : ∀ x ∈ Icc (h₀ - δ) (δ - h₀), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ x := fun x hx =>
    hγs.contMDiffAt (isOpen_Ioo.mem_nhds (hI x hx))
  -- where it runs
  have hclass : ∀ x ∈ Ioo (h₀ - δ) (δ - h₀),
      (x ≤ -h₀ ∧ D.RunsAlong i (a + (x - h₀)) γ x) ∨
      (|x| < h₀ ∧ γ x ∈ φ '' {w | w m < 0 ∧ 0 < w (1 - m)} ∧ γ x ∉ D.image) ∨
      (h₀ ≤ x ∧ D.RunsAlong i (b + (x + h₀)) γ x) := by
    intro x hx
    have hm := (hsm x (Ioo_subset_Icc_self hx)).mdifferentiableAt (by simp)
    rcases le_or_gt x (-h₀) with h1 | h1
    · refine .inl ⟨h1, RunsAlong.of_eqOn (g := fun y => a + (y - h₀)) (l := h₀ - δ) (r := -h₀)
        (by linarith) ⟨hx.1.le, h1⟩ hm (((hasDerivAt_id' x).sub_const h₀).const_add a) one_ne_zero
        (W.mem_left _ (by rw [abs_lt]; constructor <;> linarith [hx.1])) fun y hy => ?_⟩
      rw [hγ₁ y ⟨by linarith [hy.1], hy.2⟩, one_mul]
      rfl
    rcases lt_or_ge x h₀ with h2 | h2
    · obtain ⟨hC, hout⟩ := hγm x (abs_lt.2 ⟨h1, h2⟩)
      exact .inr (.inl ⟨abs_lt.2 ⟨h1, h2⟩, by simpa using hC, hout⟩)
    · refine .inr (.inr ⟨h2, RunsAlong.of_eqOn (g := fun y => b + (y + h₀)) (l := h₀)
        (r := δ - h₀) (by linarith) ⟨h2, hx.2.le⟩ hm
        (((hasDerivAt_id' x).add_const h₀).const_add b) one_ne_zero
        (W.mem_right _ (by rw [abs_lt]; constructor <;> linarith [hx.2])) fun y hy => ?_⟩)
      rw [hγ₂ y ⟨hy.1, by linarith [hy.2]⟩, one_mul]
      rfl
  have htrack : D.IsTrack (fun k r => k = i ∧ (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)))
      (φ '' {w | w m < 0 ∧ 0 < w (1 - m)}) γ (h₀ - δ) (δ - h₀) := by
    refine ⟨hsm, fun x hx => (hγv x (hI x hx)).1, fun x hx => ?_, fun x hx => ?_,
      fun x hx y hy hne he => ?_⟩
    · obtain ⟨w, hw⟩ := (hγv x (hI x hx)).2
      exact hw ▸ W.isPlanarWindow.mem_freePoints w
    · rcases hclass x hx with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨i, _, ⟨rfl, .inl ⟨by linarith [hx.1], by linarith⟩⟩, h2⟩
      · exact .inr h2
      · exact .inl ⟨i, _, ⟨rfl, .inr ⟨by linarith, by linarith [hx.2]⟩⟩, h2⟩
    · exact absurd (hγi (hI x (Ioo_subset_Icc_self hx)) (hI y (Ioo_subset_Icc_self hy)) he) hne
  obtain ⟨q, hq, hqp, hqq, hqv⟩ :=
    htrack.exists_reparam (show h₀ - δ < δ - h₀ by linarith) (show a - δ < b + δ by linarith)
  refine ⟨q, hq, ?_, ?_, fun x₀ hj => ?_⟩
  · filter_upwards [hqp, Ioo_mem_nhds (show a - δ - h₀ < a - δ by linarith)
      (show a - δ < a - 2 * h₀ by linarith)] with u hu hu'
    rw [hu, hγ₁ _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
    congr 1; ring
  · filter_upwards [hqq, Ioo_mem_nhds (show b + 2 * h₀ < b + δ by linarith)
      (show b + δ < b + δ + h₀ by linarith)] with u hu hu'
    rw [hu, hγ₂ _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
    congr 1; ring
  · have hrun : RunsIn x₀ γ (Icc (h₀ - δ) (δ - h₀)) :=
      ⟨fun x hx => (hsm x hx).continuousAt.continuousWithinAt, fun x hx => by
        obtain ⟨w, hw⟩ := (hγv x (hI x hx)).2
        exact hw ▸ ⟨W.isPlanarWindow.mem_freePoints w, W.joined hj w⟩⟩
    obtain ⟨hr, hv⟩ := hqv x₀ hrun
    refine ⟨hr, hv.trans ?_⟩
    have hu : uIcc (h₀ - δ) (δ - h₀) = Icc (h₀ - δ) (δ - h₀) := uIcc_of_le (by linarith)
    refine W.segmentValue_eq_mul hj (hu ▸ hrun) (fun x hx => (hγv x (hI x (hu ▸ hx))).2)
      (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith) ?_ ?_
    · rw [hγ₁ _ ⟨by linarith, by linarith⟩]
      congr 1; ring
    · rw [hγ₂ _ ⟨by linarith, by linarith⟩]
      congr 1; ring

/-- **A bypass along a side**: from the curve `i` at a crossing along the other strand to a second
crossing and back. -/
theorem exists_side_bypass (W : D.IsStrandWindow φ m i a j c ρ)
    (W' : D.IsStrandWindow φ' m' i b j d ρ') (hdis : Disjoint (range φ) (range φ')) (hδ : 0 < δ)
    (hδρ : 4 * δ < ρ) (hδρ' : 4 * δ < ρ') (hab : a < b) (hlen : b - a + 2 * δ < 1) {e L : ℝ}
    (he : e ^ 2 = 1) (hd : d = c + e * L) (hL₀ : 8 * δ ≤ L) (hL₁ : L < 1)
    (hside : uIcc c d ⊆ innerDomain (D.isArc j))
    (hsep : i = j → ∀ r, (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)) → ∀ r' ∈ uIcc c d,
      ∀ z : ℤ, r' ≠ r + z) :
    ∃ q : ℝ → S.carrier,
      D.IsTrack (fun k r => k = i ∧ (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)) ∨
          k = j ∧ r ∈ uIoo c d)
        (φ '' {w | w m < 0 ∧ 0 < e * w (1 - m)} ∪
          φ' '' {w | e * w (1 - m') < 0 ∧ 0 < w m'}) q (a - δ) (b + δ) ∧
      q =ᶠ[𝓝 (a - δ)] D.curve i ∧ q =ᶠ[𝓝 (b + δ)] D.curve i ∧
      ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve j) (uIcc c d) →
        RunsIn x₀ q (Icc (a - δ) (b + δ)) ∧ segmentValue x₀ q (a - δ) (b + δ) =
          segmentValue x₀ (D.curve i) (a - δ) a * segmentValue x₀ (D.curve j) c d *
            segmentValue x₀ (D.curve i) b (b + δ) := by
  classical
  have hρ := W.radius_pos
  set h₀ := δ / 4 with hh₀
  set X := L - 2 * h₀ with hX
  obtain ⟨γ, hγs, hγv, hγ₁, hγ₂, hγm, hγi⟩ := W.exists_turn (e₁ := 1) (e₂ := e) (h₀ := h₀)
    (by norm_num) he (by positivity) (by linarith)
  obtain ⟨γ', hγs', hγv', hγ₁', hγ₂', hγm', hγi'⟩ := W'.symm.exists_turn (e₁ := e) (e₂ := 1)
    (h₀ := h₀) he (by norm_num) (by positivity) (by linarith)
  let side : ℝ → ℝ := fun x => c + e * (x + h₀)
  have he' : |e| = 1 := by rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_one]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hmem : ∀ x ∈ Icc (-h₀) (X + h₀), side x ∈ uIcc c d := fun x hx => by
    rw [mem_uIcc, hd]
    rcases sq_eq_one_iff.1 he with rfl | rfl
    · exact .inl ⟨by simp only [side]; linarith [hx.1], by simp only [side]; linarith [hx.2]⟩
    · exact .inr ⟨by simp only [side]; linarith [hx.2], by simp only [side]; linarith [hx.1]⟩
  let f : ℝ → S.carrier := fun x =>
    if x < δ then γ x else if X - δ < x then γ' (x - X) else D.curve j (side x)
  -- the three formulas
  have f₁ : ∀ x, x < δ → f x = γ x := fun x hx => if_pos hx
  have f₂ : ∀ x ∈ Icc h₀ (X - h₀), f x = D.curve j (side x) := fun x hx => by
    simp only [f]
    split_ifs with h1 h2
    · exact hγ₂ x ⟨hx.1, by linarith⟩
    · rw [hγ₁' (x - X) ⟨by linarith, by linarith [hx.2]⟩]
      congr 1
      simp only [side, hd, X]; ring
    · rfl
  have f₃ : ∀ x, X - δ < x → f x = γ' (x - X) := fun x hx => by
    simp only [f]
    rw [if_neg (by linarith), if_pos hx]
  have hI : ∀ x, h₀ - δ ≤ x → x < δ → x ∈ Ioo (-(ρ / 2)) (ρ / 2) := fun x h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hI' : ∀ x, X - δ < x → x ≤ X + δ - h₀ → x - X ∈ Ioo (-(ρ' / 2)) (ρ' / 2) := fun x h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hshift : ∀ x, HasDerivAt (fun y => y - X) 1 x := fun x => (hasDerivAt_id' x).sub_const X
  have hsided : ∀ x, HasDerivAt side e x := fun x => by
    show HasDerivAt (fun y => c + e * (y + h₀)) e x
    simpa using (((hasDerivAt_id' x).add_const h₀).const_mul e).const_add c
  -- locally it is one of them
  have hloc : ∀ x ∈ Icc (h₀ - δ) (X + δ - h₀),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f x ∧ curveVelocityWithin S false f x ≠ 0 ∧
        f x ∈ S.freePoints := by
    intro x hx
    have hv : ∀ {g : ℝ → S.carrier}, f =ᶠ[𝓝 x] g →
        curveVelocityWithin S false f x = curveVelocityWithin S false g x := fun {g} hg => by
      show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f univ x (1 : ℝ) =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g univ x (1 : ℝ)
      rw [mfderivWithin_univ, mfderivWithin_univ, hg.mfderiv_eq]
      rfl
    rcases lt_or_ge x δ with h1 | h1
    · have hev : f =ᶠ[𝓝 x] γ := eventually_of_mem (Iio_mem_nhds h1) fun y hy => f₁ y hy
      have hm := hI x hx.1 h1
      refine ⟨(hγs.contMDiffAt (isOpen_Ioo.mem_nhds hm)).congr_of_eventuallyEq hev,
        by rw [hv hev]; exact (hγv x hm).1, ?_⟩
      obtain ⟨w, hw⟩ := (hγv x hm).2
      rw [f₁ x h1, ← hw]
      exact W.isPlanarWindow.mem_freePoints w
    rcases lt_or_ge (X - δ) x with h2 | h2
    · have hev : f =ᶠ[𝓝 x] γ' ∘ fun y => y - X :=
        eventually_of_mem (Ioi_mem_nhds h2) fun y hy => f₃ y hy
      have hm := hI' x h2 hx.2
      have hγa := hγs'.contMDiffAt (isOpen_Ioo.mem_nhds hm)
      refine ⟨(hγa.comp x (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq hev, ?_, ?_⟩
      · rw [hv hev, velocity_comp_hasDerivAt (c := γ') (g := fun y => y - X)
          (hγa.mdifferentiableAt (by simp)) (hshift x),
          one_smul]
        exact (hγv' _ hm).1
      · obtain ⟨w, hw⟩ := (hγv' _ hm).2
        rw [f₃ x h2, ← hw]
        exact W'.isPlanarWindow.mem_freePoints w
    · have hev : f =ᶠ[𝓝 x] D.curve j ∘ side :=
        eventually_of_mem (Ioo_mem_nhds (show h₀ < x by linarith) (show x < X - h₀ by linarith))
          fun y hy => f₂ y (Ioo_subset_Icc_self hy)
      have hin : side x ∈ innerDomain (D.isArc j) :=
        hside (hmem x ⟨by linarith, by linarith⟩)
      have hja : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve j) (side x) :=
        (D.isTransverse.contMDiffOn j).contMDiffAt
          (mem_of_superset ((isOpen_innerDomain _).mem_nhds hin) (innerDomain_subset _))
      have hsd : ContDiff ℝ ∞ side :=
        contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))
      refine ⟨(hja.comp x hsd.contMDiff.contMDiffAt).congr_of_eventuallyEq hev, ?_, ?_⟩
      · rw [hv hev, velocity_comp_hasDerivAt (hja.mdifferentiableAt (by simp)) (hsided x),
          ← curveVelocityWithin_eq_plain _ hin]
        exact smul_ne_zero he0 (D.isTransverse.2.2.1 j _ (innerDomain_subset _ hin))
      · rw [f₂ x ⟨by linarith, by linarith⟩]
        exact D.isTransverse.mem_freePoints hin
  -- where it runs
  have hclass : ∀ x ∈ Ioo (h₀ - δ) (X + δ - h₀),
      (x ≤ -h₀ ∧ D.RunsAlong i (a + (x - h₀)) f x) ∨
      (|x| < h₀ ∧ f x ∈ φ '' {w | w m < 0 ∧ 0 < e * w (1 - m)} ∧ f x ∉ D.image) ∨
      (x ∈ Icc h₀ (X - h₀) ∧ D.RunsAlong j (side x) f x) ∨
      (|x - X| < h₀ ∧ f x ∈ φ' '' {w | e * w (1 - m') < 0 ∧ 0 < w m'} ∧ f x ∉ D.image) ∨
      (X + h₀ ≤ x ∧ D.RunsAlong i (b + (x - X + h₀)) f x) := by
    intro x hx
    have hm := (hloc x (Ioo_subset_Icc_self hx)).1.mdifferentiableAt (by simp)
    rcases le_or_gt x (-h₀) with h1 | h1
    · refine .inl ⟨h1, RunsAlong.of_eqOn (g := fun y => a + (y - h₀)) (l := h₀ - δ) (r := -h₀)
        (by linarith) ⟨hx.1.le, h1⟩ hm (((hasDerivAt_id' x).sub_const h₀).const_add a) one_ne_zero
        (W.mem_left _ (by rw [abs_lt]; constructor <;> linarith [hx.1])) fun y hy => ?_⟩
      rw [f₁ y (by linarith [hy.2]), hγ₁ y ⟨by linarith [hy.1], hy.2⟩, one_mul]
      rfl
    rcases lt_or_ge x h₀ with h2 | h2
    · have hx' := abs_lt.2 ⟨h1, h2⟩
      obtain ⟨hC, hout⟩ := hγm x hx'
      rw [← f₁ x (by linarith)] at hC hout
      exact .inr (.inl ⟨hx', by simpa using hC, hout⟩)
    rcases le_or_gt x (X - h₀) with h3 | h3
    · exact .inr (.inr (.inl ⟨⟨h2, h3⟩, RunsAlong.of_eqOn (g := side) (l := h₀) (r := X - h₀)
        (by linarith) ⟨h2, h3⟩ hm (hsided x) he0 (hside (hmem x ⟨by linarith, by linarith⟩))
        fun y hy => f₂ y hy⟩))
    rcases lt_or_ge x (X + h₀) with h4 | h4
    · have hx' : |x - X| < h₀ := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨hC, hout⟩ := hγm' _ hx'
      rw [← f₃ x (by linarith)] at hC hout
      rw [sub_sub_cancel] at hC
      exact .inr (.inr (.inr (.inl ⟨hx', by simpa using hC, hout⟩)))
    · refine .inr (.inr (.inr (.inr ⟨h4, RunsAlong.of_eqOn (g := fun y => b + (y - X + h₀))
        (l := X + h₀) (r := X + δ - h₀) (by linarith) ⟨h4, hx.2.le⟩ hm
        ((((hasDerivAt_id' x).sub_const X).add_const h₀).const_add b) one_ne_zero
        (W'.mem_left _ (by rw [abs_lt]; constructor <;> linarith [hx.2])) fun y hy => ?_⟩)))
      rw [f₃ y (by linarith [hy.1]), hγ₂' _ ⟨by linarith [hy.1], by linarith [hy.2]⟩, one_mul]
      rfl
  have harm₁ : ∀ x, h₀ - δ < x → x ≤ -h₀ → a + (x - h₀) ∈ Ioo (a - δ) a := fun x h1 h2 =>
    ⟨by linarith, by linarith⟩
  have harm₂ : ∀ x, X + h₀ ≤ x → x < X + δ - h₀ → b + (x - X + h₀) ∈ Ioo b (b + δ) := fun x h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hside' : ∀ x ∈ Icc h₀ (X - h₀), side x ∈ uIoo c d := fun x hx => by
    rcases sq_eq_one_iff.1 he with rfl | rfl
    · rw [uIoo_of_lt (by linarith)]
      exact ⟨by simp only [side]; linarith [hx.1], by simp only [side]; linarith [hx.2]⟩
    · rw [uIoo_of_gt (by linarith)]
      exact ⟨by simp only [side]; linarith [hx.2], by simp only [side]; linarith [hx.1]⟩
  have htrack : D.IsTrack (fun k r => k = i ∧ (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)) ∨
        k = j ∧ r ∈ uIoo c d)
      (φ '' {w | w m < 0 ∧ 0 < e * w (1 - m)} ∪
        φ' '' {w | e * w (1 - m') < 0 ∧ 0 < w m'}) f (h₀ - δ) (X + δ - h₀) := by
    refine ⟨fun x hx => (hloc x hx).1, fun x hx => (hloc x hx).2.1,
      fun x hx => (hloc x hx).2.2, fun x hx => ?_, fun x hx y hy hne heq => ?_⟩
    · rcases hclass x hx with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨i, _, .inl ⟨rfl, .inl (harm₁ x hx.1 h1)⟩, h2⟩
      · exact .inr ⟨.inl h2.1, h2.2⟩
      · exact .inl ⟨j, _, .inr ⟨rfl, hside' x h1⟩, h2⟩
      · exact .inr ⟨.inr h2.1, h2.2⟩
      · exact .inl ⟨i, _, .inl ⟨rfl, .inr (harm₂ x h1 hx.2)⟩, h2⟩
    -- two parameters at one point run along two places
    have himg : ∀ {k r z}, D.RunsAlong k r f z → f z ∈ D.image := fun hr =>
      hr.2.1 ▸ D.apply_mem_image _ (innerDomain_subset _ hr.1)
    have key : ∀ z ∈ Ioo (h₀ - δ) (X + δ - h₀), f z ∈ D.image → ∃ k r, D.RunsAlong k r f z ∧
        ((k = i ∧ r ∈ Ioo (a - δ) a ∧ r = a + (z - h₀)) ∨
          (k = i ∧ r ∈ Ioo b (b + δ) ∧ r = b + (z - X + h₀)) ∨
          (k = j ∧ r ∈ uIoo c d ∧ r = side z)) := fun z hz hD => by
      rcases hclass z hz with ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h2, .inl ⟨rfl, harm₁ z hz.1 h1, rfl⟩⟩
      · exact absurd hD h2
      · exact ⟨_, _, h2, .inr (.inr ⟨rfl, hside' z h1, rfl⟩)⟩
      · exact absurd hD h2
      · exact ⟨_, _, h2, .inr (.inl ⟨rfl, harm₂ z h1 hz.2, rfl⟩)⟩
    have hxD : f x ∈ D.image := by
      by_contra hout
      rcases hclass x hx with ⟨-, h⟩ | ⟨hx1, hC, -⟩ | ⟨-, h⟩ | ⟨hx1, hC, -⟩ | ⟨-, h⟩
      · exact hout (himg h)
      · rcases hclass y hy with ⟨-, h⟩ | ⟨hy1, -, -⟩ | ⟨-, h⟩ | ⟨-, hC', -⟩ | ⟨-, h⟩
        · exact hout (heq ▸ himg h)
        · obtain ⟨x1, x2⟩ := abs_lt.1 hx1
          obtain ⟨y1, y2⟩ := abs_lt.1 hy1
          refine hne (hγi (hI x hx.1.le (by linarith)) (hI y hy.1.le (by linarith)) ?_)
          rw [← f₁ x (by linarith), ← f₁ y (by linarith), heq]
        · exact hout (heq ▸ himg h)
        · exact disjoint_left.1 hdis (image_subset_range _ _ hC)
            (heq ▸ image_subset_range _ _ hC')
        · exact hout (heq ▸ himg h)
      · exact hout (himg h)
      · rcases hclass y hy with ⟨-, h⟩ | ⟨-, hC', -⟩ | ⟨-, h⟩ | ⟨hy1, -, -⟩ | ⟨-, h⟩
        · exact hout (heq ▸ himg h)
        · exact disjoint_left.1 hdis (heq ▸ image_subset_range _ _ hC')
            (image_subset_range _ _ hC)
        · exact hout (heq ▸ himg h)
        · obtain ⟨x1, x2⟩ := abs_lt.1 hx1
          obtain ⟨y1, y2⟩ := abs_lt.1 hy1
          refine hne (sub_left_injective (hγi' (hI' x (by linarith) hx.2.le)
            (hI' y (by linarith) hy.2.le) ?_))
          rw [← f₃ x (by linarith), ← f₃ y (by linarith), heq]
        · exact hout (heq ▸ himg h)
      · exact hout (himg h)
    obtain ⟨k, r, hr, hk⟩ := key x hx hxD
    obtain ⟨l, w, hw, hl⟩ := key y hy (heq ▸ hxD)
    refine ⟨k, r, l, w, ?_, ?_, hr, hw, fun ⟨hkl, z, hz⟩ => hne ?_⟩
    · rcases hk with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      exacts [.inl ⟨h1, .inl h2⟩, .inl ⟨h1, .inr h2⟩, .inr ⟨h1, h2⟩]
    · rcases hl with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      exacts [.inl ⟨h1, .inl h2⟩, .inl ⟨h1, .inr h2⟩, .inr ⟨h1, h2⟩]
    have hcd : |d - c| < 1 := by
      rw [hd, add_sub_cancel_left, abs_mul, he', one_mul, abs_of_nonneg (by linarith)]
      exact hL₁
    have hu : ∀ {p p' : ℝ}, p ∈ uIoo c d → p' ∈ uIoo c d → |p' - p| < 1 := fun hp hp' =>
      (abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hp'))).trans_lt hcd
    rcases hk with ⟨rfl, hr', rk⟩ | ⟨rfl, hr', rk⟩ | ⟨rfl, hr', rk⟩ <;>
      rcases hl with ⟨hl', hw', wl⟩ | ⟨hl', hw', wl⟩ | ⟨hl', hw', wl⟩
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hr'.1, hr'.2, hw'.1, hw'.2])
      simp at hz; linarith
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hr'.1, hr'.2, hw'.1, hw'.2])
      simp at hz; linarith [hr'.2, hw'.1]
    · exact absurd hz (hsep (hkl.trans hl') r (.inl hr') w (Ioo_subset_Icc_self hw') z)
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hr'.1, hr'.2, hw'.1, hw'.2])
      simp at hz; linarith [hr'.1, hw'.2]
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hr'.1, hr'.2, hw'.1, hw'.2])
      simp at hz; linarith
    · exact absurd hz (hsep (hkl.trans hl') r (.inr hr') w (Ioo_subset_Icc_self hw') z)
    · exact absurd (show r = w + ((-z : ℤ) : ℝ) by push_cast; linarith)
        (hsep (hl'.symm.trans hkl.symm) w (.inl hw') r (Ioo_subset_Icc_self hr') (-z))
    · exact absurd (show r = w + ((-z : ℤ) : ℝ) by push_cast; linarith)
        (hsep (hl'.symm.trans hkl.symm) w (.inr hw') r (Ioo_subset_Icc_self hr') (-z))
    · obtain rfl := eq_zero_of_add_eq hz (hu hr' hw')
      simp only [Int.cast_zero, add_zero, side] at hz rk wl
      have : x + h₀ = y + h₀ := mul_left_cancel₀ he0 (by linarith)
      linarith
  obtain ⟨q, hq, hqp, hqq, hqv⟩ := htrack.exists_reparam (show h₀ - δ < X + δ - h₀ by linarith)
    (show a - δ < b + δ by linarith)
  refine ⟨q, hq, ?_, ?_, fun x₀ hrun => ?_⟩
  · filter_upwards [hqp, Ioo_mem_nhds (show a - δ - h₀ < a - δ by linarith)
      (show a - δ < a - 2 * h₀ by linarith)] with u hu hu'
    rw [hu, f₁ _ (by linarith [hu'.2]), hγ₁ _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
    congr 1; ring
  · filter_upwards [hqq, Ioo_mem_nhds (show b + 2 * h₀ < b + δ by linarith)
      (show b + δ < b + δ + h₀ by linarith)] with u hu hu'
    rw [hu, f₃ _ (by linarith [hu'.1]), hγ₂' _ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩]
    congr 1; ring
  · -- the two windows lie in the component
    have hc : Joined x₀ ⟨φ 0, W.isPlanarWindow.mem_freePoints 0⟩ := by
      obtain ⟨_, hj⟩ := hrun.2 c left_mem_uIcc
      convert hj using 2
      exact W.symm.apply_zero
    have hd' : Joined x₀ ⟨φ' 0, W'.isPlanarWindow.mem_freePoints 0⟩ := by
      obtain ⟨_, hj⟩ := hrun.2 d right_mem_uIcc
      convert hj using 2
      exact W'.symm.apply_zero
    have hr : RunsIn x₀ f (Icc (h₀ - δ) (X + δ - h₀)) := by
      refine RunsIn.of_joined (fun x hx => (hloc x hx).1.continuousAt.continuousWithinAt)
        isPreconnected_Icc (fun x hx => (hloc x hx).2.2) (left_mem_Icc.2 (by linarith)) ?_
      obtain ⟨w, hw⟩ := (hγv _ (hI (h₀ - δ) le_rfl (by linarith))).2
      convert W.joined hc w using 2
      rw [f₁ _ (by linarith), hw]
    obtain ⟨hr', hv⟩ := hqv x₀ hr
    refine ⟨hr', hv.trans ?_⟩
    set lo := h₀ - δ
    set hi := X + δ - h₀
    have hp₁ : δ / 2 ∈ Icc lo hi := ⟨by linarith, by linarith⟩
    have hp₂ : X - δ / 2 ∈ Icc lo hi := ⟨by linarith, by linarith⟩
    have hlo : lo ∈ Icc lo hi := left_mem_Icc.2 (by linarith)
    have hhi : hi ∈ Icc lo hi := right_mem_Icc.2 (by linarith)
    have u₁ : uIcc lo (δ / 2) = Icc lo (δ / 2) := uIcc_of_le (by linarith)
    have u₂ : uIcc (δ / 2) (X - δ / 2) = Icc (δ / 2) (X - δ / 2) := uIcc_of_le (by linarith)
    have u₃ : uIcc (X - δ / 2) hi = Icc (X - δ / 2) hi := uIcc_of_le (by linarith)
    have v₁ : segmentValue x₀ f lo (δ / 2) = segmentValue x₀ (D.curve i) (a - δ) a *
        segmentValue x₀ (D.curve j) c (side (δ / 2)) := by
      refine W.segmentValue_eq_mul hc (hr.mono (uIcc_subset_Icc hlo hp₁)) (fun x hx => ?_)
        (by rw [abs_lt]; constructor <;> linarith) ?_ ?_ (f₂ _ ⟨by linarith, by linarith⟩)
      · rw [u₁] at hx
        rw [f₁ x (by linarith [hx.2])]
        exact (hγv x (hI x hx.1 (by linarith [hx.2]))).2
      · simp only [side, add_sub_cancel_left, abs_mul, he', one_mul]
        rw [abs_lt]; constructor <;> linarith
      · rw [f₁ _ (by linarith), hγ₁ _ ⟨by linarith, by linarith⟩]
        congr 1; ring
    have v₂ : segmentValue x₀ f (δ / 2) (X - δ / 2) =
        segmentValue x₀ (D.curve j) (side (δ / 2)) (side (X - δ / 2)) := by
      have hcd : uIcc c d = Icc (min c d) (max c d) := rfl
      have hs : MapsTo side (uIcc (δ / 2) (X - δ / 2)) (Icc (min c d) (max c d)) := fun x hx => by
        rw [u₂] at hx
        exact hmem x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← segmentValue_comp min_le_max hrun (by fun_prop) hs]
      refine (segmentValue_congr (hr.mono (uIcc_subset_Icc hp₁ hp₂)) fun x hx => ?_).symm
      rw [u₂] at hx
      exact f₂ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have v₃ : segmentValue x₀ f (X - δ / 2) hi = segmentValue x₀ (D.curve j) (side (X - δ / 2)) d *
        segmentValue x₀ (D.curve i) b (b + δ) := by
      refine W'.symm.segmentValue_eq_mul hd' (hr.mono (uIcc_subset_Icc hp₂ hhi)) (fun x hx => ?_)
        ?_ (by rw [abs_lt]; constructor <;> linarith) (f₂ _ ⟨by linarith, by linarith⟩) ?_
      · rw [u₃] at hx
        rw [f₃ x (by linarith [hx.1])]
        exact (hγv' _ (hI' x (by linarith [hx.1]) hx.2)).2
      · rw [show side (X - δ / 2) - d = -(e * (h₀ + δ / 2)) by simp only [side, hd, X]; ring,
          abs_neg, abs_mul, he', one_mul, abs_lt]
        constructor <;> linarith
      · rw [f₃ _ (by linarith), hγ₂' _ ⟨by linarith, by linarith⟩]
        congr 1; ring
    have m₁ := segmentValue_mul hlo hp₁ hhi hr
    have m₂ := segmentValue_mul hp₁ hp₂ hhi hr
    rw [← m₁, ← m₂, v₁, v₂, v₃]
    have hs₁ : side (δ / 2) ∈ Icc (min c d) (max c d) := hmem _ ⟨by linarith, by linarith⟩
    have hs₂ : side (X - δ / 2) ∈ Icc (min c d) (max c d) := hmem _ ⟨by linarith, by linarith⟩
    have hc' : c ∈ Icc (min c d) (max c d) := left_mem_uIcc
    have hd'' : d ∈ Icc (min c d) (max c d) := right_mem_uIcc
    rw [← segmentValue_mul hc' hs₁ hd'' hrun, ← segmentValue_mul hs₁ hs₂ hd'' hrun]
    simp only [mul_assoc]

end Canon.MarkedSurface.CurveDiagram
