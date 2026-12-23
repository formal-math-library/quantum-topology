/-
A rising ribbon of the picture of the S-move as a graph over the height.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Sheared
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# Rising ribbons as graphs

A ribbon whose height increases is the graph of a smooth path of the plane over the heights, also
a little beyond both ends; if the horizontal part of its framing, taken along the velocity, points
to the front, the framing can be written `(1, w, 0)`.

## Main results

* `BordismPresentation.ModularFunctor.exists_heightGraph`: the graph and its framing.
-/

open scoped ContDiff Topology
open Set Filter Function CategoryTheory RibbonGraphB

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- **A rising ribbon is a graph over the height**, framed by `(1, w, 0)` when its framing points
to the front, with `w = 0` where that is the framing up to the velocity. -/
theorem exists_heightGraph {C : Type u} [Category.{v} C] {a b : ℝ} (hab : a < b)
    {g ν : ℝ → ℝ × ℝ × ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) (hν : ContDiffOn ℝ ∞ ν U)
    (hrise : ∀ s ∈ Icc a b, 0 < (deriv g s).2.2)
    (hfront : ∀ s ∈ Icc a b, 0 < (ν s).1 - (ν s).2.2 / (deriv g s).2.2 * (deriv g s).1) :
    ∃ η > (0 : ℝ), ∃ (p : ℝ → ℝ × ℝ) (w : ℝ → ℝ),
      ContDiffOn ℝ ∞ p (Ioo ((g a).2.2 - η) ((g b).2.2 + η)) ∧
      ContDiffOn ℝ ∞ w (Ioo ((g a).2.2 - η) ((g b).2.2 + η)) ∧
      (∀ s ∈ Icc a b, ∀ᶠ r in 𝓝 s, p (g r).2.2 = ((g r).1, (g r).2.1)) ∧
      (∀ s ∈ Icc a b, HasFrontFraming g ν s → w (g s).2.2 = 0) ∧
      ∀ (σ : ℝ) (X : C), curveFigureOn (Icc a b) g ν σ X =
        curveFigureOn (Icc (g a).2.2 (g b).2.2) (fun t => ((p t).1, (p t).2, t))
          (fun t => (1, w t, 0)) σ X := by
  set T : ℝ → ℝ := fun s => (g s).2.2
  set k : ℝ → ℝ := fun s => (ν s).1 - (ν s).2.2 / (deriv g s).2.2 * (deriv g s).1
  have hdg : ContDiffOn ℝ ∞ (deriv g) U := hg.deriv_of_isOpen hU (by simp)
  -- a larger interval on which the ribbon rises to the front
  have hO₀ : IsOpen (U ∩ (fun s => (deriv g s).2.2) ⁻¹' Ioi 0) :=
    hdg.continuousOn.snd.snd.isOpen_inter_preimage hU isOpen_Ioi
  have hk₀ : ContDiffOn ℝ ∞ k (U ∩ (fun s => (deriv g s).2.2) ⁻¹' Ioi 0) :=
    (hν.fst.mono inter_subset_left).sub (((hν.snd.snd.mono inter_subset_left).div
      (hdg.snd.snd.mono inter_subset_left) fun s hs => (ne_of_gt hs.2)).mul
        (hdg.fst.mono inter_subset_left))
  set O := (U ∩ (fun s => (deriv g s).2.2) ⁻¹' Ioi 0) ∩ k ⁻¹' Ioi 0
  have hO : IsOpen O := hk₀.continuousOn.isOpen_inter_preimage hO₀ isOpen_Ioi
  have hIO : Icc a b ⊆ O := fun s hs => ⟨⟨hsub hs, hrise s hs⟩, hfront s hs⟩
  obtain ⟨d, hd, hda⟩ := Metric.isOpen_iff.1 hO a (hIO (left_mem_Icc.2 hab.le))
  obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.1 hO b (hIO (right_mem_Icc.2 hab.le))
  set W := Ioo (a - d) (b + e)
  have hWO : W ⊆ O := fun s hs => by
    rcases lt_or_ge s a with h | h
    · exact hda (Real.ball_eq_Ioo a d ▸ ⟨hs.1, by linarith⟩)
    rcases le_or_gt s b with h' | h'
    · exact hIO ⟨h, h'⟩
    · exact heb (Real.ball_eq_Ioo b e ▸ ⟨by linarith, hs.2⟩)
  have hWU : W ⊆ U := fun s hs => (hWO hs).1.1
  have hgd : ∀ s ∈ W, DifferentiableAt ℝ g s := fun s hs =>
    (hg.contDiffAt (hU.mem_nhds (hWU hs))).differentiableAt (by simp)
  have hT : ∀ s ∈ W, HasDerivAt T (deriv g s).2.2 s := fun s hs =>
    (hgd s hs).hasDerivAt.snd.snd
  have hTs : ContDiffOn ℝ ∞ T W := hg.snd.snd.mono hWU
  have hmono : StrictMonoOn T W :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hTs.continuousOn fun s hs => by
      rw [interior_Ioo] at hs
      rw [(hT s hs).deriv]
      exact (hWO hs).1.2
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hTs
    hmono.injOn fun s hs => by
      have hc : (deriv g s).2.2 ≠ 0 := ne_of_gt (hWO hs).1.2
      rw [(hT s hs).hasFDerivAt.fderiv]
      exact ⟨fun x y h => by simpa [hc] using h,
        fun y => ⟨y / (deriv g s).2.2, by simp [div_mul_cancel₀ y hc]⟩⟩
  set σi := invFunOn T W
  have hleft : ∀ s ∈ W, σi (T s) = s := fun s hs => hmono.injOn.leftInvOn_invFunOn hs
  have hmem : ∀ t ∈ T '' W, σi t ∈ W := fun t ht => invFunOn_mem ht
  -- the margins
  have ha' : a - d / 2 ∈ W := ⟨by linarith, by linarith⟩
  have hb' : b + e / 2 ∈ W := ⟨by linarith, by linarith⟩
  have haW : a ∈ W := ⟨by linarith, by linarith⟩
  have hbW : b ∈ W := ⟨by linarith, by linarith⟩
  have hla : T (a - d / 2) < T a := hmono ha' haW (by linarith)
  have hlb : T b < T (b + e / 2) := hmono hbW hb' (by linarith)
  set η := min (T a - T (a - d / 2)) (T (b + e / 2) - T b)
  have hIoo : Ioo (T a - η) (T b + η) ⊆ T '' W := fun t ht => by
    have hs : Icc (a - d / 2) (b + e / 2) ⊆ W := Icc_subset_Ioo (by linarith) (by linarith)
    refine image_mono hs (intermediate_value_Icc (by linarith) (hTs.continuousOn.mono hs) ?_)
    have h1 := min_le_left (T a - T (a - d / 2)) (T (b + e / 2) - T b)
    have h2 := min_le_right (T a - T (a - d / 2)) (T (b + e / 2) - T b)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set p : ℝ → ℝ × ℝ := fun t => ((g (σi t)).1, (g (σi t)).2.1)
  set w : ℝ → ℝ := fun t => ((ν (σi t)).2.1 -
    (ν (σi t)).2.2 / (deriv g (σi t)).2.2 * (deriv g (σi t)).2.1) / k (σi t)
  have hp : ContDiffOn ℝ ∞ p (T '' W) :=
    ((hg.fst.mono hWU).comp hinv hmem).prodMk ((hg.snd.fst.mono hWU).comp hinv hmem)
  have hw₀ : ContDiffOn ℝ ∞ (fun s => ((ν s).2.1 -
      (ν s).2.2 / (deriv g s).2.2 * (deriv g s).2.1) / k s) W :=
    ((hν.snd.fst.mono hWU).sub (((hν.snd.snd.mono hWU).div (hdg.snd.snd.mono hWU)
      fun s hs => (ne_of_gt (hWO hs).1.2)).mul (hdg.snd.fst.mono hWU))).div
        (hk₀.mono fun s hs => (hWO hs).1) fun s hs => ne_of_gt (hWO hs).2
  have hw : ContDiffOn ℝ ∞ w (T '' W) := hw₀.comp hinv hmem
  have hIW : Icc a b ⊆ W := Icc_subset_Ioo (by linarith) (by linarith)
  have hpg : ∀ s ∈ W, ∀ᶠ r in 𝓝 s, p (T r) = ((g r).1, (g r).2.1) := fun s hs =>
    (isOpen_Ioo.eventually_mem hs).mono fun r hr => by simp [p, hleft r hr]
  refine ⟨η, lt_min (by linarith) (by linarith), p, w, hp.mono hIoo, hw.mono hIoo,
    fun s hs => hpg s (hIW hs), fun s hs => ?_, fun σ X => ?_⟩
  · rintro ⟨c, -, m, hm⟩
    have h3 : (deriv g s).2.2 ≠ 0 := ne_of_gt (hrise s hs)
    show w (T s) = 0
    simp only [w, hleft s (hIW hs), hm, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul, mul_zero, zero_add, mul_div_cancel_right₀ m h3, sub_self, zero_div]
  have hgraph : ∀ t ∈ T '' W,
      DifferentiableAt ℝ (fun t => ((p t).1, (p t).2, t)) t := fun t ht => by
    have h := (hp.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)
    exact h.fst.prodMk (h.snd.prodMk differentiableAt_id)
  refine curveFigureOn_eq_of_forwards hab.le (hTs.continuousOn.mono hIW)
    (fun t ht => hgraph t ?_) (fun s hs => ⟨(hT s (hIW hs)).differentiableAt,
      by rw [(hT s (hIW hs)).deriv]; exact hrise s hs⟩)
    (fun s hs => ?_) (fun s hs => ?_) σ X
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab.le (hTs.continuousOn.mono hIW) ht
    exact mem_image_of_mem T (hIW hs)
  · filter_upwards [hpg s (hIW hs)] with r hr
    simp [Function.comp_apply, hr, T]
  · have h3 : (deriv g s).2.2 ≠ 0 := ne_of_gt (hrise s hs)
    have hk : k s ≠ 0 := ne_of_gt (hfront s hs)
    refine ⟨k s, hfront s hs, (ν s).2.2, ?_⟩
    have hc := (((hgraph _ (mem_image_of_mem T (hIW hs))).hasDerivAt.scomp s
      (hT s (hIW hs))).congr_of_eventuallyEq (f₁ := g) (by
        filter_upwards [hpg s (hIW hs)] with r hr
        simp [Function.comp_apply, hr, T])).deriv
    obtain ⟨c1, c2, c3⟩ : _ ∧ _ ∧ _ := ⟨congrArg (fun q : ℝ × ℝ × ℝ => q.1) hc,
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hc, congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hc⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at c1 c2 c3
    set D := deriv (fun t => ((p t).1, (p t).2, t)) (T s)
    have d3 : D.2.2 = 1 := mul_left_cancel₀ h3 (by rw [mul_one]; exact c3.symm)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [w, k, hleft s (hIW hs), Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, d3]
    · rw [c1]
      field_simp
      ring
    · rw [mul_div_cancel₀ _ (by simpa [k] using hk), c2]
      field_simp
      ring
    · ring

end BordismPresentation.ModularFunctor

end
