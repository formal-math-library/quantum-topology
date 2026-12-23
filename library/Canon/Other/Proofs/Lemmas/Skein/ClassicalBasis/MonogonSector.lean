import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.MonogonCorner
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The sector of a monogon at its corner

Near its marked point the edge of a monogon consists of two polar graphs. The disc is the closed
sector between them: at a boundary point the one away from the boundary, otherwise one of the two.
With the angle stretched onto a half turn this gives sector coordinates at the corner.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {m : S.carrier}

lemma re_argPoint (r θ : ℝ) : (argPoint r θ).re = r * Real.cos θ := by
  simp [argPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

lemma arg_argPoint {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) : (argPoint r θ).arg = θ := by
  rw [argPoint, Circle.coe_exp, Complex.exp_mul_I, Complex.real_smul]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

lemma mul_argPoint (r θ θ' : ℝ) :
    argPoint r θ * (Circle.exp θ' : ℂ) = argPoint r (θ + θ') := by
  rw [argPoint, argPoint, Circle.exp_add, Circle.coe_mul, smul_mul_assoc]

/-- Near the ray of angle `θ₀` the angle is the imaginary part of a logarithm. -/
lemma eventually_log_im_eq {α : Type*} {l : Filter α} {r θ : α → ℝ} {θ₀ : ℝ}
    (hr : ∀ᶠ x in l, 0 < r x) (hθ : Tendsto θ l (𝓝 θ₀)) :
    ∀ᶠ x in l, (Complex.log (argPoint (r x) (θ x) * (Circle.exp (-θ₀) : ℂ))).im + θ₀ = θ x := by
  have h : ∀ᶠ x in l, θ x + -θ₀ ∈ Ioo (-π) π := by
    refine (hθ.add_const (-θ₀)).eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [add_neg_cancel]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  filter_upwards [hr, h] with x hx hθx
  rw [mul_argPoint, Complex.log_im, arg_argPoint hx (Ioo_subset_Ioc_self hθx)]
  ring

lemma re_add_nonneg_argPoint {R : ℝ} (hR : IsChartRadius m R) {r θ : ℝ} (hr : r ∈ Icc 0 R)
    (hθ : cornerHeight m = 0 → θ ∈ Icc (-(π / 2)) (π / 2)) :
    0 ≤ (argPoint r θ).re + cornerHeight m := by
  rcases (cornerHeight_nonneg m).eq_or_lt with h | h
  · rw [← h, add_zero, re_argPoint]
    exact mul_nonneg hr.1 (Real.cos_nonneg_of_mem_Icc (hθ h.symm))
  · have h1 := Complex.abs_re_le_norm (argPoint r θ)
    rw [norm_argPoint, abs_of_nonneg hr.1] at h1
    linarith [neg_abs_le (argPoint r θ).re, hr.2, hR.2.1 h]

lemma re_add_pos_argPoint {R : ℝ} (hR : IsChartRadius m R) {r θ : ℝ} (hr : r ∈ Ioc 0 R)
    (hθ : cornerHeight m = 0 → θ ∈ Ioo (-(π / 2)) (π / 2)) :
    0 < (argPoint r θ).re + cornerHeight m := by
  rcases (cornerHeight_nonneg m).eq_or_lt with h | h
  · rw [← h, add_zero, re_argPoint]
    exact mul_pos hr.1 (Real.cos_pos_of_mem_Ioo (hθ h.symm))
  · have h1 := Complex.abs_re_le_norm (argPoint r θ)
    rw [norm_argPoint, abs_of_pos hr.1] at h1
    linarith [neg_abs_le (argPoint r θ).re, hr.2, hR.2.1 h]

/-- In the closed half plane a point has its angle in the closed half turn. -/
lemma arg_mem_of_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : z.arg ∈ Icc (-(π / 2)) (π / 2) :=
  abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h)

/-- Two angle functions whose graphs make up a set near `m`. -/
structure IsEdgeAngles (m : S.carrier) (C : Set S.carrier) (R : ℝ) (a b : ℝ → ℝ) : Prop where
  isChartRadius : IsChartRadius m R
  contDiffOn_fst : ContDiffOn ℝ ∞ a (Icc 0 R)
  contDiffOn_snd : ContDiffOn ℝ ∞ b (Icc 0 R)
  lt : ∀ r ∈ Icc 0 R, a r < b r
  lt_add : ∀ r ∈ Icc 0 R, b r < a r + 2 * π
  mem_Ioo : cornerHeight m = 0 → ∀ r ∈ Icc 0 R, -(π / 2) < a r ∧ b r < π / 2
  mem_iff : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re + cornerHeight m →
    (cornerInv m z ∈ C ↔ z = argPoint ‖z‖ (a ‖z‖) ∨ z = argPoint ‖z‖ (b ‖z‖))

namespace IsEdgeAngles

variable {C : Set S.carrier} {R : ℝ} {a b : ℝ → ℝ} (h : IsEdgeAngles m C R a b)
include h

lemma mono {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : IsEdgeAngles m C r a b where
  isChartRadius := h.isChartRadius.mono hr hrR
  contDiffOn_fst := h.contDiffOn_fst.mono (Icc_subset_Icc_right hrR)
  contDiffOn_snd := h.contDiffOn_snd.mono (Icc_subset_Icc_right hrR)
  lt s hs := h.lt s (Icc_subset_Icc_right hrR hs)
  lt_add s hs := h.lt_add s (Icc_subset_Icc_right hrR hs)
  mem_Ioo hm s hs := h.mem_Ioo hm s (Icc_subset_Icc_right hrR hs)
  mem_iff z hz := h.mem_iff z (hz.trans hrR)

/-- The other sector at an interior point. -/
lemma swap (hm : 0 < cornerHeight m) : IsEdgeAngles m C R b fun r => a r + 2 * π where
  isChartRadius := h.isChartRadius
  contDiffOn_fst := h.contDiffOn_snd
  contDiffOn_snd := h.contDiffOn_fst.add contDiffOn_const
  lt r hr := h.lt_add r hr
  lt_add r hr := by linarith [h.lt r hr]
  mem_Ioo hm' := absurd hm' hm.ne'
  mem_iff z hz hz' := by
    rw [h.mem_iff z hz hz', or_comm]
    have := argPoint_add_int_mul ‖z‖ (a ‖z‖) 1
    simp only [Int.cast_one, one_mul] at this
    rw [this]

lemma notMem {r θ : ℝ} (hr : r ∈ Ioc 0 R) (hθ : cornerHeight m = 0 → θ ∈ Icc (-(π / 2)) (π / 2))
    (hna : ∀ k : ℤ, θ ≠ a r + k * (2 * π)) (hnb : ∀ k : ℤ, θ ≠ b r + k * (2 * π)) :
    cornerInv m (argPoint r θ) ∉ C := by
  rw [h.mem_iff _ (by rw [norm_argPoint, abs_of_pos hr.1]; exact hr.2)
    (re_add_nonneg_argPoint h.isChartRadius (Ioc_subset_Icc_self hr) hθ)]
  simp only [norm_argPoint, abs_of_pos hr.1]
  rintro (he | he) <;> obtain ⟨-, k, hk⟩ := (argPoint_eq_iff hr.1 hr.1.le).1 he.symm
  exacts [hna k hk, hnb k hk]

/-- Strictly between the two graphs there are no points of the set. -/
lemma notMem_of_mem_Ioo {r θ : ℝ} (hr : r ∈ Ioc 0 R) (hθ : θ ∈ Ioo (a r) (b r)) :
    cornerInv m (argPoint r θ) ∉ C := by
  have hr' := Ioc_subset_Icc_self hr
  have := h.lt_add r hr'
  refine h.notMem hr (fun hm => ⟨by linarith [(h.mem_Ioo hm r hr').1, hθ.1],
    by linarith [(h.mem_Ioo hm r hr').2, hθ.2]⟩) (fun k hk => ?_) fun k hk => ?_
  · have h1 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith [hθ.1]) Real.two_pi_pos.le
    have h2 : (k : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
    norm_cast at h1 h2
    omega
  · have h1 : (k : ℝ) < 0 := by nlinarith [hθ.2, Real.pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [hθ.1, Real.pi_pos]
    norm_cast at h1 h2
    omega

end IsEdgeAngles

/-- Angles over a family of intervals. -/
def angleMap (c d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := c p.1 + p.2 * (d p.1 - c p.1)

section Disc

variable {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- A connected set off the edge of a disc lies inside or outside. -/
lemma subset_openDisc_or_disjoint (hf : IsEmbedding f) {X : Set S.carrier} (hX : IsPreconnected X)
    (hXC : Disjoint X (f '' {z | ‖(z : ℂ)‖ = 1})) :
    X ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∨ Disjoint X (range f) := by
  refine (hX.subset_or_subset (isOpen_openDisc hf)
    (isCompact_range hf.continuous).isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) fun x hx => ?_).imp_right
    subset_compl_iff_disjoint_right.1
  refine (em (x ∈ range f)).imp_left fun hmem => ?_
  rw [range_disc_eq] at hmem
  exact hmem.resolve_right (Set.disjoint_left.1 hXC hx)

variable {R : ℝ} {a b : ℝ → ℝ}

/-- A sector without edge points lies inside the disc or outside. -/
lemma sector_subset_or (hf : IsEmbedding f) (hR : IsChartRadius m R) {c d : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 R)) (hd : ContinuousOn d (Icc 0 R)) {I : Set ℝ}
    (hI : IsPreconnected I)
    (hdom : ∀ p ∈ Ioc 0 R ×ˢ I, cornerHeight m = 0 → angleMap c d p ∈ Icc (-(π / 2)) (π / 2))
    (hC : ∀ p ∈ Ioc 0 R ×ˢ I,
      cornerInv m (argPoint p.1 (angleMap c d p)) ∉ f '' {z | ‖(z : ℂ)‖ = 1}) :
    (∀ p ∈ Ioc 0 R ×ˢ I,
        cornerInv m (argPoint p.1 (angleMap c d p)) ∈ f '' {z | ‖(z : ℂ)‖ < 1}) ∨
      ∀ p ∈ Ioc 0 R ×ˢ I, cornerInv m (argPoint p.1 (angleMap c d p)) ∉ range f := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ => cornerInv m (argPoint p.1 (angleMap c d p)))
      (Ioc 0 R ×ˢ I) := by
    refine ((PlaneCoords.chart m (.refl ℝ _)).contMDiffOn_invFun.continuousOn.comp
      Complex.orthonormalBasisOneI.repr.continuous.continuousOn fun z hz =>
        hR.2.2 z hz.1 hz.2 : ContinuousOn (cornerInv m)
          {z | ‖z‖ ≤ R ∧ 0 ≤ z.re + cornerHeight m}).comp ?_ fun p hp => ⟨?_, ?_⟩
    · have hc' := hc.comp continuous_fst.continuousOn fun p (hp : p ∈ Ioc 0 R ×ˢ I) =>
        Ioc_subset_Icc_self hp.1
      have hd' := hd.comp continuous_fst.continuousOn fun p (hp : p ∈ Ioc 0 R ×ˢ I) =>
        Ioc_subset_Icc_self hp.1
      exact contDiff_argPoint.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (hc'.add (continuous_snd.continuousOn.mul (hd'.sub hc'))))
    · rw [norm_argPoint, abs_of_pos hp.1.1]; exact hp.1.2
    · exact re_add_nonneg_argPoint hR (Ioc_subset_Icc_self hp.1) (hdom p hp)
  have hX := (isPreconnected_Ioc (a := (0 : ℝ)) (b := R)).prod hI
  rcases subset_openDisc_or_disjoint hf (hX.image _ hcont)
    (Set.disjoint_left.2 (by rintro _ ⟨p, hp, rfl⟩; exact hC p hp)) with h | h
  · exact .inl fun p hp => h (mem_image_of_mem _ hp)
  · exact .inr fun p hp => Set.disjoint_left.1 h (mem_image_of_mem _ hp)

/-- The disc between two graphs is the sector between them. -/
def IsDiscSector (m : S.carrier) (f : closedBall (0 : ℂ) 1 → S.carrier) (R : ℝ) (a b : ℝ → ℝ) :
    Prop :=
  IsEdgeAngles m (f '' {z | ‖(z : ℂ)‖ = 1}) R a b ∧
    ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re + cornerHeight m →
      (cornerInv m z ∈ range f ↔ ∃ θ ∈ Icc (a ‖z‖) (b ‖z‖), z = argPoint ‖z‖ θ)

lemma IsDiscSector.mono (h : IsDiscSector m f R a b) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IsDiscSector m f r a b :=
  ⟨h.1.mono hr hrR, fun z hz => h.2 z (hz.trans hrR)⟩

/-- One sector at an edge point is the disc there. -/
theorem exists_isDiscSector (hf : IsEmbedding f)
    (h : IsEdgeAngles m (f '' {z | ‖(z : ℂ)‖ = 1}) R a b) :
    ∃ c d, IsDiscSector m f R c d := by
  set C := f '' {z | ‖(z : ℂ)‖ = 1}
  have hR := h.isChartRadius
  have hmC : m ∈ C := by
    have h0 := (h.mem_iff 0 (by simpa using hR.1.le)
      (by simpa using cornerHeight_nonneg m)).2 (.inl (by simp))
    rwa [cornerInv_zero] at h0
  -- a point of the open disc near `m`
  obtain ⟨_, ⟨z₀, ⟨hz₀R, hz₀h⟩, rfl⟩, hz₀⟩ := mem_closure_iff_nhds.1 (edge_subset_closure hf hmC) _
    (IsChartRadius.image_mem_nhds (m := m) hR.1)
  have hz₀C : cornerInv m z₀ ∉ C := Set.disjoint_left.1 (disjoint_openDisc_edge hf) hz₀
  have hz₀0 : 0 < ‖z₀‖ := norm_pos_iff.2 fun e => hz₀C (by rw [e, cornerInv_zero]; exact hmC)
  have inside : ∀ {a' b' : ℝ → ℝ}, IsEdgeAngles m C R a' b' →
      (∀ r ∈ Ioc 0 R, ∀ θ ∈ Ioo (a' r) (b' r),
          cornerInv m (argPoint r θ) ∈ f '' {z | ‖(z : ℂ)‖ < 1}) ∨
        ∀ r ∈ Ioc 0 R, ∀ θ ∈ Ioo (a' r) (b' r), cornerInv m (argPoint r θ) ∉ range f := by
    intro a' b' h'
    have key : ∀ r ∈ Ioc 0 R, ∀ θ ∈ Ioo (a' r) (b' r), ∃ t ∈ Ioo (0 : ℝ) 1,
        angleMap a' b' (r, t) = θ := fun r hr θ hθ => by
      have hlt := sub_pos.2 (h'.lt r (Ioc_subset_Icc_self hr))
      refine ⟨(θ - a' r) / (b' r - a' r), ⟨div_pos (sub_pos.2 hθ.1) hlt,
        (div_lt_one hlt).2 (by linarith [hθ.2])⟩, ?_⟩
      rw [angleMap, div_mul_cancel₀ _ hlt.ne', add_sub_cancel]
    have hmem : ∀ p ∈ Ioc 0 R ×ˢ Ioo (0 : ℝ) 1,
        angleMap a' b' p ∈ Ioo (a' p.1) (b' p.1) := fun p hp => by
      have hlt := sub_pos.2 (h'.lt p.1 (Ioc_subset_Icc_self hp.1))
      exact ⟨by rw [angleMap]; nlinarith [hp.2.1], by rw [angleMap]; nlinarith [hp.2.2]⟩
    refine (sector_subset_or hf hR h'.contDiffOn_fst.continuousOn h'.contDiffOn_snd.continuousOn
      isPreconnected_Ioo (fun p hp hm => ?_) fun p hp => h'.notMem_of_mem_Ioo hp.1 (hmem p hp)).imp
      ?_ ?_
    · have := h'.mem_Ioo hm p.1 (Ioc_subset_Icc_self hp.1)
      exact ⟨by linarith [(hmem p hp).1], by linarith [(hmem p hp).2]⟩
    all_goals
      intro hall r hr θ hθ
      obtain ⟨t, ht, rfl⟩ := key r hr θ hθ
      exact hall (r, t) ⟨hr, ht⟩
  -- the criterion
  have finish : ∀ {a' b' : ℝ → ℝ}, IsEdgeAngles m C R a' b' →
      (∀ r ∈ Ioc 0 R, ∀ θ ∈ Ioo (a' r) (b' r),
          cornerInv m (argPoint r θ) ∈ f '' {z | ‖(z : ℂ)‖ < 1}) →
      (∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.re + cornerHeight m → z ≠ 0 →
        (∃ θ ∈ Icc (a' ‖z‖) (b' ‖z‖), z = argPoint ‖z‖ θ) ∨ cornerInv m z ∉ range f) →
      IsDiscSector m f R a' b' := fun {a' b'} h' hin hout => by
    refine ⟨h', fun z hz hz' => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [cornerInv_zero]
      refine iff_of_true (image_subset_range _ _ hmC)
        ⟨a' ‖(0 : ℂ)‖, left_mem_Icc.2 (h'.lt _ ?_).le, by simp⟩
      simpa using hR.1.le
    refine ⟨fun hmem => (hout z hz hz' hz0).resolve_right (not_not.2 hmem), ?_⟩
    rintro ⟨θ, hθ, hzθ⟩
    rcases hθ.1.eq_or_lt with he | hlo
    · exact image_subset_range _ _ ((h'.mem_iff z hz hz').2 (.inl (he.symm ▸ hzθ)))
    rcases hθ.2.eq_or_lt with he | hhi
    · exact image_subset_range _ _ ((h'.mem_iff z hz hz').2 (.inr (he ▸ hzθ)))
    rw [hzθ]
    exact image_subset_range _ _ (hin _ ⟨norm_pos_iff.2 hz0, hz⟩ θ ⟨hlo, hhi⟩)
  rcases (cornerHeight_nonneg m).eq_or_lt with hm | hm
  · -- boundary: the outer sectors contain boundary points
    have hπ : ∀ r ∈ Icc 0 R, -(π / 2) < a r ∧ a r < b r ∧ b r < π / 2 := fun r hr =>
      ⟨(h.mem_Ioo hm.symm r hr).1, h.lt r hr, (h.mem_Ioo hm.symm r hr).2⟩
    have hout : ∀ r ∈ Ioc 0 R, ∀ θ ∈ Icc (-(π / 2)) (π / 2), θ ∉ Icc (a r) (b r) →
        cornerInv m (argPoint r θ) ∉ range f := by
      have hside : ∀ (c : ℝ → ℝ) (σ : ℝ), ContinuousOn c (Icc 0 R) → (σ = 1 ∨ σ = -1) →
          (∀ r ∈ Icc 0 R, -(π / 2) < σ * c r ∧ σ * c r < π / 2) →
          (∀ r ∈ Ioc 0 R, ∀ θ : ℝ, -(π / 2) ≤ σ * θ → σ * θ < σ * c r →
            cornerInv m (argPoint r θ) ∉ C) →
          ∀ r ∈ Ioc 0 R, ∀ θ : ℝ, -(π / 2) ≤ σ * θ → σ * θ < σ * c r →
            cornerInv m (argPoint r θ) ∉ range f := by
        intro c σ hc hσ hcI hnot r hr θ h1 h2
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        set e : ℝ → ℝ := fun _ => σ * -(π / 2)
        have hmem : ∀ p ∈ Ioc 0 R ×ˢ Ico (0 : ℝ) 1, -(π / 2) ≤ σ * angleMap e c p ∧
            σ * angleMap e c p < σ * c p.1 := fun p hp => by
          have hlt := (hcI p.1 (Ioc_subset_Icc_self hp.1)).1
          have e1 : σ * angleMap e c p = -(π / 2) + p.2 * (σ * c p.1 + π / 2) := by
            simp only [angleMap, e]
            linear_combination (-(π / 2) + p.2 * (π / 2)) * hσ2
          rw [e1]
          constructor <;> nlinarith [hp.2.1, hp.2.2]
        have h3 := sub_pos.2 (hcI r (Ioc_subset_Icc_self hr)).1
        have hdiv : ∃ t ∈ Ico (0 : ℝ) 1, angleMap e c (r, t) = θ := by
          refine ⟨(σ * θ + π / 2) / (σ * c r + π / 2), ⟨div_nonneg (by linarith) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          have e2 : c r - e r = σ * (σ * c r + π / 2) := by
            simp only [e]; linear_combination (-c r) * hσ2
          simp only [angleMap]
          rw [e2, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by linarith)]
          simp only [e]
          linear_combination θ * hσ2
        obtain ⟨t, ht, rfl⟩ := hdiv
        refine (sector_subset_or hf hR continuousOn_const hc isPreconnected_Ico (fun p hp _ => ?_)
          fun p hp => hnot p.1 hp.1 _ (hmem p hp).1 (hmem p hp).2).elim (fun hall => ?_)
          fun hall => hall (r, t) ⟨hr, ht⟩
        · obtain ⟨k1, k2⟩ := hmem p hp
          have k3 := (hcI p.1 (Ioc_subset_Icc_self hp.1)).2
          rcases hσ with rfl | rfl <;> constructor <;> linarith
        · refine absurd (openDisc_subset_interior hf (hall (r, 0) ⟨hr, left_mem_Ico.2 one_pos⟩))
            (hR.not_isInteriorPoint_cornerInv
              (by rw [norm_argPoint, abs_of_pos hr.1]; exact hr.2) ?_)
          rw [← hm, add_zero, re_argPoint]
          rcases hσ with rfl | rfl <;> simp [angleMap]
      intro r hr θ hθ hθn
      have hnk : ∀ {x : ℝ}, x ∈ Icc (-(π / 2)) (π / 2) → θ ≠ x →
          ∀ k : ℤ, θ ≠ x + k * (2 * π) := fun {x} hx hne k hk => by
        have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθ.2, hx.1, Real.pi_pos]
        have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [hθ.1, hx.2, Real.pi_pos]
        norm_cast at h1 h2
        obtain rfl : k = 0 := by omega
        exact hne (by simpa using hk)
      by_cases hlt : θ < a r
      · refine hside a 1 h.contDiffOn_fst.continuousOn (.inl rfl)
          (fun s hs => ⟨by linarith [hπ s hs], by linarith [hπ s hs]⟩) (fun s hs φ h1 h2 => ?_)
          r hr θ (by linarith [hθ.1]) (by linarith)
        rw [one_mul] at h1 h2
        obtain ⟨e1, e2, e3⟩ := hπ s (Ioc_subset_Icc_self hs)
        refine h.notMem hs (fun _ => ⟨h1, by linarith⟩) (fun k hk => ?_) fun k hk => ?_
        all_goals
          have hk1 : ((k : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
          have hk2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
          norm_cast at hk1 hk2
          omega
      · have hgt : b r < θ := lt_of_not_ge fun hle => hθn ⟨le_of_not_gt hlt, hle⟩
        refine hside b (-1) h.contDiffOn_snd.continuousOn (.inr rfl)
          (fun s hs => ⟨by linarith [hπ s hs], by linarith [hπ s hs]⟩) (fun s hs φ h1 h2 => ?_)
          r hr θ (by linarith [hθ.2]) (by linarith)
        obtain ⟨e1, e2, e3⟩ := hπ s (Ioc_subset_Icc_self hs)
        refine h.notMem hs (fun _ => ⟨by linarith, by linarith⟩) (fun k hk => ?_) fun k hk => ?_
        all_goals
          have hk1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
          have hk2 : ((0 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
          norm_cast at hk1 hk2
          omega
    have harg : ∀ z : ℂ, 0 ≤ z.re + cornerHeight m → z.arg ∈ Icc (-(π / 2)) (π / 2) := fun z hz =>
      arg_mem_of_re_nonneg (by rwa [← hm, add_zero] at hz)
    rcases inside h with hin | hex
    · refine ⟨a, b, finish h hin fun z hz hz' hz0 => ?_⟩
      by_cases hA : z.arg ∈ Icc (a ‖z‖) (b ‖z‖)
      · exact .inl ⟨_, hA, (argPoint_norm_arg z).symm⟩
      · exact .inr (by
          simpa [argPoint_norm_arg] using hout _ ⟨norm_pos_iff.2 hz0, hz⟩ _ (harg z hz') hA)
    · exfalso
      have hr₀ : ‖z₀‖ ∈ Ioc 0 R := ⟨hz₀0, hz₀R⟩
      have hrng : cornerInv m (argPoint ‖z₀‖ z₀.arg) ∈ range f := by
        rw [argPoint_norm_arg]; exact image_subset_range _ _ hz₀
      by_cases hA : z₀.arg ∈ Icc (a ‖z₀‖) (b ‖z₀‖)
      · rcases hA.1.eq_or_lt with he | hlo
        · exact hz₀C ((h.mem_iff z₀ hz₀R hz₀h).2 (.inl (he ▸ (argPoint_norm_arg z₀).symm)))
        rcases hA.2.eq_or_lt with he | hhi
        · exact hz₀C ((h.mem_iff z₀ hz₀R hz₀h).2 (.inr (he ▸ (argPoint_norm_arg z₀).symm)))
        exact hex _ hr₀ _ ⟨hlo, hhi⟩ hrng
      · exact hout _ hr₀ _ (harg z₀ hz₀h) hA hrng
  · -- interior
    have h' := h.swap hm
    have hcover : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → ∃ θ, z = argPoint ‖z‖ θ ∧
        (θ ∈ Ioo (a ‖z‖) (b ‖z‖) ∨ θ = a ‖z‖ ∨ θ = b ‖z‖ ∨
          θ ∈ Ioo (b ‖z‖) (a ‖z‖ + 2 * π)) := fun z hz0 hz => by
      set θ := toIcoMod Real.two_pi_pos (a ‖z‖) z.arg
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos (a ‖z‖) z.arg
      refine ⟨θ, ?_, ?_⟩
      · rw [show θ = z.arg + (-(toIcoDiv Real.two_pi_pos (a ‖z‖) z.arg) : ℤ) * (2 * π) by
          rw [← zsmul_eq_mul, neg_zsmul, ← sub_eq_add_neg]; rfl]
        rw [argPoint_add_int_mul, argPoint_norm_arg]
      · rcases lt_trichotomy θ (b ‖z‖) with hb | hb | hb
        · rcases hmem.1.eq_or_lt with ha | ha
          exacts [.inr (.inl ha.symm), .inl ⟨ha, hb⟩]
        · exact .inr (.inr (.inl hb))
        · exact .inr (.inr (.inr ⟨hb, hmem.2⟩))
    rcases inside h with hin | hex <;> rcases inside h' with hin' | hex'
    · exfalso
      refine range_notMem_nhds hf hmC.choose_spec.1 ?_ ?_
      · rw [hmC.choose_spec.2, ← cornerInv_zero m]
        exact hR.isInteriorPoint_cornerInv (by simpa using hR.1.le) (by simpa using hm)
      · rw [hmC.choose_spec.2]
        refine mem_of_superset (IsChartRadius.image_mem_nhds (m := m) hR.1) ?_
        rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [cornerInv_zero]; exact image_subset_range _ _ hmC
        obtain ⟨θ, hzθ, hθ | rfl | rfl | hθ⟩ := hcover z hz0 hz
        · rw [hzθ]; exact image_subset_range _ _ (hin _ ⟨norm_pos_iff.2 hz0, hz⟩ θ hθ)
        · exact image_subset_range _ _ ((h.mem_iff z hz hz').2 (.inl hzθ))
        · exact image_subset_range _ _ ((h.mem_iff z hz hz').2 (.inr hzθ))
        · rw [hzθ]; exact image_subset_range _ _ (hin' _ ⟨norm_pos_iff.2 hz0, hz⟩ θ hθ)
    · refine ⟨a, b, finish h hin fun z hz _ hz0 => ?_⟩
      obtain ⟨θ, hzθ, hθ⟩ := hcover z hz0 hz
      have hle := h.lt ‖z‖ ⟨norm_nonneg z, hz⟩
      rcases hθ with hθ | hθ | hθ | hθ
      · exact .inl ⟨θ, Ioo_subset_Icc_self hθ, hzθ⟩
      · exact .inl ⟨θ, ⟨hθ.ge, hθ.trans_le hle.le⟩, hzθ⟩
      · exact .inl ⟨θ, ⟨hle.le.trans hθ.ge, hθ.le⟩, hzθ⟩
      · exact .inr (by rw [hzθ]; exact hex' _ ⟨norm_pos_iff.2 hz0, hz⟩ θ hθ)
    · refine ⟨b, _, finish h' hin' fun z hz _ hz0 => ?_⟩
      obtain ⟨θ, hzθ, hθ⟩ := hcover z hz0 hz
      have hle := h.lt_add ‖z‖ ⟨norm_nonneg z, hz⟩
      rcases hθ with hθ | hθ | hθ | hθ
      · exact .inr (by rw [hzθ]; exact hex _ ⟨norm_pos_iff.2 hz0, hz⟩ θ hθ)
      · refine .inl ⟨a ‖z‖ + 2 * π, ⟨hle.le, le_rfl⟩, ?_⟩
        have := argPoint_add_int_mul ‖z‖ (a ‖z‖) 1
        simp only [Int.cast_one, one_mul] at this
        rw [this, ← hθ, ← hzθ]
      · exact .inl ⟨θ, ⟨hθ.ge, hθ.trans_le hle.le⟩, hzθ⟩
      · exact .inl ⟨θ, Ioo_subset_Icc_self hθ, hzθ⟩
    · exfalso
      obtain ⟨θ, hzθ, hθ⟩ := hcover z₀ (norm_pos_iff.1 hz₀0) hz₀R
      have hrng : cornerInv m (argPoint ‖z₀‖ θ) ∈ range f := by
        rw [← hzθ]; exact image_subset_range _ _ hz₀
      rcases hθ with hθ | rfl | rfl | hθ
      exacts [hex _ ⟨hz₀0, hz₀R⟩ θ hθ hrng, hz₀C ((h.mem_iff z₀ hz₀R hz₀h).2 (.inl hzθ)),
        hz₀C ((h.mem_iff z₀ hz₀R hz₀h).2 (.inr hzθ)), hex' _ ⟨hz₀0, hz₀R⟩ θ hθ hrng]

end Disc

end Canon.MarkedSurface

end
