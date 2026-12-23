import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Seam
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SeamModel

/-!
# Seams of the complement of a pants decomposition exist

In a chart of a region off a pants decomposition the two rays of the real axis beyond `-1` and
beyond `1` are the axes of two seams. Together they form a seam family: the last end of a seam is
the finite end of its ray, and its other end is on the curve at infinity.

## Main definitions

* `Canon.PantsChart.seam`: the seam at a finite end.

## Main results

* `Canon.PantsChart.isSeamFamily`: these seams form a seam family;
* `Canon.SimpleDiagram.IsPantsDecomposition.exists_seamFamily`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- The half plane beyond a finite end avoids both finite ends. -/
lemma seamHalfPlane_subset {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    {z : ℂ | 1 < ε * z.re} ⊆ {-1, 1}ᶜ := by
  rintro z (hz : 1 < ε * z.re) (rfl | rfl) <;> rcases hε with rfl | rfl <;> norm_num at hz

/-- The strip lies in the half plane beyond its finite end. -/
lemma range_seamStripPoint_subset {δ ε σ : ℝ} (hδ : 0 < δ) (hε : ε = 1 ∨ ε = -1)
    (hσ : σ = 1 ∨ σ = -1) : range (seamStripPoint δ ε σ) ⊆ {z : ℂ | 1 < ε * z.re} :=
  range_subset_iff.2 fun q => one_lt_re_seamStripPoint hδ hε hσ q

/-- At a finite end the angle `1/2` points along the ray beyond it. -/
lemma slitEnd_one_half (r : ℝ) (k : Fin 2) :
    Complex.slitEnd k.castSucc r (1 / 2) = (![-1, 1] k : ℝ) * (1 + r) := by
  have h : Complex.exp ((2 * π * (1 / 2) : ℝ) * Complex.I) = -1 := by
    rw [show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
  fin_cases k
  · show -1 + _ = ((-1 : ℝ) : ℂ) * _
    rw [h]; push_cast; ring
  · show 1 - _ = ((1 : ℝ) : ℂ) * _
    rw [h]; push_cast; ring

/-- At infinity one of the angles `±1/4` points along each ray. -/
lemma slitEnd_quarter (r : ℝ) (k : Fin 2) :
    Complex.slitEnd 2 r (-![-1, 1] k / 4) = (![-1, 1] k : ℝ) * (r⁻¹ : ℝ) := by
  fin_cases k
  · show Complex.slitEnd 2 r (-(-1) / 4) = ((-1 : ℝ) : ℂ) * _
    refine Complex.ext ?_ ?_ <;>
      simp [re_slitEnd, im_slitEnd, show 2 * π * 4⁻¹ = π / 2 by ring]
  · show Complex.slitEnd 2 r (-1 / 4) = ((1 : ℝ) : ℂ) * _
    refine Complex.ext ?_ ?_ <;>
      simp [re_slitEnd, im_slitEnd, show 2 * π * (-1 / 4) = -(π / 2) by ring]

/-- The angles at the ends of the rays are away from full turns. -/
lemma fract_mem_Icc_of_mem {a : ℝ} (h : a = 1 / 2 ∨ a = -(1 / 2) ∨ a = 1 / 4 ∨ a = -(1 / 4)) :
    Int.fract a ∈ Icc (3 / 16 : ℝ) (13 / 16) := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [Int.fract]

/-- An angle with cosine `-1` is half a turn. -/
lemma fract_eq_half_of_cos_eq_neg_one {t : ℝ} (h : Real.cos (2 * π * t) = -1) :
    Int.fract t = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.1 h
  have ht : t = 1 / 2 + n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hn)
  rw [ht, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]

namespace PantsChart

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {P : SimpleDiagram (𝓡 2) F}
  {b : Fin P.numComponents → ℝ × ℝ → F} (C : PantsChart P b)
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))

omit [T2Space F] in
/-- A chart is continuous off the finite ends. -/
lemma continuousOn : ContinuousOn C.toFun {-1, 1}ᶜ := fun z hz =>
  have h : z ≠ -1 ∧ z ≠ 1 := by simpa [not_or] using hz
  (C.isLocalDiffeomorphAt z h.1 h.2).contMDiffAt.continuousAt.continuousWithinAt

include hb in
/-- The closure of a ray is in the ray and the curves, near the angles of the bands. -/
lemma closure_axis_subset (k : Fin 2) :
    closure (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re}) ⊆
      C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re} ∪
        ⋃ i, b i '' (Icc (3 / 16 : ℝ) (13 / 16) ×ˢ {0}) := by
  have hε : (![-1, 1] k : ℝ) = 1 ∨ (![-1, 1] k : ℝ) = -1 := seamEnd_eq k
  set ε : ℝ := ![-1, 1] k
  set A : Set ℂ := {z | z.im = 0 ∧ 1 < ε * z.re}
  set g : ℝ → ℝ := fun s => C.width * ((√(1 + s ^ 2))⁻¹ * s)
  have hgc : Continuous g := continuous_const.mul contDiff_discHeight.continuous
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 ∈ Ioo 0 C.width := C.radius_mem one_pos
  have hw := C.width_le
  -- a segment of a band at an end on the ray
  have hseg : ∀ l x, (∀ r, 0 < r → r < 1 → Complex.slitEnd l r x ∈ A) →
      Int.fract (C.turn l * x) ∈ Icc (3 / 16 : ℝ) (13 / 16) →
      IsCompact ((fun s => b (C.side l).1 (C.turn l * x, C.sign l * s)) '' Icc 0 1) ∧
      (fun s => b (C.side l).1 (C.turn l * x, C.sign l * s)) '' Icc 0 1 ⊆
        C.toFun '' A ∪ ⋃ i, b i '' (Icc (3 / 16 : ℝ) (13 / 16) ×ˢ {0}) := by
    intro l x hx hfr
    refine ⟨isCompact_Icc.image ((hb _).1.contMDiff.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · refine Or.inr (mem_iUnion.2 ⟨(C.side l).1, (Int.fract (C.turn l * x), 0), ⟨hfr, rfl⟩, ?_⟩)
      show b _ (_, 0) = b _ (_, C.sign l * 0)
      conv_rhs => rw [mul_zero, ← Int.fract_add_floor (C.turn l * x), (hb _).1.apply_add_int]
    · exact Or.inl ⟨_, hx _ (C.radius_mem hs0).1
        ((C.radius_mem hs0).2.trans_le (by linarith)), C.apply_end l x s hs0⟩
  obtain ⟨hKi, hKi'⟩ := hseg k.castSucc (1 / 2) (fun r hr _ => by
      rw [slitEnd_one_half]
      rcases hε with h | h <;> simp [A, ε] at h ⊢ <;> simp [h, hr])
    (fract_mem_Icc_of_mem (by rcases C.turn_eq k.castSucc with h | h <;> simp [h]))
  obtain ⟨hKo, hKo'⟩ := hseg 2 (-ε / 4) (fun r hr hr1 => by
      rw [slitEnd_quarter]
      rcases hε with h | h <;> simp [A, ε] at h ⊢ <;> simp [h, one_lt_inv₀ hr, hr1])
    (fract_mem_Icc_of_mem (by
      rcases C.turn_eq 2 with h | h <;> rcases hε with h' | h' <;> norm_num [h, h']))
  set f : ℝ → ℂ := fun R => (ε : ℂ) * (1 + R)
  have hf : ∀ {R}, 0 < R → f R ∈ A := fun {R} hR => by
    rcases hε with h | h <;> simp [f, A, h, hR]
  have hsub : f '' Icc (g 1) ((g 1)⁻¹ - 1) ⊆ A := by
    rintro _ ⟨R, hR, rfl⟩
    exact hf (hg1.1.trans_le hR.1)
  have hKm : IsCompact (C.toFun '' (f '' Icc (g 1) ((g 1)⁻¹ - 1))) := by
    refine (isCompact_Icc.image (by fun_prop)).image_of_continuousOn (C.continuousOn.mono ?_)
    exact hsub.trans fun z hz => seamHalfPlane_subset hε hz.2
  refine (closure_minimal ?_ ((hKi.union (hKm.union hKo)).isClosed)).trans
    (union_subset hKi' (union_subset ((image_mono hsub).trans subset_union_left) hKo'))
  rintro _ ⟨z, ⟨him, hre⟩, rfl⟩
  set R := ε * z.re - 1 with hR
  have hR0 : 0 < R := by linarith
  have hz : z = f R := by
    refine Complex.ext ?_ ?_ <;> rcases hε with h | h <;> simp [f, R, h, him]
  rcases le_or_gt R (g 1) with h1 | h1
  · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
      (show R ∈ Icc (g 0) (g 1) from ⟨hg0.le.trans hR0.le, h1⟩)
    have hs0 : 0 < s := hs.1.lt_of_ne fun h => by simp [← h, hg0, hR0.ne] at hgs
    refine Or.inl ⟨s, hs, ?_⟩
    show b _ (_, (bif (C.side k.castSucc).2 then 1 else -1) * s) = _
    rw [← C.apply_end k.castSucc (1 / 2) s hs0, slitEnd_one_half, hz]
    exact congrArg (fun r : ℝ => C.toFun ((ε : ℂ) * (1 + r))) hgs
  rcases le_or_gt R ((g 1)⁻¹ - 1) with h2 | h2
  · exact Or.inr (Or.inl ⟨z, ⟨R, ⟨h1.le, h2⟩, hz.symm⟩, rfl⟩)
  · have hr : (1 + R)⁻¹ ∈ Icc (g 0) (g 1) := by
      rw [hg0]
      exact ⟨by positivity, (inv_lt_of_inv_lt₀ hg1.1 (by linarith)).le⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn hr
    have hs0 : 0 < s := hs.1.lt_of_ne fun h => by
      simp [← h, hg0, (show (0 : ℝ) < 1 + R by linarith).ne] at hgs
    refine Or.inr (Or.inr ⟨s, hs, ?_⟩)
    show b _ (_, (bif (C.side 2).2 then 1 else -1) * s) = _
    rw [← C.apply_end 2 (-ε / 4) s hs0, slitEnd_quarter, hz]
    refine congrArg C.toFun ?_
    show (ε : ℂ) * ((g s)⁻¹ : ℝ) = _
    rw [hgs, inv_inv]
    simp [f]

omit [T2Space F] in
/-- The strip of a chart avoids the finite ends. -/
lemma seamStripPoint_mem (k : Fin 2) (q : ℝ × ℝ) :
    seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q ∈ ({-1, 1}ᶜ : Set ℂ) :=
  seamHalfPlane_subset (seamEnd_eq k)
    (range_seamStripPoint_subset C.width_pos (seamEnd_eq k) (C.turn_eq _) ⟨q, rfl⟩)

omit [T2Space F] in
/-- The strip of a chart is off the diagram. -/
lemma seamStripPoint_notMem_support (k : Fin 2) (q : ℝ × ℝ) :
    C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q) ∉ P.support :=
  connectedComponentIn_subset _ _ (C.image_eq.le (mem_image_of_mem _ (C.seamStripPoint_mem k q)))

omit [T2Space F] in
/-- A chart is a local diffeomorphism on its strip. -/
lemma isLocalDiffeomorphAt_seamStripPoint (k : Fin 2) (q : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.toFun
      (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q) := by
  have h := C.seamStripPoint_mem k q
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
  exact C.isLocalDiffeomorphAt _ h.1 h.2

omit [T2Space F] in
/-- The strip in the surface is smooth. -/
lemma contMDiff_seamStripPoint (k : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
    fun q => C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q) := fun q =>
  (C.isLocalDiffeomorphAt_seamStripPoint k q).contMDiffAt.comp q
    ((contDiff_seamStripPoint C.width_pos _ _).contMDiff q)

omit [T2Space F] in
/-- The strip in the surface has bijective differential. -/
lemma bijective_mfderiv_seamStripPoint (k : Fin 2) (q : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      (fun q => C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q)) q) := by
  have hC := C.isLocalDiffeomorphAt_seamStripPoint k q
  show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (C.toFun ∘ seamStripPoint C.width _ _) q)
  rw [mfderiv_comp q (hC.contMDiffAt.mdifferentiableAt (by simp))
    ((contDiff_seamStripPoint C.width_pos _ _).contMDiff.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  exact (hC.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (bijective_fderiv_seamStripPoint C.width_pos (seamEnd_eq k) (C.turn_eq _) q)

/-- The seam beyond `-1` or `1` in a chart of a region. -/
def seam (k : Fin 2) : Seam P b where
  chart q := C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q)
  side := (C.side k.castSucc).1
  sign := C.sign k.castSucc
  sign_eq := C.sign_eq _
  contMDiff := C.contMDiff_seamStripPoint k
  bijective_mfderiv := C.bijective_mfderiv_seamStripPoint k
  isOpenEmbedding := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (C.contMDiff_seamStripPoint k).continuous
    (fun q q' h => injective_seamStripPoint C.width_pos (seamEnd_eq k) (C.turn_eq _)
      (C.injOn (C.seamStripPoint_mem k q) (C.seamStripPoint_mem k q') h))
    (isOpenMap_of_bijective_mfderiv ((C.contMDiff_seamStripPoint k).of_le (by simp))
      (C.bijective_mfderiv_seamStripPoint k))
  disjoint_support := disjoint_left.2 (by
    rintro _ ⟨q, rfl⟩
    exact C.seamStripPoint_notMem_support k q)
  apply_end X Y hX := by
    show C.toFun _ = _
    rw [← slitEnd_seamAngle C.width_pos hX, C.apply_end _ _ _ (Real.exp_pos _)]
    rcases C.turn_eq k.castSucc with h | h <;> rw [h]
    · rw [one_mul, one_mul]
      rfl
    · rw [show -1 * (1 / 2 + -1 * Real.arctan Y / (2 * π)) =
        1 / 2 + Real.arctan Y / (2 * π) + ((-1 : ℤ) : ℝ) by push_cast; ring,
        (hb _).1.apply_add_int]
      rfl
  closure_axis := by
    rw [show (fun q => C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q)) =
      C.toFun ∘ seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) from rfl, image_comp,
      image_seamStripPoint_axis C.width_pos (seamEnd_eq k) (C.turn_eq _)]
    exact C.closure_axis_subset hb k
  fract_mem i t s hs h := by
    rcases eq_or_ne s 0 with rfl | hs0
    · obtain ⟨q, hq⟩ := h
      refine absurd (?_ : b i (t, 0) ∈ P.support) (hq ▸ C.seamStripPoint_notMem_support k q)
      rw [(hb i).2]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    rw [range_comp'] at h
    obtain ⟨l, -, -, hl⟩ := C.band_mem_image hb hbd
      ((range_seamStripPoint_subset C.width_pos (seamEnd_eq k) (C.turn_eq _)).trans
        (seamHalfPlane_subset (seamEnd_eq k))) hs0 h
    have hr := C.radius_mem (abs_pos.2 hs0)
    have hc := cos_lt_abs_sin_of_slitEnd_mem C.width_pos C.width_le (C.turn_eq _) hr.1 hr.2 hl
    refine fract_mem_of_cos_lt ?_
    rcases C.turn_eq l with h' | h' <;> rw [h'] at hc
    · rwa [one_mul] at hc
    · rwa [neg_one_mul, mul_neg, Real.cos_neg, Real.sin_neg, abs_neg] at hc
  axis_radial i t s s' hs hs' hss h := by
    rw [show (fun q => C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q)) =
      C.toFun ∘ seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) from rfl, image_comp,
      image_seamStripPoint_axis C.width_pos (seamEnd_eq k) (C.turn_eq _)] at h ⊢
    have hs0 : s ≠ 0 := left_ne_zero_of_mul hss.ne'
    have hs0' : s' ≠ 0 := right_ne_zero_of_mul hss.ne'
    obtain ⟨l, hi, hpos, hl⟩ := C.band_mem_image hb hbd
      (fun z hz => seamHalfPlane_subset (seamEnd_eq k) hz.2) hs0 h
    have hpos' : 0 < C.sign l * s' := by
      rcases C.sign_eq l with h' | h' <;> rw [h'] at hpos ⊢ <;> nlinarith
    have hr := C.radius_mem (abs_pos.2 hs0)
    have hr' := C.radius_mem (abs_pos.2 hs0')
    have hw := C.width_le
    exact ⟨_, slitEnd_mem_axis hr.1 (by linarith [hr.2]) hr'.1 (by linarith [hr'.2]) hl,
      (C.band_eq hi hpos' t).symm⟩
  axis_end t s hs h := by
    rw [show (fun q => C.toFun (seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) q)) =
      C.toFun ∘ seamStripPoint C.width (![-1, 1] k) (C.turn k.castSucc) from rfl, image_comp,
      image_seamStripPoint_axis C.width_pos (seamEnd_eq k) (C.turn_eq _)] at h
    have hs0 : C.sign k.castSucc * s ≠ 0 :=
      mul_ne_zero (by rcases C.sign_eq k.castSucc with h' | h' <;> simp [h']) hs.1.ne'
    obtain ⟨l, hi, hpos, him, hre⟩ := C.band_mem_image hb hbd
      (fun z hz => seamHalfPlane_subset (seamEnd_eq k) hz.2) hs0 h
    obtain rfl : l = k.castSucc := C.injective_side (Prod.ext hi (by
      change 0 < (bif (C.side l).2 then (1 : ℝ) else -1) *
        ((bif (C.side k.castSucc).2 then (1 : ℝ) else -1) * s) at hpos
      cases h1 : (C.side l).2 <;> cases h2 : (C.side k.castSucc).2 <;>
        simp [h1, h2] at hpos ⊢ <;> linarith [hs.1]))
    have hr := C.radius_mem (abs_pos.2 hs0)
    rcases eq_castSucc_or_eq_two hr.1 (by linarith [hr.2, C.width_le]) hre with ⟨-, hc⟩ | he
    · refine fract_eq_half_of_cos_eq_neg_one ?_
      have hsin : Real.sin (2 * π * (C.turn k.castSucc * t)) = 0 := by
        revert him hr
        generalize C.width * ((√(1 + |C.sign k.castSucc * s| ^ 2))⁻¹ * |C.sign k.castSucc * s|) = r
        intro him hr
        fin_cases k <;> simpa [im_slitEnd, hr.1.ne'] using him
      have hcos : Real.cos (2 * π * (C.turn k.castSucc * t)) = -1 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * π * (C.turn k.castSucc * t))]
      rcases C.turn_eq k.castSucc with h' | h' <;> rw [h'] at hcos
      · rwa [one_mul] at hcos
      · rwa [neg_one_mul, mul_neg, Real.cos_neg] at hcos
    · exact absurd he (by fin_cases k <;> decide)

/-- The axis of a seam is the image of a ray of the real axis. -/
theorem seam_axis (k : Fin 2) :
    (C.seam hb hbd k).axis = C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re} := by
  rw [← image_seamStripPoint_axis C.width_pos (seamEnd_eq k) (C.turn_eq k.castSucc), ← image_comp]
  rfl

/-- A seam lies in the image of the half plane beyond its finite end. -/
theorem range_seam_subset (k : Fin 2) :
    range (C.seam hb hbd k).chart ⊆ C.toFun '' {z : ℂ | 1 < ![-1, 1] k * z.re} :=
  range_subset_iff.2 fun q => mem_image_of_mem _
    (range_seamStripPoint_subset C.width_pos (seamEnd_eq k) (C.turn_eq _) ⟨q, rfl⟩)

omit C in
/-- The seams of charts of different regions form a seam family. -/
theorem isSeamFamily {m : ℕ} (C : Fin m → PantsChart P b)
    (hC : Injective fun j => P.sideRegion b ((C j).side 0)) :
    IsSeamFamily fun a : Fin (m * 2) =>
      (C (finProdFinEquiv.symm a).1).seam hb hbd (finProdFinEquiv.symm a).2 := by
  constructor
  · intro a a' haa
    refine disjoint_left.2 fun y hy hy' => haa (finProdFinEquiv.symm.injective ?_)
    revert hy hy'
    generalize finProdFinEquiv.symm a = p
    generalize finProdFinEquiv.symm a' = p'
    obtain ⟨j, k⟩ := p
    obtain ⟨j', k'⟩ := p'
    intro hy hy'
    obtain ⟨z, hz, rfl⟩ := (C j).range_seam_subset hb hbd k hy
    obtain ⟨z', hz', hzz⟩ := (C j').range_seam_subset hb hbd k' hy'
    obtain rfl : j = j' := hC <| (connectedComponentIn_eq ((C j).image_eq.le
      (mem_image_of_mem _ (seamHalfPlane_subset (seamEnd_eq k) hz)))).trans
      (connectedComponentIn_eq ((C j').image_eq.le
        ⟨z', seamHalfPlane_subset (seamEnd_eq k') hz', hzz⟩)).symm
    obtain rfl : z' = z := (C j).injOn (seamHalfPlane_subset (seamEnd_eq k') hz')
      (seamHalfPlane_subset (seamEnd_eq k) hz) hzz
    revert hz hz'
    fin_cases k <;> fin_cases k' <;> simp <;> intros <;> linarith
  · intro a a' haa t s hs h
    refine haa (finProdFinEquiv.symm.injective ?_)
    revert h
    generalize finProdFinEquiv.symm a = p
    generalize finProdFinEquiv.symm a' = p'
    obtain ⟨j, k⟩ := p
    obtain ⟨j', k'⟩ := p'
    intro h
    have hs0 : (C j).sign k.castSucc * s ≠ 0 :=
      mul_ne_zero (by rcases (C j).sign_eq k.castSucc with h' | h' <;> simp [h']) hs.1.ne'
    obtain ⟨l, hi, hpos, hl⟩ := (C j').band_mem_image hb hbd
      (seamHalfPlane_subset (seamEnd_eq k')) hs0 ((C j').range_seam_subset hb hbd k' h)
    have hside : (C j').side l = (C j).side k.castSucc := by
      refine Prod.ext hi ?_
      change 0 < (bif ((C j').side l).2 then (1 : ℝ) else -1) *
        ((bif ((C j).side k.castSucc).2 then (1 : ℝ) else -1) * s) at hpos
      cases h1 : ((C j').side l).2 <;> cases h2 : ((C j).side k.castSucc).2 <;>
        simp [h1, h2] at hpos ⊢ <;> linarith [hs.1]
    obtain rfl : j' = j := hC <| ((C j').range_side.le ⟨l, rfl⟩).symm.trans
      ((congrArg (P.sideRegion b) hside).trans ((C j).range_side.le ⟨_, rfl⟩))
    obtain rfl := (C j').injective_side hside
    have hr := (C j').radius_mem (abs_pos.2 hs0)
    have hw := (C j').width_le
    rcases eq_castSucc_or_eq_two hr.1 (by linarith [hr.2]) hl with ⟨he, -⟩ | he
    · rw [Fin.castSucc_injective _ he]
    · exact absurd he (by fin_cases k <;> decide)

end PantsChart

namespace SimpleDiagram.IsPantsDecomposition

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
  (hn : 1 < P.numComponents) {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hP o hn hb hbd

/-- **Seam families exist.** Inside given bands about the curves of a pants decomposition with at
least two curves there are bands, charts of all regions and a seam family with two seams in each
region, whose axes are the real rays beyond the two finite ends. -/
theorem exists_seamFamily :
    ∃ b' : Fin P.numComponents → ℝ × ℝ → F,
      (∀ i, IsAnnularBand (𝓡 2) (b' i) ∧ ∀ t, b' i (t, 0) = P.component i t) ∧
      Pairwise (Disjoint on fun i => Set.range (b' i)) ∧
      (∀ i, Set.range (b' i) ⊆ Set.range (b i)) ∧
      (∀ q, P.sideRegion b' q = P.sideRegion b q) ∧
      ∃ (m : ℕ) (C : Fin m → PantsChart P b') (S : Fin (m * 2) → Seam P b'),
        IsSeamFamily S ∧
        (∀ x ∉ P.support,
          ∃! j, P.sideRegion b' ((C j).side 0) = connectedComponentIn P.supportᶜ x) ∧
        ∀ j k, (S (finProdFinEquiv (j, k))).side = ((C j).side k.castSucc).1 ∧
          (S (finProdFinEquiv (j, k))).sign = (C j).sign k.castSucc ∧
          (S (finProdFinEquiv (j, k))).axis =
            (C j).toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re} ∧
          range (S (finProdFinEquiv (j, k))).chart ⊆
            (C j).toFun '' {z : ℂ | 1 < ![-1, 1] k * z.re} := by
  obtain ⟨b', hb', hbd', hsub, hreg, m, C, hC⟩ := exists_pantsCharts hP o hn hb hbd
  have hinj : Injective fun j => P.sideRegion b' ((C j).side 0) := fun j j' h =>
    (hC _ (band_notMem_support hb' hbd' ((C j).side 0).1
      (q := (0, bif ((C j).side 0).2 then 1 else -1))
      (by cases ((C j).side 0).2 <;> simp))).unique rfl h.symm
  refine ⟨b', hb', hbd', hsub, hreg, m, C, _, PantsChart.isSeamFamily hb' hbd' C hinj, hC,
    fun j k => ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl, (C j).seam_axis hb' hbd' k, (C j).range_seam_subset hb' hbd' k⟩

end SimpleDiagram.IsPantsDecomposition

end Canon

end
