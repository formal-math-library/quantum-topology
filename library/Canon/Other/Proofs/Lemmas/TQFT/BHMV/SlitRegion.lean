import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RimBlocks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlitWindow

/-!
# Crossingless diagrams in a region seen as a plane with two punctures

In a window of large radius over such a region a link whose shadow is a slit picture crosses the
rim once in each ray and transversally, and these points fall into three blocks, one for each end.
If such a link joins two of the points of one block inside the disc, it joins two rays of one end
with no other between them.

## Main definitions

* `Canon.slitBlock`: the three blocks on the edge.

## Main results

* `Canon.IsSlitWindow.isTransverseToRim`
* `Canon.IsSlitWindow.exists_turn_back`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real

namespace Canon

/-- The three blocks on the edge, cut at `-1/2` and `1/2`. -/
def slitBlock (t : ℝ) : Fin 3 := if t < -(1 / 2) then 0 else if t ≤ 1 / 2 then 1 else 2

lemma monotone_slitBlock : Monotone slitBlock := fun s t h => by
  simp only [slitBlock]
  split_ifs <;> simp_all <;> linarith

/-- The places of two points near two ends lie in one block exactly when the ends are equal. -/
lemma slitBlock_eq_iff {u v : ℂ} {l l' : Fin 3} (hu : ‖u - slitPole l‖ ≤ 1 / 10)
    (hv : ‖v - slitPole l'‖ ≤ 1 / 10) {ε : ℝ} (hε : ε ^ 2 = 1) :
    slitBlock (ε * circlePlace u) = slitBlock (ε * circlePlace v) ↔ l = l' := by
  have hval : ∀ {w : ℂ} (k : Fin 3), ‖w - slitPole k‖ ≤ 1 / 10 →
      slitBlock (ε * circlePlace w) = if 0 < ε then ![0, 2, 1] k else ![2, 0, 1] k :=
        fun {w} k hw => by
    obtain ⟨-, h⟩ := circlePlace_of_sub_slitPole k hw
    rcases sq_eq_one_iff.1 hε with rfl | rfl <;> fin_cases k <;>
      simp [abs_lt] at h <;> simp [slitBlock] <;> split_ifs <;> simp_all <;> linarith
  rw [hval l hu, hval l' hv]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  split_ifs at h <;> fin_cases l <;> fin_cases l' <;> simp at h ⊢

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {ψ : ℂ → F} {c c' ε ρ : ℝ} {W : FibreWindow I o p} {n : Fin 3 → ℕ}
  {a : ∀ l, Fin (n l) → ℝ} {L L' : FramedLink J M}

namespace IsSlitWindow

variable (hW : IsSlitWindow ψ c ε W)
include hW

lemma invFun_base {z : ℂ} (hz : z ∈ doubleSlitPlane) :
    invFun W.base (ψ z) = slitUncoord c ε z := by
  conv_lhs => rw [← slitCoord_slitUncoord hW.pos hW.lt_one hW.sq_eq hz, ← comp_apply (f := ψ),
    ← hW.base_eq]
  exact leftInverse_invFun W.isSurfaceWindow.2.1 _

/-- The window lies over the chart of the plane with two slits. -/
lemma range_base : range W.base = ψ '' doubleSlitPlane := by
  rw [hW.base_eq, range_comp]
  congr 1
  exact Subset.antisymm (range_subset_iff.2 fun z => slitCoord_mem c ε z)
    fun z hz => ⟨_, slitCoord_slitUncoord hW.pos hW.lt_one hW.sq_eq hz⟩

/-- The discs of the window lie over the discs of the model. -/
lemma mem_closedDisc_iff {z : ℂ} (hz : z ∈ doubleSlitPlane) (hc' : 0 ≤ c') (hc'1 : c' < 1) :
    ψ z ∈ W.closedDisc (ballScale c' / ballScale c) ↔ ‖slitMap.symm z‖ ≤ c' := by
  obtain ⟨w, rfl⟩ : ∃ w, slitCoord c ε w = z :=
    ⟨_, slitCoord_slitUncoord hW.pos hW.lt_one hW.sq_eq hz⟩
  rw [(norm_slitMap_symm_slitCoord_le_iff hW.pos hW.lt_one hc' hc'1 hW.sq_eq w).1,
    ← comp_apply (f := ψ), ← hW.base_eq]
  exact W.isSurfaceWindow.2.1.mem_set_image

/-- The rim lies over the circle of radius `c` of the model. -/
lemma exists_of_mem_rim {y : M} (hy : y ∈ W.rim L) :
    ∃ z ∈ doubleSlitPlane, p y = ψ z ∧ ‖slitMap.symm z‖ = c := by
  obtain ⟨-, q, hq, rfl⟩ := hy
  refine ⟨slitCoord c ε (planeProj q), slitCoord_mem _ _ _, ?_,
    (norm_slitMap_symm_slitCoord_eq_iff hW.pos hW.lt_one hW.sq_eq _).2
      (by simpa [axisDistSq, planeProj] using hq)⟩
  rw [W.proj_space, hW.base_eq, comp_apply]

/-- The place of a rim point is that of its point of the circle, up to the mirror. -/
lemma rimPlace_eq {y : M} {z : ℂ} (hz : z ∈ doubleSlitPlane) (hy : p y = ψ z)
    (hc : ‖slitMap.symm z‖ = c) : W.rimPlace y = ε * circlePlace (slitMap.symm z) := by
  obtain ⟨w, rfl⟩ : ∃ w, slitCoord c ε w = z :=
    ⟨_, slitCoord_slitUncoord hW.pos hW.lt_one hW.sq_eq hz⟩
  have hw := (norm_slitMap_symm_slitCoord_eq_iff hW.pos hW.lt_one hW.sq_eq w).1 hc
  rw [FibreWindow.rimPlace, hy, hW.invFun_base (slitCoord_mem _ _ _),
    slitUncoord_slitCoord hW.pos hW.lt_one hW.sq_eq, circlePlace_slitCoord hW.pos hW.lt_one
      hW.sq_eq hw, ← mul_assoc, ← sq, hW.sq_eq, one_mul]

variable (hS : IsSlitPicture ψ ρ a (p '' L.image)) (hR : IsSlitRadius ψ ρ a (p '' L.image) c)
include hS hR

omit hS in
/-- The rim lies in the rays, at depths less than a quarter of that of the picture. -/
theorem exists_ray_of_mem_rim {y : M} (hy : y ∈ W.rim L) :
    ∃ l j, ∃ r ∈ Ioo 0 (ρ / 4), p y = ψ (slitEnd l r (a l j)) ∧
      ‖slitMap.symm (slitEnd l r (a l j))‖ = c := by
  obtain ⟨z, hz, hyz, hzc⟩ := hW.exists_of_mem_rim hy
  obtain ⟨l, j, r, hr, rfl⟩ := hR.outer z hz (hyz ▸ mem_image_of_mem p hy.1) hzc.ge
  exact ⟨l, j, r, hr, hyz, hzc⟩

omit hR hW [FiniteDimensional ℝ E'] in
private lemma ray_mem {l : Fin 3} (j : Fin (n l)) {r : ℝ} (hr : r ∈ Ioo 0 (ρ / 4)) :
    slitEnd l r (a l j) ∈ doubleSlitPlane ∧ r ≤ 1 / 200 ∧
      ψ (slitEnd l r (a l j)) ∈ p '' L.image := by
  have h1 : r ≤ 1 / 200 := by linarith [hr.2, hr.1, hS.le]
  exact ⟨slitEnd_mem l (hS.abs_lt l j).le hr.1 h1, h1,
    (hS.ends l r _ hr.1 (by linarith [hr.2, hr.1])).2 ⟨j, 0, by simp⟩⟩

/-- The block of a rim point is that of its end, and its place avoids the pole. -/
theorem invFun_ne_pole {y : M} (hy : y ∈ W.rim L) : invFun W.base (p y) ≠ (0, -1) := by
  obtain ⟨l, j, r, hr, hyr, -⟩ := hW.exists_ray_of_mem_rim hR hy
  obtain ⟨hmem, hr1, -⟩ := ray_mem hS j hr
  intro h
  rw [hyr, hW.invFun_base hmem] at h
  have hu : slitMap.symm (slitEnd l r (a l j)) =
      OpenPartialHomeomorph.univUnitBall (ballScale c • equivRealProdCLM.symm (ε * 0, -1)) := by
    rw [← slitMap_symm_slitCoord c ε (0, -1), ← h,
      slitCoord_slitUncoord hW.pos hW.lt_one hW.sq_eq hmem]
  have hpos := (circlePlace_of_sub_slitPole l
    (norm_slitMap_symm_slitEnd_sub_le' l (hS.abs_lt l j).le hr.1 hr1)).1
  rw [hu, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, norm_smul, smul_im] at hpos
  simp [Real.norm_eq_abs, abs_of_nonneg, ballScale_nonneg hW.pos.le,
    Complex.norm_def, Complex.normSq_apply] at hpos

omit hR in
/-- Rim points on rays of two ends lie in one block exactly when the ends are equal. -/
theorem slitBlock_rimPlace_eq_iff {y z : M} {l l' : Fin 3} {j : Fin (n l)} {j' : Fin (n l')}
    {r r' : ℝ} (hr : r ∈ Ioo 0 (ρ / 4)) (hr' : r' ∈ Ioo 0 (ρ / 4))
    (hy : p y = ψ (slitEnd l r (a l j))) (hyc : ‖slitMap.symm (slitEnd l r (a l j))‖ = c)
    (hz : p z = ψ (slitEnd l' r' (a l' j')))
    (hzc : ‖slitMap.symm (slitEnd l' r' (a l' j'))‖ = c) :
    slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z) ↔ l = l' := by
  obtain ⟨hm, h1, -⟩ := ray_mem hS j hr
  obtain ⟨hm', h1', -⟩ := ray_mem hS j' hr'
  rw [hW.rimPlace_eq hm hy hyc, hW.rimPlace_eq hm' hz hzc]
  exact slitBlock_eq_iff (norm_slitMap_symm_slitEnd_sub_le' l (hS.abs_lt l j).le hr.1 h1)
    (norm_slitMap_symm_slitEnd_sub_le' l' (hS.abs_lt l' j').le hr'.1 h1') hW.sq_eq

variable (hS' : IsSlitPicture ψ ρ a (p '' L'.image))
include hS'

omit hR hS in
/-- Outside the disc of a smaller radius of its picture a shadow consists of rays, which every link
with the same rays has. -/
theorem sdiff_closedDisc_subset (hc' : IsSlitRadius ψ ρ a (p '' L.image) c') :
    (p '' L.image ∩ range W.base) \ W.closedDisc (ballScale c' / ballScale c) ⊆
      p '' L'.image := by
  rintro w ⟨⟨hw, hwr⟩, hn⟩
  obtain ⟨z, hz, rfl⟩ := hW.range_base.subset hwr
  rw [hW.mem_closedDisc_iff hz hc'.pos.le hc'.lt_one, not_le] at hn
  obtain ⟨l, j, r, hr, rfl⟩ := hc'.outer z hz hw hn.le
  exact (ray_mem hS' j hr).2.2

end IsSlitWindow

/-- The radius of a smaller disc of the model is less than one. -/
lemma ballScale_div_sq_lt_one (hc' : 0 ≤ c') (h : c' < c) (hc : c < 1) :
    (ballScale c' / ballScale c) ^ 2 < 1 := by
  have h1 : c ^ 2 < 1 := by nlinarith
  have h2 : c' ^ 2 < c ^ 2 := by nlinarith
  have h3 : 0 < c ^ 2 := by nlinarith
  rw [div_pow, ballScale_sq h1, ballScale_sq (h2.trans h1), div_lt_one (div_pos h3 (by linarith)),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

namespace IsSlitWindow

variable (hW : IsSlitWindow ψ c ε W)
  (hS : IsSlitPicture ψ ρ a (p '' L.image)) (hR : IsSlitRadius ψ ρ a (p '' L.image) c)
include hW hS hR

/-- **Transversality.** The link crosses the rim transversally. -/
theorem isTransverseToRim [IsManifold I ∞ F] [FiniteDimensional ℝ E]
    (himm : ∀ i u, L.shadowVelocity I p i u ≠ 0) : W.IsTransverseToRim L := by
  intro i u₀ hu₀
  obtain ⟨l, j, r₀, hr₀, hp₀, hc₀⟩ := hW.exists_ray_of_mem_rim hR hu₀
  obtain ⟨hmem₀, hr₀1, -⟩ := ray_mem hS j hr₀
  have hrange : p (L.curve i u₀) ∈ range W.base :=
    W.proj_mem_range_of_mem_tube ((W.rim_eq L).subset hu₀).1.2
  set q : ℝ → ℝ × ℝ := fun u => planeProj (W.coord L i u)
  set z : ℝ → ℂ := fun u => slitCoord c ε (q u)
  have hev : ∀ᶠ u in 𝓝 u₀, p (L.curve i u) ∈ range W.base := by
    have : IsOpen (p ⁻¹' range W.base) := by
      rw [← W.range_space]; exact W.isPositiveEmbedding.1.isOpen_range
    exact (L.continuous_curve i).continuousAt.eventually_mem (this.mem_nhds hrange)
  have hψz : ∀ u, p (L.curve i u) ∈ range W.base → p (L.curve i u) = ψ (z u) := fun u hu => by
    rw [← W.space_coord L hu, W.proj_space, hW.base_eq, comp_apply]
  have hq : ContDiffAt ℝ ∞ q u₀ :=
    contDiff_planeProj.contDiffAt.comp u₀ (W.contDiffAt_coord L hrange)
  have hz : ContDiffAt ℝ ∞ z u₀ := (contDiff_slitCoord c ε).contDiffAt.comp u₀ hq
  have hz₀ : z u₀ = slitEnd l r₀ (a l j) :=
    hW.injOn (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _))
      (doubleSlitPlane_subset_compl hmem₀) ((hψz u₀ hrange).symm.trans hp₀)
  have hρ := hS.pos
  have hne₀ : ∀ {w : ℂ}, w ∈ doubleSlitPlane → w ≠ -1 ∧ w ≠ 1 := fun hw =>
    ⟨fun e => doubleSlitPlane_subset_compl hw (Or.inl e),
      fun e => doubleSlitPlane_subset_compl hw (Or.inr e)⟩
  have h00 : z u₀ ≠ 0 := fun e => by
    rw [← hz₀, e, slitMap_symm_apply] at hc₀
    simp at hc₀
    linarith [hW.pos]
  have hdepth : ∀ k, DifferentiableAt ℝ (fun u => slitDepth k (z u)) u₀ := fun k =>
    DifferentiableAt.comp (g := slitDepth k) (f := z) u₀
      (differentiableAt_slitDepth k (hne₀ (slitCoord_mem c ε (q u₀))).1
        (hne₀ (slitCoord_mem c ε (q u₀))).2 h00) (hz.differentiableAt (by simp))
  -- near the rim the curve stays in the ray
  have hray : ∀ᶠ u in 𝓝 u₀, z u = slitEnd l (slitDepth l (z u)) (a l j) := by
    have hzone : ∀ᶠ u in 𝓝 u₀, slitDepth l (z u) < ρ :=
      (hdepth l).continuousAt.eventually_lt_const (by
        show slitDepth l (z u₀) < ρ
        rw [hz₀, slitDepth_slitEnd l hr₀.1]; linarith [hr₀.2, hr₀.1])
    have hother : ∀ q' : Σ l, Fin (n l), q' ≠ ⟨l, j⟩ → ∀ᶠ u in 𝓝 u₀,
        slitDepth q'.1 (z u) ≤ ρ → z u ≠ slitEnd q'.1 (slitDepth q'.1 (z u)) (a q'.1 q'.2) := by
      rintro ⟨l', k⟩ hne
      by_cases hle : slitDepth l' (z u₀) ≤ ρ
      · have hpos := slitDepth_pos l' (hne₀ (slitCoord_mem _ _ _)).1
          (hne₀ (slitCoord_mem c ε (q u₀))).2 h00
        have hcont : ContinuousAt (fun u => slitEnd l' (slitDepth l' (z u)) (a l' k)) u₀ :=
          (differentiableAt_slitEnd l' hpos.ne' _).continuousAt.comp
            (f := fun u => slitDepth l' (z u)) (hdepth l').continuousAt
        have hdiff : z u₀ ≠ slitEnd l' (slitDepth l' (z u₀)) (a l' k) := fun e => by
          obtain ⟨rfl, -, m, hm⟩ := eq_of_slitEnd_eq hr₀.1 hr₀1 hpos (hle.trans hS.le)
            (hz₀.symm.trans e)
          have hm1 : |(m : ℝ)| < 1 := by
            rw [abs_lt]
            constructor <;>
              linarith [abs_lt.1 (hS.abs_lt l j), abs_lt.1 (hS.abs_lt l k)]
          obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
          exact hne (Sigma.ext rfl (heq_of_eq (hS.injective l (by simpa using hm))))
        exact ((hz.continuousAt.sub hcont).eventually_ne (sub_ne_zero.2 hdiff)).mono
          fun u hu _ => sub_ne_zero.1 hu
      · exact ((hdepth l').continuousAt.eventually_const_lt (not_le.1 hle)).mono
          fun u hu h => absurd h (not_le.2 hu)
    have houter : ∀ᶠ u in 𝓝 u₀, ∃ l' k, ∃ r ∈ Ioo 0 ρ, z u = slitEnd l' r (a l' k) := by
      have hzl : ∀ᶠ u in 𝓝 u₀, ∃ t, ∃ r ∈ Ioo 0 ρ, ∃ l', z u = slitEnd l' r t := by
        filter_upwards [hzone, hz.continuousAt.eventually_ne h00] with u hu h0
        have hcases : ‖z u + 1‖ < ρ ∨ ‖z u - 1‖ < ρ ∨ ρ⁻¹ < ‖z u‖ := by
          fin_cases l <;> simp [slitDepth] at hu
          · exact Or.inl hu
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr ((inv_lt_comm₀ hρ (norm_pos_iff.2 h0)).2 hu))
        obtain ⟨l', t, r, hr, e⟩ := exists_slitEnd_eq (hne₀ (slitCoord_mem c ε (q u))).1
          (hne₀ (slitCoord_mem c ε (q u))).2 hρ hcases
        exact ⟨t, r, hr, l', e⟩
      filter_upwards [hzl, hev] with u ⟨t, r, hr, l', e⟩ hu
      obtain ⟨k, m, rfl⟩ := (hS.ends l' r t hr.1 hr.2.le).1
        (e ▸ hψz u hu ▸ mem_image_of_mem p (L.proj_band_mem_image i u))
      exact ⟨l', k, r, hr, e.trans (slitEnd_add_int l' r _ m)⟩
    filter_upwards [eventually_all.2 fun q' : {q' : Σ l, Fin (n l) // q' ≠ ⟨l, j⟩} =>
      hother q'.1 q'.2, houter] with u h1 ⟨l', k, r, hr, e⟩
    by_cases hq' : (⟨l', k⟩ : Σ l, Fin (n l)) = ⟨l, j⟩
    · cases hq'
      rw [e, slitDepth_slitEnd l hr.1]
    · exact absurd (by rw [e, slitDepth_slitEnd l' hr.1])
        (h1 ⟨_, hq'⟩ (by rw [e, slitDepth_slitEnd l' hr.1]; exact hr.2.le))
  -- the depth moves
  set D := fun u => slitDepth l (z u)
  have hD₀ : D u₀ = r₀ := by
    rw [show D u₀ = slitDepth l (z u₀) from rfl, hz₀, slitDepth_slitEnd l hr₀.1]
  have hq' : deriv q u₀ ≠ 0 := fun h0 => himm i u₀ ((W.shadowVelocity_eq L hev).trans
    (Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (W.coord L i u₀))) h0)
      (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj (W.coord L i u₀))))))
  have hz' : deriv z u₀ ≠ 0 := by
    rw [show z = slitCoord c ε ∘ q from rfl, fderiv_comp_deriv u₀
      ((contDiff_slitCoord c ε).differentiable (by simp) _) (hq.differentiableAt (by simp))]
    exact fun h => hq' (injective_fderiv_slitCoord hW.pos hW.lt_one hW.sq_eq _
      (h.trans (map_zero _).symm))
  have hD' : deriv D u₀ ≠ 0 := fun h => by
    have hd :=
      (differentiableAt_slitEnd l (r := D u₀) (hD₀ ▸ hr₀.1.ne') (a l j)).hasDerivAt.scomp u₀
      (hdepth l).hasDerivAt
    refine hz' ((EventuallyEq.deriv_eq ?_).trans hd.deriv |>.trans ?_)
    · exact hray
    · rw [show deriv (fun u => slitDepth l (z u)) u₀ = deriv D u₀ from rfl, h, zero_smul]
  obtain ⟨d, hd, hfd⟩ := exists_hasDerivAt_norm_slitEnd l (hS.abs_lt l j).le hr₀.1 hr₀1
  set s := fun u => ‖slitMap.symm (slitEnd l (D u) (a l j))‖
  have hs : HasDerivAt s (d * deriv D u₀) u₀ := (hD₀ ▸ hfd).comp u₀ (hdepth l).hasDerivAt
  have hs₀ : s u₀ = c := by simp only [s, hD₀, hc₀]
  have hc2 : c ^ 2 < 1 := by nlinarith [hW.pos, hW.lt_one]
  have hsq : ∀ᶠ u in 𝓝 u₀, axisDistSq (W.coord L i u) =
      (ballScale c ^ 2)⁻¹ * (s u ^ 2 / (1 - s u ^ 2)) := by
    filter_upwards [hray] with u hu
    have hn := norm_slitMap_symm_slitCoord_sq c hW.sq_eq (q u)
    rw [show slitCoord c ε (q u) = slitEnd l (D u) (a l j) from hu] at hn
    have hk := pow_pos (ballScale_pos hW.pos hW.lt_one) 2
    have hk0 := (ballScale_pos hW.pos hW.lt_one).ne'
    rw [show s u ^ 2 = _ from hn,
      show axisDistSq (W.coord L i u) = (q u).1 ^ 2 + (q u).2 ^ 2 from rfl]
    field_simp
    ring
  have hH : HasDerivAt (fun x : ℝ => (ballScale c ^ 2)⁻¹ * (x ^ 2 / (1 - x ^ 2)))
      ((ballScale c ^ 2)⁻¹ * (2 * c / (1 - c ^ 2) ^ 2)) c := by
    have h := ((hasDerivAt_pow 2 c).div ((hasDerivAt_pow 2 c).const_sub 1)
      (by linarith : (1 : ℝ) - c ^ 2 ≠ 0)).const_mul (ballScale c ^ 2)⁻¹
    refine h.congr_deriv ?_
    field_simp
    ring
  refine ne_of_eq_of_ne
    ((EventuallyEq.deriv_eq hsq).trans (hH.comp_of_eq u₀ hs hs₀.symm).deriv) ?_
  have := ballScale_pos hW.pos hW.lt_one
  have := hW.pos
  have : (0 : ℝ) < 1 - c ^ 2 := by linarith
  exact mul_ne_zero (by positivity) (mul_ne_zero hd.ne hD')

variable [T2Space F] [T2Space M]

/-- **Turn back.** If two rim points of one block are joined, two rays of one end with no ray
between them are joined. -/
theorem exists_turn_back (hp : Continuous p) (ht : W.IsTransverseToRim L)
    (hs : W.IsSimpleOverDisc L) {y z : M} (hy : y ∈ W.rim L) (hz : z ∈ W.rim L)
    (hyz : W.IsJoined L y z) (hne : z ≠ y)
    (hblock : slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z)) :
    ∃ l j j', a l j < a l j' ∧ (∀ k, a l k ∉ Ioo (a l j) (a l j')) ∧
      ∃ y' ∈ W.rim L, ∃ z' ∈ W.rim L, W.IsJoined L y' z' ∧
        (∃ r ∈ Ioo 0 (ρ / 4), p y' = ψ (slitEnd l r (a l j))) ∧
        ∃ r ∈ Ioo 0 (ρ / 4), p z' = ψ (slitEnd l r (a l j')) := by
  set S : Set ℝ := slitBlock ⁻¹' {slitBlock (W.rimPlace y)}
  have : S.OrdConnected := ⟨fun s hs t ht x hx => le_antisymm
    ((monotone_slitBlock hx.2).trans_eq ht) (hs.symm.trans_le (monotone_slitBlock hx.1))⟩
  have hpole : ∀ w ∈ W.rim L, invFun W.base (p w) ≠ (0, -1) := fun _ h => hW.invFun_ne_pole hS hR h
  obtain ⟨b, hb, e, he, hbe, hbS, heS, hlt, hnext⟩ :=
    FibreWindow.exists_neighbour_pair hp ht hs hpole (S := S) hy hz hyz hne rfl hblock.symm
  obtain ⟨l, j, r, hr, hbr, hbc⟩ := hW.exists_ray_of_mem_rim hR hb
  obtain ⟨l', j', r', hr', her, hec⟩ := hW.exists_ray_of_mem_rim hR he
  obtain rfl : l = l' := (hW.slitBlock_rimPlace_eq_iff hS hr hr' hbr hbc her hec).1
    ((show slitBlock (W.rimPlace b) = _ from hbS).trans
      (show slitBlock (W.rimPlace e) = _ from heS).symm)
  have hρ4 : ρ / 4 ≤ 1 / 200 := by linarith [hS.le, hS.pos]
  have hIcc : ∀ k, a l k ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := fun k => abs_le.1 (hS.abs_lt l k).le
  obtain ⟨g, hgc, hg⟩ := exists_slitLevel l (by linarith [hS.pos] : (0 : ℝ) < ρ / 4) hρ4
    (fun t ht => hR.inner l t (abs_le.2 ht) _ ⟨le_rfl, by linarith [hS.pos]⟩) hW.lt_one
  have hgeq : ∀ {k : Fin (n l)} {x : ℝ}, x ∈ Ioo 0 (ρ / 4) →
      ‖slitMap.symm (slitEnd l x (a l k))‖ = c → x = g (a l k) := fun {k x} hx hxc =>
    ((strictAntiOn_norm_slitEnd l (hS.abs_lt l k).le).injOn.eq_iff ⟨hx.1, hx.2.le.trans hρ4⟩
      ⟨(hg _ (hIcc k)).1.1, (hg _ (hIcc k)).1.2.le.trans hρ4⟩).1
        (hxc.trans (hg _ (hIcc k)).2.1.symm)
  set P : ℝ → ℝ := fun t => circlePlace (slitMap.symm (slitEnd l (g t) t))
  have hP : ∀ {w : M} {k : Fin (n l)}, p w = ψ (slitEnd l (g (a l k)) (a l k)) →
      W.rimPlace w = ε * P (a l k) := fun {w k} hw =>
    hW.rimPlace_eq (ray_mem hS k (hg _ (hIcc k)).1).1 hw (hg _ (hIcc k)).2.1
  rw [hgeq hr hbc] at hbr
  rw [hgeq hr' hec] at her
  rw [hP hbr, hP her] at hlt
  have hjj : a l j ≠ a l j' := fun h => hlt.ne (by rw [h])
  have hbetween : ∀ k, a l k ∉ uIoo (a l j) (a l j') := fun k hk => by
    obtain ⟨hmem, -, hX⟩ := ray_mem hS k (hg _ (hIcc k)).1
    obtain ⟨w, hw, ew⟩ := hX
    obtain ⟨q, rfl, hq⟩ := W.exists_space_eq (y := w)
      (by rw [ew, hW.range_base]; exact ⟨_, hmem, rfl⟩)
    have hz : slitCoord c ε (planeProj q) = slitEnd l (g (a l k)) (a l k) := by
      refine hW.injOn (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _))
        (doubleSlitPlane_subset_compl hmem) ?_
      rw [← ew, ← hq, hW.base_eq, comp_apply]
    have hrim : W.space q ∈ W.rim L := ⟨hw, q, by
      show (planeProj q).1 ^ 2 + (planeProj q).2 ^ 2 = 1
      exact
        (norm_slitMap_symm_slitCoord_eq_iff hW.pos hW.lt_one hW.sq_eq _).1
          (hz ▸ (hg _ (hIcc k)).2.1), rfl⟩
    refine hnext _ hrim ?_
    rw [hP hbr, hP her, hP ew]
    rcases strictMonoOn_or_strictAntiOn_circlePlace l hρ4 hgc (c := c)
      (fun t ht => ⟨⟨(hg t ht).1.1, (hg t ht).1.2.le⟩, (hg t ht).2.1⟩) with hm | hm <;>
    rcases lt_or_gt_of_ne hjj with hlt' | hlt' <;>
    rcases sq_eq_one_iff.1 hW.sq_eq with rfl | rfl <;>
    simp only [uIoo_of_lt hlt', uIoo_of_gt hlt', mem_Ioo] at hk <;>
    (have h1 := hm (hIcc j) (hIcc j') ; have h2 := hm (hIcc j') (hIcc j);
     have h3 := hm (hIcc j) (hIcc k); have h4 := hm (hIcc k) (hIcc j');
     have h5 := hm (hIcc k) (hIcc j); have h6 := hm (hIcc j') (hIcc k);
     simp only [P, mem_Ioo] at hlt h1 h2 h3 h4 h5 h6 ⊢; constructor <;> grind)
  rcases lt_or_gt_of_ne hjj with h | h
  · exact ⟨l, j, j', h, fun k => uIoo_of_lt h ▸ hbetween k, b, hb, e, he, hbe,
      ⟨_, (hg _ (hIcc j)).1, hbr⟩, ⟨_, (hg _ (hIcc j')).1, her⟩⟩
  · refine ⟨l, j', j, h, fun k => uIoo_of_gt h ▸ hbetween k, e, he, b, hb, ?_,
      ⟨_, (hg _ (hIcc j')).1, her⟩, ⟨_, (hg _ (hIcc j)).1, hbr⟩⟩
    rw [FibreWindow.IsJoined, ← connectedComponentIn_eq hbe]
    exact mem_connectedComponentIn (W.rim_subset L hb)

end IsSlitWindow

end Canon

end
