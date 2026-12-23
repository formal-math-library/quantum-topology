import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.MonogonSector

/-!
# Sector coordinates at the corner of a monogon

An arc that is the edge of a disc without marked points has sector coordinates at its marked
point: in the centred chart the radius is kept and the angle runs between the two ends of the arc.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {m : S.carrier}

/-- An angle function is shifted by turns into a given window at zero. -/
lemma exists_shift (a : ℝ → ℝ) (c : ℝ) :
    ∃ k : ℤ, a 0 + k * (2 * π) ∈ Ico c (c + 2 * π) := by
  refine ⟨-toIcoDiv Real.two_pi_pos c (a 0), ?_⟩
  have h := toIcoMod_mem_Ico Real.two_pi_pos c (a 0)
  rw [toIcoMod, sub_eq_add_neg, ← neg_zsmul, zsmul_eq_mul] at h
  exact h

/-- Strict conditions at zero hold on a short interval. -/
lemma exists_forall_mem {a b : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (ha : ContinuousOn a (Icc 0 ρ))
    (hb : ContinuousOn b (Icc 0 ρ)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (a 0, b 0) ∈ U) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc 0 R, r ∈ Icc 0 ρ ∧ (a r, b r) ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (((ha.prodMk hb) 0 (left_mem_Icc.2 hρ.le)).preimage_mem_nhdsWithin (hU.mem_nhds h0))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hρ)] with R hR r hr
  have h1 : r ∈ Icc 0 ρ := ⟨hr.1, hr.2.trans (hR.2.le.trans (min_le_right _ _))⟩
  refine ⟨h1, hsub ⟨?_, h1⟩⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
  exact hr.2.trans_lt (hR.2.trans_le (min_le_left _ _))

/-- An angle of positive cosine in the symmetric window of length `2 π`. -/
lemma mem_Ioo_of_cos_pos {θ : ℝ} (hθ : θ ∈ Ico (-π) π) (h : 0 < Real.cos θ) :
    θ ∈ Ioo (-(π / 2)) (π / 2) := by
  by_contra hn
  rcases le_or_gt (π / 2) θ with h' | h'
  · exact h.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith [hθ.2, Real.pi_pos]))
  · have h'' : θ ≤ -(π / 2) := le_of_not_gt fun h'' => hn ⟨h'', h'⟩
    rw [← Real.cos_neg] at h
    exact h.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by linarith [hθ.1, Real.pi_pos]))

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- Near its marked point an arc that is the edge of a disc consists of two polar graphs. -/
theorem exists_isEdgeAngles (hi : D.isArc i = true) (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) :
    ∃ R a b, IsEdgeAngles (D.curve i 0) (D.component i) R a b := by
  obtain ⟨h10, -⟩ := curve_one_eq_curve_zero hi hf hfe
  set m := D.curve i 0
  obtain ⟨R₀, hR₀⟩ := exists_isChartRadius m
  have hend : ∀ β, D.curve i (endParam β) = m := fun β => by
    cases β
    exacts [rfl, h10]
  have hpd : paramDomain (D.isArc i) = Icc 0 1 := by simp [hi, paramDomain]
  obtain ⟨l₀, hl₀, hg₀⟩ := exists_end_graph hi false (hend false)
  obtain ⟨l₁, hl₁, hg₁⟩ := exists_end_graph hi true (hend true)
  set l := min l₀ l₁ / 2
  have hl : 0 < l := half_pos (lt_min hl₀ hl₁)
  have hlmin : l < min l₀ l₁ := half_lt_self (lt_min hl₀ hl₁)
  obtain ⟨ρ₀, hρ₀, a₀, hl2, ha₀, -, hcov₀, hall₀, -, hv₀⟩ :=
    hg₀ l ⟨hl, hlmin.trans_le (min_le_left _ _)⟩
  obtain ⟨ρ₁, hρ₁, a₁, -, ha₁, -, hcov₁, hall₁, -, hv₁⟩ :=
    hg₁ l ⟨hl, hlmin.trans_le (min_le_right _ _)⟩
  simp only [Bool.cond_false, Bool.cond_true] at hcov₀ hall₀ hcov₁ hall₁
  set J := Complex.orthonormalBasisOneI.repr
  set v : Bool → ℂ := fun β => J.symm (endVelocity S (D.curve i) β)
  have hvne : ∀ β, v β ≠ 0 := fun β h => by
    have h' := J.symm.injective (h.trans (map_zero _).symm)
    rw [endVelocity, smul_eq_zero] at h'
    refine D.isTransverse.2.2.1 i (endParam β) (hi ▸ endParam_mem_paramDomain β) ?_
    rw [hi]
    exact h'.resolve_left (by cases β <;> simp)
  -- different directions
  have hdir : ∀ k : ℤ, a₁ 0 ≠ a₀ 0 + k * (2 * π) := fun k hk => by
    refine D.isTransverse.2.2.2.2.2.2.2 i i hi hi false true ((hend false).trans (hend true).symm)
      (by simp) (‖v false‖ / ‖v true‖)
      (div_pos (norm_pos_iff.2 (hvne false)) (norm_pos_iff.2 (hvne true))) ?_
    apply J.symm.injective
    rw [map_smul]
    show v false = (‖v false‖ / ‖v true‖) • v true
    rw [hk, argPoint_add_int_mul] at hv₁
    conv_lhs => rw [show v false = argPoint ‖v false‖ (a₀ 0) from hv₀.symm]
    conv_rhs => arg 2; rw [show v true = argPoint ‖v true‖ (a₀ 0) from hv₁.symm]
    rw [argPoint, argPoint, smul_smul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hvne true))]
  -- into the half plane at a boundary point
  have hcos : cornerHeight m = 0 → ∀ (β : Bool) (a : ℝ → ℝ) (ρ : ℝ), 0 < ρ →
      ContDiffOn ℝ ∞ a (Icc 0 ρ) → argPoint ‖v β‖ (a 0) = v β →
      (∀ r ∈ Icc 0 ρ, ∃ x, cornerCoord m x = argPoint r (a r)) → 0 < Real.cos (a 0) := by
    intro hm β a ρ hρ ha hv hcov
    have hb : (𝓡∂ 2).IsBoundaryPoint (D.curve i (endParam β)) := by
      rw [hend, ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
      have := hR₀.not_isInteriorPoint_cornerInv (z := 0) (by simpa using hR₀.1.le)
          (by simpa using hm)
      rwa [cornerInv_zero] at this
    have h0 := (D.isTransverse.2.2.2.1 i hi β).2 hb
    have hre : (v β).re = endVelocity S (D.curve i) β 0 := by
      rw [← repr_apply_zero, LinearIsometryEquiv.apply_symm_apply]
    rw [← hre, ← hv, re_argPoint] at h0
    refine lt_of_le_of_ne ?_ (Ne.symm fun h => h0 (by rw [h, mul_zero]))
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Real.continuous_cos.tendsto _).comp
      ((ha.continuousOn 0 (left_mem_Icc.2 hρ.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hρ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    obtain ⟨x, hx⟩ := hcov r (Ioo_subset_Icc_self hr)
    have := IsChartRadius.le_re_cornerCoord m x
    rw [hx, hm, add_zero, re_argPoint] at this
    exact nonneg_of_mul_nonneg_right this hr.1
  -- normalise and order the two angles
  set ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  obtain ⟨a, b, ha, hb, hlt, hlt2, hmem, hiff⟩ : ∃ a b : ℝ → ℝ, ContDiffOn ℝ ∞ a (Icc 0 ρ) ∧
      ContDiffOn ℝ ∞ b (Icc 0 ρ) ∧ a 0 < b 0 ∧ b 0 < a 0 + 2 * π ∧
      (cornerHeight m = 0 → -(π / 2) < a 0 ∧ b 0 < π / 2) ∧
      ∀ (r : ℝ) (z : ℂ), (z = argPoint r (a r) ∨ z = argPoint r (b r)) ↔
        (z = argPoint r (a₀ r) ∨ z = argPoint r (a₁ r)) := by
    have hs₀ := ha₀.mono (Icc_subset_Icc_right (min_le_left ρ₀ ρ₁))
    have hs₁ := ha₁.mono (Icc_subset_Icc_right (min_le_right ρ₀ ρ₁))
    rcases (cornerHeight_nonneg m).eq_or_lt with hm | hm
    · obtain ⟨k₀, hk₀⟩ := exists_shift a₀ (-π)
      obtain ⟨k₁, hk₁⟩ := exists_shift a₁ (-π)
      rw [show -π + 2 * π = π by ring] at hk₀ hk₁
      have h₀ := mem_Ioo_of_cos_pos hk₀ (by
        rw [Real.cos_add_int_mul_two_pi]
        exact hcos hm.symm false a₀ ρ₀ hρ₀ ha₀ hv₀ fun r hr => ⟨_, (hcov₀ r hr).choose_spec.2⟩)
      have h₁ := mem_Ioo_of_cos_pos hk₁ (by
        rw [Real.cos_add_int_mul_two_pi]
        exact hcos hm.symm true a₁ ρ₁ hρ₁ ha₁ hv₁ fun r hr => ⟨_, (hcov₁ r hr).choose_spec.2⟩)
      rcases lt_trichotomy (a₀ 0 + k₀ * (2 * π)) (a₁ 0 + k₁ * (2 * π)) with h | h | h
      · exact ⟨fun s => a₀ s + k₀ * (2 * π), fun s => a₁ s + k₁ * (2 * π),
          hs₀.add contDiffOn_const, hs₁.add contDiffOn_const, h,
          by linarith [h₀.1, h₁.2, Real.pi_pos], fun _ => ⟨h₀.1, h₁.2⟩,
          fun r z => by simp only [argPoint_add_int_mul]⟩
      · exact absurd (show a₁ 0 = a₀ 0 + ((k₀ - k₁ : ℤ) : ℝ) * (2 * π) by push_cast; linarith)
          (hdir _)
      · exact ⟨fun s => a₁ s + k₁ * (2 * π), fun s => a₀ s + k₀ * (2 * π),
          hs₁.add contDiffOn_const, hs₀.add contDiffOn_const, h,
          by linarith [h₁.1, h₀.2, Real.pi_pos], fun _ => ⟨h₁.1, h₀.2⟩,
          fun r z => by simp only [argPoint_add_int_mul]; exact or_comm⟩
    · obtain ⟨k, hk⟩ := exists_shift a₁ (a₀ 0)
      refine ⟨a₀, fun s => a₁ s + k * (2 * π), hs₀, hs₁.add contDiffOn_const,
        hk.1.lt_of_ne fun h => hdir (-k) (by push_cast; linarith), hk.2,
        fun h => absurd h hm.ne', fun r z => by simp only [argPoint_add_int_mul]⟩
  -- the arc away from the ends
  set K := D.curve i '' Icc l (1 - l)
  have hsub : Icc l (1 - l) ⊆ paramDomain (D.isArc i) := hpd ▸ Icc_subset_Icc hl.le (by linarith)
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((D.isTransverse.continuousOn i).mono hsub)
  have hmK : m ∉ K := by
    rintro ⟨t, ht, he⟩
    have hmarked : m ∈ S.marked := hend false ▸ D.isTransverse.end_mem_marked hi false
    rw [← he, D.isTransverse.mem_marked_iff (hsub ht)] at hmarked
    obtain ⟨-, β, rfl⟩ := hmarked
    cases β <;> simp [endParam] at ht <;> linarith
  obtain ⟨R, hRpos, hRR₀, hangle, hdisj⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((eventually_le_nhds hR₀.1).filter_mono nhdsWithin_le_nhds |>.and
    ((exists_forall_mem hρ ha.continuousOn hb.continuousOn
      (U := {p | p.1 < p.2 ∧ p.2 < p.1 + 2 * π ∧
        (cornerHeight m = 0 → -(π / 2) < p.1 ∧ p.2 < π / 2)}) (by
        by_cases hm : cornerHeight m = 0
        · simp only [hm, true_implies]
          exact (isOpen_lt continuous_fst continuous_snd).inter
            ((isOpen_lt continuous_snd (continuous_fst.add continuous_const)).inter
              ((isOpen_lt continuous_const continuous_fst).inter
                (isOpen_lt continuous_snd continuous_const)))
        · simp only [hm, false_implies, and_true]
          exact (isOpen_lt continuous_fst continuous_snd).inter
            (isOpen_lt continuous_snd (continuous_fst.add continuous_const)))
      ⟨hlt, hlt2, hmem⟩).and (hR₀.eventually_disjoint hK hmK)))).exists
  have hRρ : R ≤ ρ := (hangle R ⟨hRpos.le, le_rfl⟩).1.2
  refine ⟨R, a, b, ⟨hR₀.mono hRpos hRR₀, ha.mono (Icc_subset_Icc_right hRρ),
    hb.mono (Icc_subset_Icc_right hRρ), fun r hr => (hangle r hr).2.1,
    fun r hr => (hangle r hr).2.2.1, fun hm r hr => (hangle r hr).2.2.2 hm, fun z hz hz' => ?_⟩⟩
  rw [hiff]
  have hcoord := hR₀.cornerCoord_cornerInv (hz.trans hRR₀) hz'
  constructor
  · rintro ⟨t, ht, he⟩
    rw [hpd] at ht
    rcases le_or_gt t l with htl | htl
    · obtain ⟨-, hc, -⟩ := hall₀ t ⟨ht.1, htl⟩
      rw [he, hcoord] at hc
      exact .inl hc
    rcases le_or_gt (1 - l) t with htr | htr
    · obtain ⟨-, hc, -⟩ := hall₁ (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [sub_sub_cancel, he, hcoord] at hc
      exact .inr hc
    · exact absurd ⟨t, ⟨htl.le, htr.le⟩, he⟩
        (Set.disjoint_left.1 hdisj ⟨z, ⟨hz, hz'⟩, rfl⟩)
  · rintro (hzp | hzp)
    · obtain ⟨u, hu, hc⟩ := hcov₀ ‖z‖ ⟨norm_nonneg z, hz.trans (hRρ.trans (min_le_left _ _))⟩
      rw [← hzp] at hc
      exact ⟨u, hpd ▸ ⟨hu.1, by linarith [hu.2]⟩, by
        rw [← hc, IsChartRadius.cornerInv_cornerCoord (hall₀ u hu).1]⟩
    · obtain ⟨u, hu, hc⟩ := hcov₁ ‖z‖ ⟨norm_nonneg z, hz.trans (hRρ.trans (min_le_right _ _))⟩
      rw [← hzp] at hc
      exact ⟨1 - u, hpd ▸ ⟨by linarith [hu.2], by linarith [hu.1]⟩, by
        rw [← hc, IsChartRadius.cornerInv_cornerCoord (hall₁ u hu).1]⟩

end CurveDiagram

lemma cornerAngle_mem_Icc {a b : ℝ → ℝ} {r φ : ℝ} (h : a r ≤ b r)
    (hφ : φ ∈ Icc (-(π / 2)) (π / 2)) : cornerAngle a b r φ ∈ Icc (a r) (b r) := by
  have h1 : 0 ≤ φ / π + 1 / 2 := by
    rw [div_add_div _ _ Real.pi_ne_zero two_ne_zero]
    exact div_nonneg (by linarith [hφ.1]) (by positivity)
  have h2 : φ / π + 1 / 2 ≤ 1 := by
    rw [div_add_div _ _ Real.pi_ne_zero two_ne_zero, div_le_one (by positivity)]
    linarith [hφ.2]
  constructor <;> rw [cornerAngle] <;> nlinarith

lemma cornerAngle_mem_Ioo {a b : ℝ → ℝ} {r φ η : ℝ} (h : a r < b r) (h' : b r < a r + 2 * π)
    (hη : 0 < η) (hφ : |φ| < π / 2 + η) :
    cornerAngle a b r φ ∈ Ioo (a r - 2 * η) (b r + 2 * η) := by
  set t := φ / π + 1 / 2
  have he : t * π = φ + π / 2 := by
    rw [show t = φ / π + 1 / 2 from rfl, add_mul, div_mul_cancel₀ _ Real.pi_ne_zero]; ring
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  have hd : (b r - a r) / π < 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hd0 : 0 < (b r - a r) / π := div_pos (by linarith) Real.pi_pos
  have e : t * (b r - a r) = (φ + π / 2) * ((b r - a r) / π) := by
    rw [← he, mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hπ : π * ((b r - a r) / π) = b r - a r := mul_div_cancel₀ _ Real.pi_ne_zero
  rw [cornerAngle, show (φ / π + 1 / 2) * (b r - a r) = (φ + π / 2) * ((b r - a r) / π) from e]
  generalize (b r - a r) / π = q at hd hd0 hπ
  constructor
  · nlinarith [mul_pos hη (sub_pos.2 hd), mul_pos hd0 (show 0 < φ + π / 2 + η by linarith)]
  · nlinarith [mul_pos hη (sub_pos.2 hd), mul_pos hd0 (show 0 < π / 2 + η - φ by linarith)]

/-- The map from sector coordinates to the centred chart. -/
def sectorPlane (a b : ℝ → ℝ) (v : ℂ) : ℂ := argPoint ‖v‖ (cornerAngle a b ‖v‖ v.arg)

lemma contDiffAt_sectorPlane {a b : ℝ → ℝ} {R : ℝ} (ha : ContDiffOn ℝ ∞ a (Icc 0 R))
    (hb : ContDiffOn ℝ ∞ b (Icc 0 R)) {v : ℂ} (hv : v ∈ Complex.slitPlane) (hR : ‖v‖ < R) :
    ContDiffAt ℝ ∞ (sectorPlane a b) v := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) v :=
    contDiffAt_norm ℝ (Complex.slitPlane_ne_zero hv)
  have hI : Icc 0 R ∈ 𝓝 ‖v‖ := Icc_mem_nhds (norm_pos_iff.2 (Complex.slitPlane_ne_zero hv)) hR
  have harg : ContDiffAt ℝ ∞ Complex.arg v := by
    refine (Complex.imCLM.contDiff.contDiffAt.comp v
      ((Complex.contDiffAt_log (n := ∞) hv).restrict_scalars ℝ)).congr_of_eventuallyEq ?_
    exact .of_forall fun w => (Complex.log_im w).symm
  have ha' := (ha.contDiffAt hI).comp (f := fun w : ℂ => ‖w‖) v hn
  have hb' := (hb.contDiffAt hI).comp (f := fun w : ℂ => ‖w‖) v hn
  exact contDiff_argPoint.contDiffAt.comp (f := fun w : ℂ =>
    (‖w‖, cornerAngle a b ‖w‖ w.arg)) v
      (hn.prodMk (ha'.add (((harg.div_const π).add contDiffAt_const).mul (hb'.sub ha'))))

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- An arc bounding an empty disc has sector coordinates at its marked point. -/
theorem exists_cornerSector (hi : D.isArc i = true) (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) :
    ∃ (R : ℝ) (a b : ℝ → ℝ) (T : CornerSector f (D.curve i 0)),
      IsDiscSector (D.curve i 0) f R a b ∧ T.radius = R ∧
        (∀ v, T.map v = cornerInv (D.curve i 0) (sectorPlane a b v)) := by
  set m := D.curve i 0
  set J := Complex.orthonormalBasisOneI.repr
  set κ := PlaneCoords.chart m (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨R₀, a₀, b₀, hE⟩ := exists_isEdgeAngles hi hf hfe
  rw [← hfe] at hE
  obtain ⟨a, b, hsec₀⟩ := exists_isDiscSector hf hE
  clear hE a₀ b₀
  have hR₀ := hsec₀.1.isChartRadius
  have h00 : (0 : ℝ) ∈ Icc 0 R₀ := ⟨le_rfl, hR₀.1.le⟩
  obtain ⟨μ, hμ, hμ1, hμ2⟩ : ∃ μ > (0 : ℝ), b 0 < a 0 + 2 * π - μ ∧
      (cornerHeight m = 0 → -(π / 2) + μ < a 0 ∧ b 0 < π / 2 - μ) := by
    by_cases hm : cornerHeight m = 0
    · obtain ⟨h1, h2⟩ := hsec₀.1.mem_Ioo hm 0 h00
      have h3 := hsec₀.1.lt 0 h00
      refine ⟨min (a 0 + π / 2) (π / 2 - b 0) / 2, half_pos (lt_min (by linarith) (by linarith)),
        ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
        linarith [min_le_left (a 0 + π / 2) (π / 2 - b 0), min_le_right (a 0 + π / 2) (π / 2 - b 0),
          Real.pi_pos]
    · exact ⟨(a 0 + 2 * π - b 0) / 2, half_pos (by linarith [hsec₀.1.lt_add 0 h00]),
        by linarith [hsec₀.1.lt_add 0 h00], fun h => absurd h hm⟩
  set M : Set S.carrier := (S.marked : Set S.carrier) \ {m}
  obtain ⟨R, hRpos, hRR₀, hangle, hdisj⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and ((eventually_le_nhds hR₀.1).filter_mono nhdsWithin_le_nhds |>.and
    ((exists_forall_mem hR₀.1 hsec₀.1.contDiffOn_fst.continuousOn
      hsec₀.1.contDiffOn_snd.continuousOn
      (U := {p | p.2 < p.1 + 2 * π - μ ∧
        (cornerHeight m = 0 → -(π / 2) + μ < p.1 ∧ p.2 < π / 2 - μ)}) (by
        by_cases hm : cornerHeight m = 0
        · simp only [hm, true_implies]
          exact (isOpen_lt continuous_snd ((continuous_fst.add continuous_const).sub
            continuous_const)).inter ((isOpen_lt continuous_const continuous_fst).inter
              (isOpen_lt continuous_snd continuous_const))
        · simp only [hm, false_implies, and_true]
          exact isOpen_lt continuous_snd ((continuous_fst.add continuous_const).sub
            continuous_const))
      ⟨hμ1, hμ2⟩).and (hR₀.eventually_disjoint
        ((S.marked.finite_toSet.sdiff (t := {m})).isCompact) (fun h => h.2 rfl))))).exists
  have hsec := hsec₀.mono hRpos hRR₀
  have hR := hsec.1.isChartRadius
  set η := μ / 4
  have hη : 0 < η := by positivity
  -- angles in the sector
  have hang : ∀ v ∈ slitSector R η, ‖v‖ ∈ Ioc 0 R ∧
      cornerAngle a b ‖v‖ v.arg ∈ Ioo (a ‖v‖ - μ / 2) (b ‖v‖ + μ / 2) ∧
      (cornerHeight m = 0 → cornerAngle a b ‖v‖ v.arg ∈ Ioo (-(π / 2)) (π / 2)) ∧
      b ‖v‖ + μ / 2 < a ‖v‖ - μ / 2 + 2 * π := fun v hv => by
    have hr : ‖v‖ ∈ Ioc 0 R := ⟨norm_pos_iff.2 (Complex.slitPlane_ne_zero hv.1), hv.2.1.le⟩
    have hr' := Ioc_subset_Icc_self hr
    have hθ := cornerAngle_mem_Ioo (hsec.1.lt _ hr') (hsec.1.lt_add _ hr') hη hv.2.2
    rw [show 2 * η = μ / 2 by simp [η]; ring] at hθ
    obtain ⟨-, hw, hb⟩ := hangle _ hr'
    refine ⟨hr, hθ, fun hm => ?_, by linarith⟩
    obtain ⟨k1, k2⟩ := hb hm
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hdom : ∀ v ∈ slitSector R η, ‖sectorPlane a b v‖ = ‖v‖ ∧
      0 < (sectorPlane a b v).re + cornerHeight m := fun v hv => by
    obtain ⟨hr, -, hb, -⟩ := hang v hv
    exact ⟨by rw [sectorPlane, norm_argPoint, abs_of_pos hr.1], re_add_pos_argPoint hR hr hb⟩
  have hcoord : ∀ v ∈ slitSector R η,
      cornerCoord m (cornerInv m (sectorPlane a b v)) = sectorPlane a b v := fun v hv =>
    hR.cornerCoord_cornerInv ((hdom v hv).1.le.trans hv.2.1.le) (hdom v hv).2.le
  have hne : ∀ v ∈ slitSector R η, cornerInv m (sectorPlane a b v) ≠ m := fun v hv h => by
    have h' := hcoord v hv
    rw [h, cornerCoord_self] at h'
    have h'' := congrArg norm h'
    rw [(hdom v hv).1, norm_zero] at h''
    exact (hang v hv).1.1.ne h''
  have hz0 : ∀ v ∈ slitSector R η, sectorPlane a b v ∈ {z : ℂ | ‖z‖ < R ∧
      0 < z.re + cornerHeight m} :=
    fun v hv => ⟨(hdom v hv).1.trans_lt hv.2.1, (hdom v hv).2⟩
  have hsmooth : ∀ v ∈ slitSector R η,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun w => cornerInv m (sectorPlane a b w)) v := fun v hv => by
    have hP := contDiffAt_sectorPlane hsec.1.contDiffOn_fst hsec.1.contDiffOn_snd hv.1 hv.2.1
    have hO : {z : ℂ | ‖z‖ < R ∧ 0 < z.re + cornerHeight m} ∈ 𝓝 (sectorPlane a b v) :=
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const
        (Complex.continuous_re.add continuous_const))).mem_nhds (hz0 v hv)
    have hinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (cornerInv m) (sectorPlane a b v) :=
      (κ.contMDiffOn_invFun.comp J.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
        fun z (hz : z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.re + cornerHeight m}) =>
          hR.2.2 z hz.1.le hz.2.le).contMDiffAt hO
    exact hinv.comp v hP.contMDiffAt
  have hinj : InjOn (fun w => cornerInv m (sectorPlane a b w)) (slitSector R η) := by
    intro v hv w hw he
    have he' := congrArg (cornerCoord m) he
    simp only [hcoord v hv, hcoord w hw] at he'
    obtain ⟨hn, k, hk⟩ := (argPoint_eq_iff (hang v hv).1.1 (norm_nonneg w)).1 he'
    obtain ⟨-, hθv, -, hwid⟩ := hang v hv
    obtain ⟨-, hθw, -, -⟩ := hang w hw
    rw [← hn] at hθw hk
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθv.1, hθw.2, Real.pi_pos]
    have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [hθv.2, hθw.1, Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    rw [Int.cast_zero, zero_mul, add_zero, cornerAngle, cornerAngle, add_right_inj] at hk
    have hd := sub_ne_zero.2 (hsec.1.lt _ (Ioc_subset_Icc_self (hang v hv).1)).ne'
    have harg := (div_left_inj' Real.pi_ne_zero).1 (add_right_cancel (mul_right_cancel₀ hd hk))
    rw [← argPoint_norm_arg v, ← argPoint_norm_arg w, hn, harg]
  have himm : ∀ v ∈ slitSector R η,
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun w => cornerInv m (sectorPlane a b w)) v) := by
    intro v hv
    obtain ⟨hr, -, -, -⟩ := hang v hv
    set θ₀ := cornerAngle a b ‖v‖ v.arg
    set ψ : ℂ → ℝ := fun z => (Complex.log (z * (Circle.exp (-θ₀) : ℂ))).im + θ₀
    set Q : ℂ → ℂ := fun z =>
      argPoint ‖z‖ (π * ((ψ z - a ‖z‖) / (b ‖z‖ - a ‖z‖) - 1 / 2))
    set z₀ := sectorPlane a b v
    have hz₀ : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [(hdom v hv).1]; exact hr.1.ne')
    have hI : Icc 0 R ∈ 𝓝 ‖z₀‖ :=
      Icc_mem_nhds (norm_pos_iff.2 hz₀) ((hdom v hv).1.trans_lt hv.2.1)
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z₀ := contDiffAt_norm ℝ hz₀
    have hψ : ContDiffAt ℝ ∞ ψ z₀ := by
      refine (Complex.imCLM.contDiff.contDiffAt.comp z₀ (ContDiffAt.comp
        (f := fun z : ℂ => z * (Circle.exp (-θ₀) : ℂ)) z₀
        ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ)
        (contDiffAt_id.mul contDiffAt_const))).add contDiffAt_const
      show z₀ * (Circle.exp (-θ₀) : ℂ) ∈ Complex.slitPlane
      rw [show z₀ = argPoint ‖v‖ θ₀ from rfl, mul_argPoint, add_neg_cancel]
      exact .inl (by rw [re_argPoint, Real.cos_zero, mul_one]; exact hr.1)
    have hQ : ContDiffAt ℝ ∞ Q z₀ := by
      have ha' := (hsec.1.contDiffOn_fst.contDiffAt hI).comp (f := fun z : ℂ => ‖z‖) z₀ hn
      have hb' := (hsec.1.contDiffOn_snd.contDiffAt hI).comp (f := fun z : ℂ => ‖z‖) z₀ hn
      refine contDiff_argPoint.contDiffAt.comp
        (f := fun z : ℂ => (‖z‖, π * ((ψ z - a ‖z‖) / (b ‖z‖ - a ‖z‖) - 1 / 2))) z₀
        (hn.prodMk (contDiffAt_const.mul (((hψ.sub ha').div (hb'.sub ha') ?_).sub
          contDiffAt_const)))
      simp only [comp_apply, show ‖z₀‖ = ‖v‖ from (hdom v hv).1]
      exact sub_ne_zero.2 (hsec.1.lt _ (Ioc_subset_Icc_self hr)).ne'
    have hev : (fun w => Q (cornerCoord m (cornerInv m (sectorPlane a b w)))) =ᶠ[𝓝 v] id := by
      have hang' : Tendsto (fun w : ℂ => cornerAngle a b ‖w‖ w.arg) (𝓝 v) (𝓝 θ₀) := by
        have hI' : Icc 0 R ∈ 𝓝 ‖v‖ := Icc_mem_nhds hr.1 hv.2.1
        have ha' := (hsec.1.contDiffOn_fst.continuousOn.continuousAt hI').comp
          continuous_norm.continuousAt
        have hb' := (hsec.1.contDiffOn_snd.continuousOn.continuousAt hI').comp
          continuous_norm.continuousAt
        exact ha'.add ((((Complex.continuousAt_arg hv.1).div_const π).add continuousAt_const).mul
          (hb'.sub ha'))
      filter_upwards [(isOpen_slitSector R η).mem_nhds hv, eventually_log_im_eq
        (r := fun w : ℂ => ‖w‖) ((continuous_norm.tendsto v).eventually (lt_mem_nhds hr.1)) hang']
        with w hw hwlog
      have hd := sub_ne_zero.2 (hsec.1.lt _ (Ioc_subset_Icc_self (hang w hw).1)).ne'
      simp only [hcoord w hw, Q, id, show ‖sectorPlane a b w‖ = ‖w‖ from (hdom w hw).1]
      rw [show ψ (sectorPlane a b w) = cornerAngle a b ‖w‖ w.arg from hwlog, cornerAngle,
        add_sub_cancel_left, mul_div_cancel_right₀ _ hd, add_sub_cancel_right,
        mul_div_cancel₀ _ Real.pi_ne_zero, argPoint_norm_arg]
    have hsrc : cornerInv m z₀ ∈ κ.source :=
      κ.toPartialEquiv.map_target (hR.2.2 z₀ (hz0 v hv).1.le (hz0 v hv).2.le)
    have hc : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (cornerCoord m) (cornerInv m z₀) :=
      J.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp _
        (κ.contMDiffOn_toFun.contMDiffAt (κ.open_source.mem_nhds hsrc))
    have hG : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (Q ∘ cornerCoord m) (cornerInv m z₀) :=
      (ContMDiffAt.comp (cornerInv m z₀)
        (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q (cornerCoord m (cornerInv m z₀)) by
          rw [hcoord v hv]; exact hQ.contMDiffAt) hc).mdifferentiableAt (by simp)
    have hid := mfderiv_comp v hG ((hsmooth v hv).mdifferentiableAt (by simp))
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((Q ∘ cornerCoord m) ∘ fun w =>
        cornerInv m (sectorPlane a b w))
      v = ContinuousLinearMap.id ℝ _ from hev.mfderiv_eq.trans mfderiv_id] at hid
    intro x y hxy
    exact (DFunLike.congr_fun hid x).trans
      ((congrArg (mfderiv _ _ (Q ∘ cornerCoord m) _) hxy).trans (DFunLike.congr_fun hid y).symm)
  have hre : ∀ v ∈ slitSector R η, ‖v‖ ≤ R / 2 → cornerInv m (sectorPlane a b v) ∈
      cornerInv m '' {z | ‖z‖ ≤ R / 2 ∧ 0 ≤ z.re + cornerHeight m} := fun v hv h =>
    ⟨_, ⟨(hdom v hv).1.trans_le h, (hdom v hv).2.le⟩, rfl⟩
  have hhalf : ∀ v ∈ halfDisc (R / 2), v ∈ slitSector R η ∧
      v.arg ∈ Icc (-(π / 2)) (π / 2) := fun v hv =>
    ⟨mem_slitSector_of_re_nonneg hη hv.1 hv.2.1 (by linarith [hv.2.2, mem_Ioi.1 hRpos]),
      arg_mem_of_re_nonneg hv.1⟩
  refine ⟨R, a, b, {
    map := fun v => cornerInv m (sectorPlane a b v)
    radius := R
    excess := η
    nhd := cornerInv m '' {z | ‖z‖ ≤ R / 2 ∧ 0 ≤ z.re + cornerHeight m}
    radius_pos := hRpos
    excess_pos := hη
    contMDiffAt := hsmooth
    injOn := hinj
    injective_mfderiv := himm
    mem_freePoints := fun v hv => ⟨hR.isInteriorPoint_cornerInv
      ((hdom v hv).1.trans_le hv.2.1.le) (hdom v hv).2, fun h => Set.disjoint_left.1 hdisj
        ⟨_, ⟨(hdom v hv).1.trans_le hv.2.1.le, (hdom v hv).2.le⟩, rfl⟩ ⟨h, hne v hv⟩⟩
    isClosed_nhd := hR.isClosed_image (half_le_self hRpos.le)
    nhd_mem := IsChartRadius.image_mem_nhds (half_pos hRpos)
    map_mem_nhd := hre
    norm_le := ?_
    range_inter := ?_
    edge_inter := ?_ }, hsec, rfl, fun v => rfl⟩
  · rintro v hv ⟨z, ⟨hz, hz'⟩, he⟩
    have he' := congrArg (cornerCoord m) he
    rw [hR.cornerCoord_cornerInv (hz.trans (half_le_self hRpos.le)) hz', hcoord v hv] at he'
    rw [← (hdom v hv).1, ← he']
    exact hz
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨hx, z, ⟨hz, hz'⟩, rfl⟩
      rcases eq_or_ne z 0 with rfl | hzne
      · exact .inl (cornerInv_zero m)
      have hzR := hz.trans (half_le_self hRpos.le)
      obtain ⟨θ, hθ, hzθ⟩ := (hsec.2 z hzR hz').1 hx
      have hd := sub_pos.2 (hsec.1.lt ‖z‖ ⟨norm_nonneg z, hzR⟩)
      set φ := π * ((θ - a ‖z‖) / (b ‖z‖ - a ‖z‖) - 1 / 2)
      have hφ : φ ∈ Icc (-(π / 2)) (π / 2) := by
        have h0 : 0 ≤ (θ - a ‖z‖) / (b ‖z‖ - a ‖z‖) := div_nonneg (by linarith [hθ.1]) hd.le
        have h1 : (θ - a ‖z‖) / (b ‖z‖ - a ‖z‖) ≤ 1 := (div_le_one hd).2 (by linarith [hθ.2])
        constructor <;> simp only [φ] <;> nlinarith [Real.pi_pos]
      have hzp := norm_pos_iff.2 hzne
      have harg : (argPoint ‖z‖ φ).arg = φ :=
        arg_argPoint hzp ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
      refine .inr ⟨argPoint ‖z‖ φ, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [re_argPoint]
        exact mul_nonneg hzp.le (Real.cos_nonneg_of_mem_Icc hφ)
      · exact norm_ne_zero_iff.1 (by rw [norm_argPoint, abs_of_pos hzp]; exact hzp.ne')
      · rw [norm_argPoint, abs_of_pos hzp]; exact hz
      · show cornerInv m (sectorPlane a b (argPoint ‖z‖ φ)) = cornerInv m z
        rw [sectorPlane, norm_argPoint, abs_of_pos hzp, harg, cornerAngle]
        rw [show φ / π + 1 / 2 = (θ - a ‖z‖) / (b ‖z‖ - a ‖z‖) by
          simp only [φ]; rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]; ring,
          div_mul_cancel₀ _ hd.ne', add_sub_cancel, ← hzθ]
    · rintro x (rfl | ⟨v, hv, rfl⟩)
      · refine ⟨?_, 0, ⟨by simpa using (half_pos hRpos).le, by simpa using cornerHeight_nonneg m⟩,
          cornerInv_zero m⟩
        obtain ⟨z, -, hz⟩ := hfe.symm.subset
          (show m ∈ D.component i from ⟨0, by simp [hi, paramDomain], rfl⟩)
        exact ⟨z, hz⟩
      · obtain ⟨hs, harg⟩ := hhalf v hv
        refine ⟨(hsec.2 _ ((hdom v hs).1.trans_le hs.2.1.le) (hdom v hs).2.le).2
          ⟨cornerAngle a b ‖v‖ v.arg, ?_, ?_⟩, hre v hs hv.2.2⟩
        · rw [(hdom v hs).1]
          exact cornerAngle_mem_Icc (hsec.1.lt _ (Ioc_subset_Icc_self (hang v hs).1)).le harg
        · rw [(hdom v hs).1]; rfl
  · intro v hv
    obtain ⟨hs, harg⟩ := hhalf v hv
    obtain ⟨hr, -, -, -⟩ := hang v hs
    have hr' := Ioc_subset_Icc_self hr
    have hin := cornerAngle_mem_Icc (hsec.1.lt _ hr').le harg
    have hd := sub_pos.2 (hsec.1.lt _ hr')
    have hwid := hsec.1.lt_add _ hr'
    have key : ∀ x ∈ Icc (a ‖v‖) (b ‖v‖),
        (sectorPlane a b v = argPoint ‖v‖ x ↔ cornerAngle a b ‖v‖ v.arg = x) := fun x hx => by
      refine ⟨fun he => ?_, fun he => by rw [sectorPlane, he]⟩
      obtain ⟨-, k, hk⟩ := (argPoint_eq_iff hr.1 hr.1.le).1 he
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; nlinarith [hin.1, hx.2, Real.pi_pos]
      have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [hin.2, hx.1, Real.pi_pos]
      norm_cast at h1 h2
      obtain rfl : k = 0 := by omega
      simpa using hk.symm
    rw [hsec.1.mem_iff _ ((hdom v hs).1.trans_le hs.2.1.le) (hdom v hs).2.le, (hdom v hs).1,
      key _ (left_mem_Icc.2 (by linarith)), key _ (right_mem_Icc.2 (by linarith))]
    conv_lhs => rw [← cornerAngle_neg a b ‖v‖]; arg 2; rw [← cornerAngle_pos a b ‖v‖]
    simp only [cornerAngle, add_right_inj, mul_left_inj' hd.ne', add_left_inj,
      div_left_inj' Real.pi_ne_zero]
    constructor
    · intro h
      rw [← argPoint_norm_arg v, re_argPoint]
      rcases h with h | h <;> simp [h]
    · intro h
      rcases lt_trichotomy v.im 0 with him | him | him
      · exact .inl (Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h, him⟩)
      · exact absurd (Complex.ext h him) hv.2.1
      · exact .inr (Complex.arg_eq_pi_div_two_iff.2 ⟨h, him⟩)

end CurveDiagram

end Canon.MarkedSurface

end
