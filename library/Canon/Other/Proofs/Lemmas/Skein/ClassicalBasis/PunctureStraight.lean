import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Straight equally spaced arcs at a puncture

A diagram without crossings is isotopic to one whose arcs near a puncture are segments of rays
with equally spaced angles: first the first pieces of the arcs are replaced by their tangents,
then the rays are turned without passing one another.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S) (Q : PunctureChart S)

/-- Pieces at the puncture which are segments of rays, with the angles `θ`, across the ball. -/
structure IsStraight (R : ℝ) (ℓ σ θ : D.EndsAt (Q.toFun 0) → ℝ) : Prop
    extends D.HasEndPieces Q R ℓ where
  speed_pos : ∀ e, 0 < σ e
  radius : ∀ e, σ e * ℓ e = R
  endPath_eq : ∀ e, ∀ u ∈ Icc 0 (ℓ e), D.endPath Q e u = polarPlane (σ e * u) (θ e)

variable {D Q} {R : ℝ}

instance (x : S.carrier) : Finite (D.EndsAt x) := Subtype.finite

lemma continuousAt_endCurve (e : D.EndsAt (Q.toFun 0)) :
    ContinuousWithinAt (D.endCurve e.1) (Icc 0 1) 0 :=
  ((D.isTransverse.continuousOn e.1.1.1).comp (contDiff_orient _).continuous.continuousOn
    fun _ hu => orient_mem_paramDomain e hu) 0 (left_mem_Icc.2 zero_le_one)

/-- Short pieces at the puncture hold all points of the diagram near it. -/
theorem exists_hasEndPieces (D : CurveDiagram S) (Q : PunctureChart S)
    {P : D.EndsAt (Q.toFun 0) → ℝ → Prop} (hP : ∀ e, ∀ᶠ l in 𝓝[>] (0 : ℝ), P e l) :
    ∃ ℓ R, 0 < R ∧ (∀ e, P e (ℓ e)) ∧ D.HasEndPieces Q R ℓ := by
  have key : ∀ e : D.EndsAt (Q.toFun 0), ∀ᶠ l in 𝓝[>] (0 : ℝ),
      P e l ∧ 0 < l ∧ l < 1 / 2 ∧ ∀ u ∈ Icc 0 l, D.endCurve e.1 u ∈ range Q.toFun := by
    intro e
    have h := continuousAt_endCurve e (Q.isOpenMap.isOpen_range.mem_nhds
      ⟨0, (endCurve_zero e).symm⟩)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
    filter_upwards [hP e, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (lt_min hδ (show (0 : ℝ) < 1 / 2 by norm_num)))] with l hl hl0 hlt
    rw [Set.mem_Iio, lt_min_iff] at hlt
    refine ⟨hl, hl0, hlt.2, fun u hu => hsub ⟨?_, hu.1, by linarith [hu.2]⟩⟩
    simpa [abs_of_nonneg hu.1] using hu.2.trans_lt hlt.1
  choose ℓ hℓ using fun e => (key e).exists
  set K := ⋃ i, D.curve i '' {t | t ∈ Icc (0 : ℝ) 1 ∧
    ∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i → ℓ e ≤ orient (!e.1.1.2) t}
  have hc : ∀ i, IsCompact {t | t ∈ Icc (0 : ℝ) 1 ∧
      ∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i → ℓ e ≤ orient (!e.1.1.2) t} := fun i =>
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter
      (show IsClosed {t | ∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i → ℓ e ≤ orient (!e.1.1.2) t} by
        simp only [ofPred_forall]
        exact isClosed_iInter fun e => isClosed_iInter fun _ =>
          isClosed_le continuous_const (contDiff_orient _).continuous)) fun _ h => h.1
  have hK : IsClosed K := (isCompact_iUnion fun i => (hc i).image_of_continuousOn
    ((D.isTransverse.continuousOn i).mono fun t ht => D.Icc_subset_paramDomain i ht.1)).isClosed
  have hQ0 : Q.toFun 0 ∉ K := by
    intro h
    obtain ⟨i, t, ⟨ht, hold⟩, htx⟩ := mem_iUnion.1 h
    obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain i ht)).1
      (htx ▸ Q.zero_mem_marked)
    let e : D.EndsAt (Q.toFun 0) := ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, htx⟩
    have := hold e rfl
    have h0 : orient (!b) (endParam b) = 0 := by cases b <;> simp [endParam]
    rw [h0] at this
    linarith [(hℓ e).2.1]
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage Q.contMDiff.continuous) 0
    hQ0
  refine ⟨ℓ, R, hR, fun e => (hℓ e).1, fun e => (hℓ e).2.1, fun e => (hℓ e).2.2.1,
    fun e => (hℓ e).2.2.2, fun i t ht ⟨y, hy, hyx⟩ => ?_⟩
  rcases hi : D.isArc i with _ | _
  · exfalso
    refine hball hy (mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      fun e he => ?_⟩, ?_⟩)
    · have := endsAt_isArc e
      rw [he, hi] at this
      simp at this
    · rw [hyx, Int.fract, sub_eq_add_neg]
      simpa using (D.isTransverse.periodic hi).int_mul (-⌊t⌋) t
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [hi] at ht
    by_contra hno
    refine hball hy (mem_iUnion.2 ⟨i, t, ⟨ht', fun e he => ?_⟩, hyx.symm⟩)
    by_contra hlt
    exact hno ⟨e, he, _, ⟨(orient_mem_Icc _ ht').1, not_le.1 hlt⟩, (orient_orient _ _).symm⟩

section Pieces

variable {ℓ : D.EndsAt (Q.toFun 0) → ℝ} (P : D.HasEndPieces Q R ℓ)
include P

lemma contDiffOn_endPath (e : D.EndsAt (Q.toFun 0)) :
    ContDiffOn ℝ ∞ (D.endPath Q e) (Icc 0 (ℓ e)) := by
  refine ContMDiffOn.contDiffOn ?_
  exact Q.coords.contMDiffOn_toFun.comp ((D.isTransverse.contMDiffOn e.1.1.1).comp
    (contDiff_orient _).contMDiff.contMDiffOn fun u hu =>
      orient_mem_paramDomain e ⟨hu.1, by linarith [hu.2, P.lt_half e]⟩) (P.mem_range e)

/-- The paths start with the inward velocities of the ends. -/
lemma derivWithin_endPath_zero (e : D.EndsAt (Q.toFun 0)) :
    derivWithin (D.endPath Q e) (Icc 0 (ℓ e)) 0 =
      Q.coords.differential (Q.toFun 0) (D.endVec e.1) := by
  refine HasDerivWithinAt.derivWithin ?_
    (uniqueDiffOn_Icc (P.pos e) 0 (left_mem_Icc.2 (P.pos e).le))
  have harc := endsAt_isArc e
  have hs := D.isTransverse.contMDiffOn e.1.1.1
  have hx : D.curve e.1.1.1 (orient (!e.1.1.2) 0) = Q.toFun 0 := endCurve_zero e
  have h := PlaneCoords.hasDerivWithinAt_comp hs
    (orient_mem_paramDomain e (left_mem_Icc.2 zero_le_one))
    (show _ ∈ range Q.toFun from ⟨0, hx.symm⟩)
    (κ := Q.coords)
  have h2 := h.scomp (0 : ℝ) (hasDerivAt_orient (!e.1.1.2) 0).hasDerivWithinAt
    (s := Icc 0 (ℓ e)) fun u hu => orient_mem_paramDomain e ⟨hu.1, by linarith [hu.2, P.lt_half e]⟩
  refine h2.congr_deriv ?_
  rw [hx, ← map_smul, endVec, endVelocity, orient_zero, Bool.not_not, harc]
  congr 2
  cases e.1.1.2 <;> simp [signOf]

/-- The pieces of a diagram without crossings are apart outside the puncture. -/
lemma eq_of_endPath_eq (hD : D.IsCrossingless) {e e' : D.EndsAt (Q.toFun 0)} {u u' : ℝ}
    (hu : u ∈ Ioc 0 (ℓ e)) (hu' : u' ∈ Ioc 0 (ℓ e'))
    (h : D.endPath Q e u = D.endPath Q e' u') : e = e' ∧ u = u' := by
  have hin : ∀ f : D.EndsAt (Q.toFun 0), ∀ v ∈ Ioc 0 (ℓ f),
      orient (!f.1.1.2) v ∈ Ioo (0 : ℝ) 1 := fun f v hv => by
    have := P.lt_half f
    cases f.1.1.2 <;> simp <;> constructor <;> linarith [hv.1, hv.2]
  have hinner : ∀ f : D.EndsAt (Q.toFun 0), ∀ v ∈ Ioc 0 (ℓ f),
      orient (!f.1.1.2) v ∈ innerDomain (D.isArc f.1.1.1) := fun f v hv => by
    rw [endsAt_isArc f]
    exact hin f v hv
  obtain ⟨hi, k, hk⟩ := hD _ _ _ (hinner e u hu) _ (hinner e' u' hu')
    (Q.coords.injOn (P.mem_range e u (Ioc_subset_Icc_self hu))
      (P.mem_range e' u' (Ioc_subset_Icc_self hu')) h)
  have h1 := hin e u hu
  have h2 := hin e' u' hu'
  obtain rfl : k = 0 := by
    have a : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have b : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
    rw [Int.cast_lt] at a b
    omega
  rw [Int.cast_zero, add_zero] at hk
  have hb : e.1.1.2 = e'.1.1.2 := by
    have := P.lt_half e
    have := P.lt_half e'
    cases hb : e.1.1.2 <;> cases hb' : e'.1.1.2 <;> simp [hb, hb'] at hk ⊢ <;>
      linarith [hu.1, hu.2, hu'.1, hu'.2]
  refine ⟨endsAt_ext (Prod.ext hi hb), ?_⟩
  have := congrArg (orient (!e.1.1.2)) hk
  rw [orient_orient, ← hb, orient_orient] at this
  exact this.symm

end Pieces

/-- The directions of different ends at the puncture differ. -/
lemma endVec_coords_ne {e e' : D.EndsAt (Q.toFun 0)} (hne : e ≠ e') {r : ℝ} (hr : 0 < r) :
    Q.coords.differential (Q.toFun 0) (D.endVec e.1) ≠
      r • Q.coords.differential (Q.toFun 0) (D.endVec e'.1) := fun h =>
  hne (Subtype.ext (eq_of_endVec (e.2.trans e'.2.symm) hr
    ((Q.coords.eq_smul_iff (mem_range_self _) _ _ r).2 h)))

/-- A diagram without crossings is isotopic to one with straight pieces at the puncture. -/
theorem IsCrossingless.exists_isStraight (hD : D.IsCrossingless) (Q : PunctureChart S) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.IsCrossingless ∧
      D.HasIsotopicCircleUnions Q D' ∧ ∃ R > 0, ∃ ℓ σ θ, D'.IsStraight Q R ℓ σ θ := by
  set T := smoothTransition
  have hT : ContDiff ℝ ∞ T := smoothTransition.contDiff
  have hTd : ∀ x, HasDerivAt T (deriv T x) x := fun x =>
    (hT.differentiable (by simp) x).hasDerivAt
  have hT0 : ∀ x < (0 : ℝ), deriv T x = 0 := fun x hx => by
    rw [(show T =ᶠ[𝓝 x] fun _ => (0 : ℝ) from eventually_of_mem (Iio_mem_nhds hx) fun y hy =>
      smoothTransition.zero_of_nonpos (mem_Iio.1 hy).le).deriv_eq, deriv_const]
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ x, |deriv T x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      ((hT.continuous_deriv (by simp)).abs.continuousOn)
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    rcases lt_or_ge x 0 with hx | hx
    · simp [hT0 x hx]
    rcases le_or_gt x 1 with hx' | hx'
    · exact (hC ⟨x, ⟨hx, hx'⟩, rfl⟩).trans (le_max_left _ _)
    · rw [(show T =ᶠ[𝓝 x] fun _ => (1 : ℝ) from eventually_of_mem (Ioi_mem_nhds hx') fun y hy =>
        smoothTransition.one_of_one_le (mem_Ioi.1 hy).le).deriv_eq, deriv_const]
      simp
  set v : D.EndsAt (Q.toFun 0) → EuclideanSpace ℝ (Fin 2) :=
    fun e => Q.coords.differential (Q.toFun 0) (D.endVec e.1) with hv
  have hv0 : ∀ e, 0 < ‖v e‖ := fun e => norm_pos_iff.2 fun h => by
    have h0 := Q.coords.injective_differential (mem_range_self _) (h.trans (map_zero _).symm)
    have harc := endsAt_isArc e
    have hne := D.isTransverse.2.2.1 e.1.1.1 (endParam e.1.1.2)
      (harc ▸ endParam_mem_paramDomain _)
    rw [endVec, endVelocity, smul_eq_zero] at h0
    rw [harc] at hne
    exact h0.elim (by cases e.1.1.2 <;> simp) hne
  obtain ⟨η, hη, hηs, hηd⟩ : ∃ η > 0, η * (1 + 3 * C) < 1 / 4 ∧
      ∀ p : {p : D.EndsAt (Q.toFun 0) × D.EndsAt (Q.toFun 0) // p.1 ≠ p.2},
        4 * η < ‖‖v p.1.1‖⁻¹ • v p.1.1 - ‖v p.1.2‖⁻¹ • v p.1.2‖ := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), η * (1 + 3 * C) < 1 / 4 :=
      (continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.eventually
        (eventually_lt_nhds (by norm_num))
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p : {p : D.EndsAt (Q.toFun 0) × D.EndsAt (Q.toFun 0) //
        p.1 ≠ p.2}, 4 * η < ‖‖v p.1.1‖⁻¹ • v p.1.1 - ‖v p.1.2‖⁻¹ • v p.1.2‖ := by
      refine eventually_all.2 fun p => (continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0
        (by simp) |>.eventually (eventually_lt_nhds (norm_pos_iff.2 fun h => ?_))
      refine endVec_coords_ne p.2 (div_pos (hv0 p.1.1) (hv0 p.1.2)) ?_
      have := congrArg (fun x => ‖v p.1.1‖ • x) (sub_eq_zero.1 h)
      simpa [smul_smul, mul_inv_cancel₀ (hv0 p.1.1).ne', div_eq_mul_inv] using this
    obtain ⟨η, h, hη⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨η, hη, h⟩
  -- pieces on which the derivative stays near the inward velocity
  obtain ⟨_, _, -, -, P₀⟩ := exists_hasEndPieces D Q (P := fun _ _ => True) fun _ => .of_forall
    fun _ => trivial
  rename_i ℓ₀ R₀
  obtain ⟨ℓ, R, hR, hℓ, P⟩ := exists_hasEndPieces D Q (P := fun e l => ∀ u ∈ Icc 0 l,
      u ≤ ℓ₀ e ∧ ‖derivWithin (D.endPath Q e) (Icc 0 (ℓ₀ e)) u - v e‖ ≤ η * ‖v e‖) fun e => by
    have hc : ContinuousWithinAt (fun u => ‖derivWithin (D.endPath Q e) (Icc 0 (ℓ₀ e)) u - v e‖)
        (Icc 0 (ℓ₀ e)) 0 := ((((contDiffOn_endPath P₀ e).continuousOn_derivWithin
          (uniqueDiffOn_Icc (P₀.pos e)) (by simp)) 0 (left_mem_Icc.2 (P₀.pos e).le)).sub
          continuousWithinAt_const).norm
    have h0 : ‖derivWithin (D.endPath Q e) (Icc 0 (ℓ₀ e)) 0 - v e‖ = 0 := by
      rw [derivWithin_endPath_zero P₀ e, hv, sub_self, norm_zero]
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hc (Iio_mem_nhds (h0.trans_lt (mul_pos hη (hv0 e)))))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ (P₀.pos e)))] with l hl
      u hu
    rw [mem_Iio, lt_min_iff] at hl
    exact ⟨hu.2.trans hl.2.le, le_of_lt (hsub ⟨by
      simpa [abs_of_nonneg hu.1] using hu.2.trans_lt hl.1, hu.1, hu.2.trans hl.2.le⟩)⟩
  set F := D.endPath Q with hF
  have hFd : ∀ e, ∀ u ∈ Icc 0 (ℓ e), ∃ F',
      HasDerivWithinAt (F e) F' (Icc 0 (ℓ e)) u ∧ ‖F' - v e‖ ≤ η * ‖v e‖ := fun e u hu => by
    have hsub : Icc 0 (ℓ e) ⊆ Icc 0 (ℓ₀ e) := Icc_subset_Icc_right
      ((hℓ e (ℓ e) (right_mem_Icc.2 (P.pos e).le)).1)
    exact ⟨_, (((contDiffOn_endPath P₀ e).differentiableOn (by simp)) u
      (hsub hu)).hasDerivWithinAt.mono hsub, (hℓ e u hu).2⟩
  have hF0 : ∀ e, F e 0 = 0 := fun e => by
    rw [hF, endPath, endCurve_zero, PunctureChart.coords_toFun]
  have hFv : ∀ e, ∀ u ∈ Icc 0 (ℓ e), ‖F e u - u • v e‖ ≤ η * ‖v e‖ * u := fun e u hu => by
    choose F' hF' using hFd e
    classical
    let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => if hx : x ∈ Icc 0 (ℓ e) then F' x hx else 0
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => F e x - x • v e)
      (f' := fun x => G x - v e) (s := Icc 0 (ℓ e)) (x := 0) (y := u) (C := η * ‖v e‖)
      (fun x hx => by
        simp only [G, dif_pos hx]
        have h1 := ((hasDerivAt_id x).smul_const (v e)).hasDerivWithinAt (s := Icc 0 (ℓ e))
        rw [one_smul] at h1
        exact (hF' x hx).1.sub h1)
      (fun x hx => by simp only [G, dif_pos hx]; exact (hF' x hx).2) (convex_Icc _ _)
      (left_mem_Icc.2 (P.pos e).le) hu
    simpa [hF0, abs_of_nonneg hu.1] using this
  -- the family
  set lam : D.EndsAt (Q.toFun 0) → ℝ := fun e => min (ℓ e) (R / (2 * ‖v e‖))
  have hlam : ∀ e, 0 < lam e ∧ lam e ≤ ℓ e ∧ lam e * (2 * ‖v e‖) ≤ R := fun e =>
    ⟨lt_min (P.pos e) (div_pos hR (by linarith [hv0 e])), min_le_left _ _,
      (le_div_iff₀ (by linarith [hv0 e])).1 (min_le_right _ _)⟩
  set χ : D.EndsAt (Q.toFun 0) → ℝ → ℝ := fun e u => T (2 - 3 * u / lam e) with hχ
  have hχd : ∀ e u, HasDerivAt (χ e) (deriv T (2 - 3 * u / lam e) * -(3 / lam e)) u := fun e u =>
    (hTd _).comp u ((((hasDerivAt_id u).const_mul 3).div_const (lam e)).const_sub 2
      |>.congr_deriv (by ring))
  have hχ01 : ∀ e u, χ e u ∈ Icc (0 : ℝ) 1 := fun e u =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hχ0 : ∀ e u, 2 * lam e / 3 ≤ u → χ e u = 0 := fun e u hu => by
    refine smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, le_div_iff₀ (hlam e).1]
    linarith
  have hχ1 : ∀ e u, u ≤ lam e / 3 → χ e u = 1 := fun e u hu => by
    refine smoothTransition.one_of_one_le ?_
    rw [le_sub_comm, div_le_iff₀ (hlam e).1]
    linarith
  have hc01 : ∀ s, T s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set z : D.EndsAt (Q.toFun 0) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun e s u => F e u + (T s * χ e u) • (u • v e - F e u) with hz
  have hzv : ∀ e s, ∀ u ∈ Icc 0 (ℓ e), ‖z e s u - u • v e‖ ≤ η * ‖v e‖ * u := by
    intro e s u hu
    have he : z e s u - u • v e = (1 - T s * χ e u) • (F e u - u • v e) := by
      simp only [hz]; module
    rw [he, norm_smul, Real.norm_eq_abs]
    have h1 : T s * χ e u ≤ 1 := mul_le_one₀ (hc01 s).2 (hχ01 e u).1 (hχ01 e u).2
    have h2 : 0 ≤ T s * χ e u := mul_nonneg (hc01 s).1 (hχ01 e u).1
    calc |1 - T s * χ e u| * ‖F e u - u • v e‖ ≤ 1 * (η * ‖v e‖ * u) :=
          mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hFv e u hu) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hzd : ∀ e s, ∀ u ∈ Icc 0 (ℓ e), ∃ z', HasDerivWithinAt (z e s) z' (Icc 0 (ℓ e)) u ∧
      ‖z' - v e‖ ≤ η * (1 + 3 * C) * ‖v e‖ := by
    intro e s u hu
    obtain ⟨F', hF', hbd⟩ := hFd e u hu
    have h1 := ((hχd e u).const_mul (T s)).hasDerivWithinAt (s := Icc 0 (ℓ e))
    have h2 := ((hasDerivAt_id u).smul_const (v e)).hasDerivWithinAt (s := Icc 0 (ℓ e)) |>.sub hF'
    rw [one_smul] at h2
    refine ⟨_, hF'.add (h1.smul h2), ?_⟩
    have he : F' + ((T s * χ e u) • (v e - F') +
          (T s * (deriv T (2 - 3 * u / lam e) * -(3 / lam e))) • (u • v e - F e u)) - v e =
          (1 - T s * χ e u) • (F' - v e) + (T s * (deriv T (2 - 3 * u / lam e) * -(3 / lam e))) •
            (u • v e - F e u) := by module
    have h1 : T s * χ e u ≤ 1 := mul_le_one₀ (hc01 s).2 (hχ01 e u).1 (hχ01 e u).2
    have h2 : 0 ≤ T s * χ e u := mul_nonneg (hc01 s).1 (hχ01 e u).1
    have a1 : ‖(1 - T s * χ e u) • (F' - v e)‖ ≤ η * ‖v e‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |1 - T s * χ e u| * ‖F' - v e‖ ≤ 1 * (η * ‖v e‖) :=
            mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hbd (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have a2 : ‖(T s * (deriv T (2 - 3 * u / lam e) * -(3 / lam e))) • (u • v e - F e u)‖ ≤
        3 * C * (η * ‖v e‖) := by
      rcases lt_or_ge (lam e) u with hlu | hlu
      · have : deriv T (2 - 3 * u / lam e) = 0 := hT0 _ (by
          rw [sub_neg, lt_div_iff₀ (hlam e).1]
          linarith [(hlam e).1])
        simp only [this, zero_mul, mul_zero, zero_smul, norm_zero]
        positivity
      · rw [norm_smul, norm_sub_rev, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (hc01 s).1, abs_of_pos (div_pos three_pos (hlam e).1)]
        have hb : T s * (|deriv T (2 - 3 * u / lam e)| * (3 / lam e)) ≤ C * (3 / lam e) :=
          (mul_le_of_le_one_left (by positivity [(hlam e).1]) (hc01 s).2).trans
            (mul_le_mul_of_nonneg_right (hC _) (div_nonneg three_pos.le (hlam e).1.le))
        calc _ ≤ C * (3 / lam e) * (η * ‖v e‖ * u) := mul_le_mul hb (hFv e u hu)
              (norm_nonneg _) (mul_nonneg hC0 (div_nonneg three_pos.le (hlam e).1.le))
          _ ≤ C * (3 / lam e) * (η * ‖v e‖ * lam e) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlu
                (mul_nonneg hη.le (norm_nonneg _))) (mul_nonneg hC0 ?_)
              exact div_nonneg three_pos.le (hlam e).1.le
          _ = _ := by field_simp [(hlam e).1.ne']
    rw [he]
    refine (norm_add_le_of_le a1 a2).trans_eq (by ring)
  have hz0 : ∀ e s, derivWithin (z e s) (Icc 0 (ℓ e)) 0 = v e := by
    intro e s
    have hF' : HasDerivWithinAt (F e) (v e) (Icc 0 (ℓ e)) 0 := by
      have := derivWithin_endPath_zero P e
      rw [← hF] at this
      exact (show derivWithin (F e) (Icc 0 (ℓ e)) 0 = v e from this) ▸
        (((contDiffOn_endPath P e).differentiableOn (by simp)) 0
        (left_mem_Icc.2 (P.pos e).le)).hasDerivWithinAt
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (v e)).hasDerivWithinAt (s := Icc 0 (ℓ e))
      |>.sub hF'
    refine ((hF'.add (((hχd e 0).const_mul (T s)).hasDerivWithinAt.smul h2)).congr_deriv ?_
      ).derivWithin (uniqueDiffOn_Icc (P.pos e) 0 (left_mem_Icc.2 (P.pos e).le))
    simp [hF0]
  have hznorm : ∀ e s, ∀ u ∈ Icc 0 (ℓ e),
      (1 - η) * ‖v e‖ * u ≤ ‖z e s u‖ ∧ ‖z e s u‖ ≤ (1 + η) * ‖v e‖ * u := fun e s u hu => by
    have h := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (hzv e s u hu))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1] at h
    constructor <;> linarith
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (le_mul_of_one_le_right hη.le (by linarith)) hηs
  have M : D.IsEndMove Q R ℓ z := by
    refine ⟨fun e => ?_, fun e u hu => ?_, fun e s => ?_, fun e => ?_, fun e s u hu => ?_,
      fun e s u hu => ?_, fun e e' s u hu u' hu' h => ?_, fun e e' hne s r hr => ?_⟩
    · have hFs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F e q.2) (univ ×ˢ Icc 0 (ℓ e)) :=
        (contDiffOn_endPath P e).comp contDiffOn_snd fun q hq => hq.2
      have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ => T q.1 * χ e q.2 :=
        (hT.comp contDiff_fst).mul (hT.comp (contDiff_const.sub
          ((contDiff_const.mul contDiff_snd).div_const _)))
      exact hFs.add (hk.contDiffOn.smul ((contDiff_snd.smul contDiff_const).contDiffOn.sub hFs))
    · show z e 0 u = F e u
      simp [hz, T, smoothTransition.zero]
    · simp [hz, hF0]
    · refine ⟨ℓ e - 2 * lam e / 3, by linarith [(hlam e).1, (hlam e).2.1], fun s u hu => ?_⟩
      show z e s u = F e u
      simp [hz, hχ0 e u (by linarith [mem_Ioi.1 hu.2])]
    · rcases le_or_gt (2 * lam e / 3) u with h | h
      · exact .inr (by simp [hz, hχ0 e u h, hF])
      · refine .inl (((hznorm e s u hu).2).trans_lt ?_)
        have := (hlam e).2.2
        nlinarith [mul_nonneg (mul_nonneg hu.1 (norm_nonneg (v e))) (sub_nonneg.2 hη1.le),
          mul_le_mul_of_nonneg_left h.le (norm_nonneg (v e)), hv0 e]
    · obtain ⟨z', hz', hb⟩ := hzd e s u hu
      rw [hz'.derivWithin (uniqueDiffOn_Icc (P.pos e) u hu)]
      intro h
      rw [h, zero_sub, norm_neg] at hb
      nlinarith [hv0 e]
    · have hsmall : ∀ e s, ∀ u ∈ Icc 0 (ℓ e), z e s u = 0 → u = 0 := fun e s u hu h => by
        have := (hznorm e s u hu).1
        rw [h, norm_zero] at this
        by_contra h0
        nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 1 - η by linarith) (hv0 e))
          (hu.1.lt_of_ne' h0)]
      by_cases he : e = e'
      · subst he
        refine .inr ⟨rfl, ?_⟩
        choose z' hz' using hzd e s
        classical
        let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun x =>
          if hx : x ∈ Icc 0 (ℓ e) then z' x hx else 0
        have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => z e s x - x • v e) (f' := fun x => G x - v e) (s := Icc 0 (ℓ e))
          (C := η * (1 + 3 * C) * ‖v e‖) (fun x hx => by
            simp only [G, dif_pos hx]
            have h1 := ((hasDerivAt_id x).smul_const (v e)).hasDerivWithinAt (s := Icc 0 (ℓ e))
            rw [one_smul] at h1
            exact (hz' x hx).1.sub h1)
          (fun x hx => by simp only [G, dif_pos hx]; exact (hz' x hx).2) (convex_Icc _ _) hu hu'
        have he' : z e s u' - u' • v e - (z e s u - u • v e) = (u - u') • v e := by
          rw [h]; module
        rw [he', norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u u'] at this
        by_contra hne
        nlinarith [mul_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))) (hv0 e)]
      · left
        set w := ‖v e‖⁻¹ • v e with hw
        set w' := ‖v e'‖⁻¹ • v e' with hw'
        have hn : ∀ f, ‖‖v f‖⁻¹ • v f‖ = 1 := fun f => by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hv0 f).ne']
        have hd := hηd ⟨(e, e'), he⟩
        have hsm : ∀ x : ℝ, ‖x • w‖ = |x| := fun x => by
          rw [norm_smul, hw, hn, mul_one, Real.norm_eq_abs]
        have hsm' : ∀ x : ℝ, ‖x • w'‖ = |x| := fun x => by
          rw [norm_smul, hw', hn, mul_one, Real.norm_eq_abs]
        set a := u * ‖v e‖
        set a' := u' * ‖v e'‖
        have ha : 0 ≤ a := mul_nonneg hu.1 (norm_nonneg _)
        have ha' : 0 ≤ a' := mul_nonneg hu'.1 (norm_nonneg _)
        have hua : u • v e = a • w := by
          rw [hw, smul_smul, mul_assoc, mul_inv_cancel₀ (hv0 e).ne', mul_one]
        have hua' : u' • v e' = a' • w' := by
          rw [hw', smul_smul, mul_assoc, mul_inv_cancel₀ (hv0 e').ne', mul_one]
        have k1 : ‖a • w - a' • w'‖ ≤ η * a + η * a' := by
          rw [← hua, ← hua']
          refine (norm_sub_le_norm_sub_add_norm_sub _ (z e s u) _).trans ?_
          have h1 := hzv e s u hu
          have h2 := hzv e' s u' hu'
          rw [norm_sub_rev] at h1
          rw [← h] at h2
          linarith
        have k2 : |a - a'| ≤ η * a + η * a' := by
          have := (abs_norm_sub_norm_le (a • w) (a' • w')).trans k1
          rwa [hsm, hsm', abs_of_nonneg ha, abs_of_nonneg ha'] at this
        have k3 : a * ‖w - w'‖ ≤ η * a + η * a' + |a - a'| := by
          have he : a • (w - w') = (a • w - a' • w') + (a' - a) • w' := by module
          have := norm_add_le (a • w - a' • w') ((a' - a) • w')
          rw [← he, norm_smul, hsm', Real.norm_eq_abs, abs_of_nonneg ha,
            abs_sub_comm a' a] at this
          linarith
        have k4 : a' * ‖w - w'‖ ≤ η * a + η * a' + |a - a'| := by
          have he : a' • (w - w') = (a • w - a' • w') + (a' - a) • w := by module
          have := norm_add_le (a • w - a' • w') ((a' - a) • w)
          rw [← he, norm_smul, hsm, Real.norm_eq_abs, abs_of_nonneg ha',
            abs_sub_comm a' a] at this
          linarith
        have h0 : a + a' = 0 := by
          by_contra hne
          nlinarith [lt_of_le_of_ne (add_nonneg ha ha') (Ne.symm hne)]
        have hu0 : a = 0 ∧ a' = 0 := ⟨by linarith, by linarith⟩
        exact ⟨(mul_eq_zero.1 hu0.1).resolve_right (hv0 e).ne',
          (mul_eq_zero.1 hu0.2).resolve_right (hv0 e').ne'⟩
    · rw [hz0, hz0]
      exact endVec_coords_ne hne hr
  have hout : ∀ e s, ∀ u ∈ Ioc 0 (ℓ e), ‖z e s u‖ < R →
      0 < ⟪z e s u, derivWithin (z e s) (Icc 0 (ℓ e)) u⟫_ℝ := by
    intro e s u hu _
    obtain ⟨z', hz', hb⟩ := hzd e s u (Ioc_subset_Icc_self hu)
    rw [hz'.derivWithin (uniqueDiffOn_Icc (P.pos e) u (Ioc_subset_Icc_self hu))]
    have ha := hzv e s u (Ioc_subset_Icc_self hu)
    obtain ⟨a, hza⟩ : ∃ a, z e s u = u • v e + a := ⟨z e s u - u • v e, by module⟩
    obtain ⟨b, rfl⟩ : ∃ b, z' = v e + b := ⟨z' - v e, by module⟩
    rw [hza, add_sub_cancel_left] at ha
    rw [add_sub_cancel_left] at hb
    rw [hza]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have i1 := abs_le.1 (abs_real_inner_le_norm (v e) b)
    have i2 := abs_le.1 (abs_real_inner_le_norm a (v e))
    have i3 := abs_le.1 (abs_real_inner_le_norm a b)
    have hP : 0 < u * ‖v e‖ ^ 2 := mul_pos hu.1 (pow_pos (hv0 e) 2)
    nlinarith [mul_le_mul_of_nonneg_left i1.1 hu.1.le,
      mul_le_mul_of_nonneg_left hb (mul_nonneg hu.1.le (norm_nonneg (v e))),
      mul_le_mul_of_nonneg_right ha (norm_nonneg (v e)),
      mul_le_mul ha hb (norm_nonneg b) (by positivity [hu.1, hη]),
      mul_le_mul_of_nonneg_left hηs.le hP.le, mul_le_mul_of_nonneg_left hη1.le hP.le,
      mul_le_mul_of_nonneg_left (mul_le_mul hη1.le hηs.le (by positivity) (by norm_num)) hP.le]
  obtain ⟨R', hR', hR'le, hRl⟩ : ∃ R' > 0, R' ≤ R ∧ ∀ e, R' ≤ ‖v e‖ * lam e / 6 := by
    obtain ⟨R', ⟨h1, h2⟩, h0⟩ := ((((eventually_le_nhds hR).and (eventually_all.2 fun e =>
      eventually_le_nhds (show (0 : ℝ) < ‖v e‖ * lam e / 6 by
        positivity [hv0 e, (hlam e).1]))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨R', h0, h1, h2⟩
  have hℓ' : ∀ e, 0 < R' / ‖v e‖ ∧ R' / ‖v e‖ ≤ lam e / 6 := fun e =>
    ⟨div_pos hR' (hv0 e), by rw [div_le_iff₀ (hv0 e)]; linarith [hRl e]⟩
  choose θ hθ using fun e => exists_eq_polarPlane (v e)
  have hline : ∀ e, ∀ u, 0 ≤ u → u ≤ lam e / 3 →
      z e 1 u = polarPlane (‖v e‖ * u) (θ e) := fun e u hu hu' => by
    simp only [hz, T, smoothTransition.one, hχ1 e u hu', one_mul, one_smul]
    rw [add_sub_cancel]
    conv_lhs => rw [(hθ e).2]
    rw [smul_polarPlane, mul_comm]
  refine ⟨movedDiagram P M hD 1, isIsotopic_movedDiagram P M hD,
    isCrossingless_movedDiagram P M hD 1,
    hasIsotopicCircleUnions_movedDiagram P M hD hR hout, R', hR', _,
    (fun e => ‖v e‖) ∘ (movedEnd P M hD 1).symm, θ ∘ (movedEnd P M hD 1).symm,
    ⟨hasEndPieces_movedDiagram P M hD 1 hR'le
      (fun e => ⟨(hℓ' e).1, by linarith [(hℓ' e).2, (hlam e).1, (hlam e).2.1]⟩) fun e u hu => ?_,
      fun e => hv0 _, fun e => by simp [mul_div_cancel₀ _ (hv0 _).ne'], fun f u hu => ?_⟩⟩
  · have hu' : u ∈ Icc 0 (ℓ e) := ⟨(hℓ' e).1.le.trans hu.1, hu.2.le⟩
    rcases le_or_gt u (lam e / 3) with h | h
    · rw [hline e u hu'.1 h, norm_polarPlane, abs_of_nonneg (mul_nonneg (norm_nonneg _) hu'.1),
        ← div_le_iff₀' (hv0 e)]
      exact hu.1
    · refine le_trans ?_ (hznorm e 1 u hu').1
      nlinarith [mul_nonneg (sub_nonneg.2 hη1.le) (mul_nonneg (norm_nonneg (v e)) hu'.1),
        mul_le_mul_of_nonneg_left h.le (norm_nonneg (v e)), hRl e]
  · obtain ⟨e, rfl⟩ := (movedEnd P M hD 1).surjective f
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hu ⊢
    have h3 : u ≤ lam e / 3 := by linarith [hu.2, (hℓ' e).2, (hlam e).1]
    rw [endPath_movedDiagram P M hD 1 e ⟨hu.1, by linarith [(hlam e).1, (hlam e).2.1]⟩,
      hline e u hu.1 h3]

/-- The straight pieces can be turned to any angles which the ends reach without meeting. -/
theorem IsStraight.exists_turn {ℓ σ θ θ' : D.EndsAt (Q.toFun 0) → ℝ}
    (hst : D.IsStraight Q R ℓ σ θ) (hR : 0 < R) (hD : D.IsCrossingless)
    (hθ : ∀ e e', e ≠ e' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
      θ e' + t * (θ' e' - θ e') ≠ θ e + t * (θ' e - θ e) + k * (2 * π)) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.IsCrossingless ∧
      D.HasIsotopicCircleUnions Q D' ∧ ∃ eq : D.EndsAt (Q.toFun 0) ≃ D'.EndsAt (Q.toFun 0), ∃ ℓ',
        D'.IsStraight Q (R / 3) ℓ' (σ ∘ eq.symm) (θ' ∘ eq.symm) := by
  set T := smoothTransition
  have hT : ContDiff ℝ ∞ T := smoothTransition.contDiff
  have P := hst.toHasEndPieces
  set φ : D.EndsAt (Q.toFun 0) → ℝ → ℝ → ℝ := fun e s u =>
    θ e + T s * T (2 - 3 * (σ e * u) / R) * (θ' e - θ e) with hφ
  set z : D.EndsAt (Q.toFun 0) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun e s u => polarPlane (σ e * u) (φ e s u) with hz
  have hφc : ∀ e, ContDiff ℝ ∞ fun q : ℝ × ℝ => φ e q.1 q.2 := fun e =>
    contDiff_const.add (((hT.comp contDiff_fst).mul (hT.comp (contDiff_const.sub
      ((contDiff_const.mul (contDiff_const.mul contDiff_snd)).div_const _)))).mul contDiff_const)
  have hd : ∀ e s u, ∃ a, HasDerivWithinAt (z e s)
      (polarPlane (σ e) (φ e s u) + polarPlane (σ e * u * a) (φ e s u + π / 2))
      (Icc 0 (ℓ e)) u := fun e s u => by
    have h1 : HasDerivWithinAt (fun x => σ e * x) (σ e) (Icc 0 (ℓ e)) u := by
      simpa using ((hasDerivAt_id u).const_mul (σ e)).hasDerivWithinAt
    exact ⟨_, hasDerivWithinAt_polarPlane h1
      (((hφc e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        u).hasDerivAt.hasDerivWithinAt⟩
  have hfar : ∀ e s u, 2 * R / 3 ≤ σ e * u → z e s u = polarPlane (σ e * u) (θ e) := by
    intro e s u h
    have : T (2 - 3 * (σ e * u) / R) = 0 := smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ hR]; linarith)
    simp [hz, hφ, this]
  have M : D.IsEndMove Q R ℓ z := by
    refine ⟨fun e => ?_, fun e u hu => ?_, fun e s => by simp [hz], fun e => ?_,
      fun e s u hu => ?_, fun e s u hu => ?_, fun e e' s u hu u' hu' h => ?_,
      fun e e' hne s r hr => ?_⟩
    · exact (contDiff_polarPlane (contDiff_const.mul contDiff_snd) (hφc e)).contDiffOn
    · rw [hst.endPath_eq e u hu]
      simp [hz, hφ, T, smoothTransition.zero]
    · refine ⟨ℓ e / 3, by linarith [P.pos e], fun s u hu => ?_⟩
      rw [hst.endPath_eq e u hu.1, hfar e s u]
      nlinarith [mem_Ioi.1 hu.2, hst.radius e, hst.speed_pos e]
    · rcases lt_or_ge (σ e * u) R with h | h
      · left
        simpa [hz, abs_of_nonneg (mul_nonneg (hst.speed_pos e).le hu.1)] using h
      · right
        rw [hst.endPath_eq e u hu, hfar e s u (by linarith [hR])]
    · obtain ⟨a, ha⟩ := hd e s u
      rw [ha.derivWithin (uniqueDiffOn_Icc (P.pos e) u hu)]
      exact polarPlane_velocity_ne_zero (.inl (hst.speed_pos e).ne')
    · have hσ := hst.speed_pos e
      have hσ' := hst.speed_pos e'
      rcases hu.1.eq_or_lt with h0 | h0
      · left
        subst h0
        have := congrArg (‖·‖) h
        simp [hz, hσ'.ne'] at this
        exact ⟨rfl, this⟩
      · obtain ⟨hr, k, hk⟩ :=
          (polarPlane_eq_iff (mul_pos hσ h0) (mul_nonneg hσ'.le hu'.1)).1 h
        by_cases he : e = e'
        · subst he
          exact .inr ⟨rfl, mul_left_cancel₀ hσ.ne' hr⟩
        · refine absurd ?_ (hθ e e' he (T s * T (2 - 3 * (σ e * u) / R))
            ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
              mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
                (smoothTransition.le_one _)⟩ k)
          simpa [hφ, hr] using hk
    · obtain ⟨a, ha⟩ := hd e s 0
      obtain ⟨a', ha'⟩ := hd e' s 0
      rw [ha.derivWithin (uniqueDiffOn_Icc (P.pos e) 0 (left_mem_Icc.2 (P.pos e).le)),
        ha'.derivWithin (uniqueDiffOn_Icc (P.pos e') 0 (left_mem_Icc.2 (P.pos e').le))]
      simp only [mul_zero, zero_mul, polarPlane_zero, add_zero, smul_polarPlane]
      intro h
      obtain ⟨-, k, hk⟩ := (polarPlane_eq_iff (hst.speed_pos e)
        (mul_nonneg hr.le (hst.speed_pos e').le)).1 h
      refine hθ e e' hne (T s * 1) ?_ k ?_
      · simp [T, smoothTransition.nonneg, smoothTransition.le_one]
      · simpa [hφ, T, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)] using hk
  have hout : ∀ e s, ∀ u ∈ Ioc 0 (ℓ e), ‖z e s u‖ < R →
      0 < ⟪z e s u, derivWithin (z e s) (Icc 0 (ℓ e)) u⟫_ℝ := fun e s u hu _ => by
    obtain ⟨a, ha⟩ := hd e s u
    rw [ha.derivWithin (uniqueDiffOn_Icc (P.pos e) u (Ioc_subset_Icc_self hu))]
    have he : ⟪z e s u, polarPlane (σ e) (φ e s u) +
        polarPlane (σ e * u * a) (φ e s u + π / 2)⟫_ℝ = σ e ^ 2 * u := by
      simp [hz, polarPlane, planePoint, PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two,
        sin_add_pi_div_two]
      linear_combination σ e ^ 2 * u * sin_sq_add_cos_sq (φ e s u)
    rw [he]
    exact mul_pos (pow_pos (hst.speed_pos e) 2) hu.1
  refine ⟨movedDiagram P M hD 1, isIsotopic_movedDiagram P M hD,
    isCrossingless_movedDiagram P M hD 1,
    hasIsotopicCircleUnions_movedDiagram P M hD hR hout, movedEnd P M hD 1, (fun e => ℓ e / 3) ∘ _,
    hasEndPieces_movedDiagram P M hD 1 ?_
      (fun e => ⟨by linarith [P.pos e], by linarith [P.pos e]⟩) fun e u hu => ?_,
    fun e => hst.speed_pos _, fun e => ?_, fun f u hu => ?_⟩
  · linarith
  · have h := hst.speed_pos e
    rw [hz, norm_polarPlane, abs_of_nonneg (mul_nonneg h.le
      (le_trans (by linarith [P.pos e]) hu.1))]
    nlinarith [hu.1, hst.radius e]
  · simp only [Function.comp_apply]
    linarith [hst.radius ((movedEnd P M hD 1).symm e)]
  · obtain ⟨e, rfl⟩ := (movedEnd P M hD 1).surjective f
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hu ⊢
    rw [endPath_movedDiagram P M hD 1 e ⟨hu.1, by linarith [hu.2, P.pos e]⟩]
    have : T (2 - 3 * (σ e * u) / R) = 1 := smoothTransition.one_of_one_le (by
      rw [le_sub_comm, div_le_iff₀ hR]
      nlinarith [hu.2, hst.radius e, hst.speed_pos e])
    simp [hz, hφ, this, T, smoothTransition.one]

/-- A diagram without crossings is isotopic to one with straight equally spaced pieces at the
puncture. -/
theorem IsCrossingless.exists_isStraight_equiv (hD : D.IsCrossingless) (Q : PunctureChart S) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧ D'.IsCrossingless ∧
      D.HasIsotopicCircleUnions Q D' ∧ ∃ (m : ℕ) (eq : Fin m ≃ D'.EndsAt (Q.toFun 0)),
      ∃ R > 0, ∃ ℓ σ,
        D'.IsStraight Q R ℓ σ fun e => 2 * π * (eq.symm e : ℕ) / m := by
  obtain ⟨D₁, hiso, hD₁, hcirc, R, hR, ℓ, σ, θ₀, hst⟩ := hD.exists_isStraight Q
  -- angles in one turn
  choose θ hθ using fun e => exists_eq_polarPlane (polarPlane 1 (θ₀ e))
  simp only [norm_polarPlane, abs_one] at hθ
  have hst' : D₁.IsStraight Q R ℓ σ θ := ⟨hst.toHasEndPieces, hst.speed_pos, hst.radius,
    fun e u hu => by
      rw [hst.endPath_eq e u hu, ← mul_one (σ e * u), ← smul_polarPlane, (hθ e).2,
        smul_polarPlane]⟩
  have hinj : Function.Injective θ := fun e e' h => by
    refine (eq_of_endPath_eq hst.toHasEndPieces hD₁ ⟨hst.pos e, le_rfl⟩ ⟨hst.pos e', le_rfl⟩ ?_).1
    rw [hst'.endPath_eq e _ (right_mem_Icc.2 (hst.pos e).le),
      hst'.endPath_eq e' _ (right_mem_Icc.2 (hst.pos e').le), hst.radius, hst.radius, h]
  have := Fintype.ofFinite (D₁.EndsAt (Q.toFun 0))
  set m := Fintype.card (D₁.EndsAt (Q.toFun 0))
  let e₀ : Fin m ≃ D₁.EndsAt (Q.toFun 0) := (Fintype.equivFin _).symm
  let ord := (Tuple.sort (θ ∘ e₀)).trans e₀
  have hsort := (Tuple.monotone_sort (θ ∘ e₀)).strictMono_of_injective
    (hinj.comp (e₀.injective.comp (Equiv.injective _)))
  have hmono : StrictMono (θ ∘ ord) := fun i j h => by
    simpa [ord, Equiv.trans_apply] using hsort h
  set θ' : D₁.EndsAt (Q.toFun 0) → ℝ := fun e => 2 * π * (ord.symm e : ℕ) / m with hθ'
  have hlt : ∀ i j : Fin m, i < j → ∀ t ∈ Icc (0 : ℝ) 1,
      θ (ord j) + t * (θ' (ord j) - θ (ord j)) - (θ (ord i) + t * (θ' (ord i) - θ (ord i))) ∈
        Ioo 0 (2 * π) := by
    intro i j hij t ht
    have h1 : θ (ord i) < θ (ord j) := hmono hij
    have h2 : θ (ord j) < θ (ord i) + 2 * π := by linarith [(hθ (ord i)).1.1, (hθ (ord j)).1.2]
    have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
    have h3 : θ' (ord i) < θ' (ord j) := by
      simp only [hθ', Equiv.symm_apply_apply]
      gcongr
      exact hij
    have h4 : θ' (ord j) < θ' (ord i) + 2 * π := by
      simp only [hθ', Equiv.symm_apply_apply]
      have hj : ((j : ℕ) : ℝ) < m := by exact_mod_cast j.2
      rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hm, ← mul_sub]
      exact mul_lt_mul_of_pos_left (by linarith [(i : ℕ).cast_nonneg (α := ℝ)]) two_pi_pos
    constructor <;> rcases ht.1.eq_or_lt with h | h <;> try (subst h; linarith)
    · nlinarith [mul_pos h (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h1).le]
    · nlinarith [mul_pos h (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h2).le]
  obtain ⟨D', hiso', hD', hcirc', eq, ℓ', hst''⟩ := hst'.exists_turn hR hD₁
      (θ' := θ') fun e e' hne t ht k hk => by
    obtain ⟨i, rfl⟩ := ord.surjective e
    obtain ⟨j, rfl⟩ := ord.surjective e'
    have hk' : ((k : ℤ) : ℝ) * (2 * π) ∈ Ioo 0 (2 * π) ∨
        -((k : ℤ) : ℝ) * (2 * π) ∈ Ioo 0 (2 * π) := by
      rcases lt_or_gt_of_ne (fun h : i = j => hne (congrArg ord h)) with hij | hij
      · left; convert hlt i j hij t ht using 1; linarith
      · right; convert hlt j i hij t ht using 1; linarith
    have key : ∀ n : ℤ, (n : ℝ) * (2 * π) ∉ Ioo 0 (2 * π) := fun n hn => by
      have a : ((0 : ℤ) : ℝ) < n := by push_cast; exact pos_of_mul_pos_left hn.1 two_pi_pos.le
      have b : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hn.2, two_pi_pos]
      rw [Int.cast_lt] at a b
      omega
    rcases hk' with h | h
    · exact key k h
    · exact key (-k) (by simpa using h)
  exact ⟨D', hiso.trans _ _ _ hiso', hD', hcirc.trans hcirc', m, ord.trans eq, R / 3,
    by linarith, ℓ', σ ∘ eq.symm,
    hst''⟩

end Canon.MarkedSurface.CurveDiagram

end
