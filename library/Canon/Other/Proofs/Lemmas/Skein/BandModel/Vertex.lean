import Canon.Other.Proofs.Lemmas.Skein.BandModel.Segments
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Strip

/-!
# The chart at a transversal crossing

Affine maps of the plane, the quarter turns among them, and the positive chart at a transversal
crossing of two segments in which both run affinely along the axes.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- The affine map of the plane with given value at zero and given columns. -/
def affineFrame (c a b : Plane) (p : Plane) : Plane := c + p 0 • a + p 1 • b

theorem hasFDerivAt_affineFrame (c a b p : Plane) :
    HasFDerivAt (affineFrame c a b)
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight a +
        (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight b) p :=
  (((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.smul_const a).const_add c).add
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.smul_const b)

theorem contDiff_affineFrame (c a b : Plane) : ContDiff ℝ ∞ (affineFrame c a b) := by
  unfold affineFrame; fun_prop

theorem det_fderiv_affineFrame (c a b p : Plane) :
    LinearMap.det (fderiv ℝ (affineFrame c a b) p).toLinearMap = area a b := by
  rw [det_fderiv_eq_area, (hasFDerivAt_affineFrame c a b p).fderiv]
  simp [axisVec, crossVec]

theorem injective_affineFrame {c a b : Plane} (h : area a b ≠ 0) :
    Injective (affineFrame c a b) := by
  intro p q hpq
  have h0 := congrArg (fun v : Plane => v 0) hpq
  have h1 := congrArg (fun v : Plane => v 1) hpq
  simp only [affineFrame, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have e0 : p 0 = q 0 := sub_eq_zero.1 <| (mul_eq_zero.1 (show (p 0 - q 0) * area a b = 0 by
    simp only [area]; linear_combination b 1 * h0 - b 0 * h1)).resolve_right h
  have e1 : p 1 = q 1 := sub_eq_zero.1 <| (mul_eq_zero.1 (show (p 1 - q 1) * area a b = 0 by
    simp only [area]; linear_combination a 0 * h1 - a 1 * h0)).resolve_right h
  ext i; fin_cases i <;> assumption

/-- The outward unit vector of a side of the square. -/
def sideVec (k : Fin 4) : Plane := quarterTurn k axisVec

theorem quarterTurn_eq (k : Fin 4) (p : Plane) :
    quarterTurn k p = p 0 • sideVec k + p 1 • sideVec (k + 1) := by
  ext i; fin_cases k <;> fin_cases i <;> simp [sideVec, quarterTurn, axisVec]

theorem area_sideVec (k : Fin 4) : area (sideVec k) (sideVec (k + 1)) = 1 := by
  fin_cases k <;> simp [sideVec, quarterTurn, axisVec, area]

theorem sideVec_add_two (k : Fin 4) : sideVec (k + 2) = -sideVec k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [sideVec, quarterTurn, axisVec]

theorem abs_sideVec_le (k : Fin 4) (i : Fin 2) : |sideVec k i| ≤ 1 := by
  fin_cases k <;> fin_cases i <;> simp [sideVec, quarterTurn, axisVec]

theorem exists_abs_smul_sideVec (k : Fin 4) (x : ℝ) : ∃ i, |(x • sideVec k) i| = |x| := by
  fin_cases k <;> [use 0; use 1; use 0; use 1] <;> simp [sideVec, quarterTurn, axisVec]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- The open square of half side `ρ`. -/
def openSquare (ρ : ℝ) : Set Plane := {p | ∀ i, |p i| < ρ}

theorem openSquare_mem_nhds {ρ : ℝ} (hρ : 0 < ρ) : openSquare ρ ∈ 𝓝 0 := by
  refine (isOpen_iInter_of_finite fun i : Fin 2 =>
    isOpen_lt (f := fun p : Plane => |p i|) (g := fun _ => ρ) (by fun_prop) continuous_const)
      |>.mem_nhds (x := 0) (by simp [hρ]) |> fun h => mem_of_superset h fun p hp => ?_
  simpa [openSquare] using hp

theorem exists_openSquare_subset {s : Set Plane} (hs : s ∈ 𝓝 0) :
    ∃ ρ > 0, openSquare ρ ⊆ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨r / 2, half_pos hr, fun p hp => hrs ?_⟩
  rw [mem_ball_zero_iff]
  refine (abs_lt_of_sq_lt_sq ?_ hr.le).trans_le' (le_abs_self _)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [hp 0, hp 1, abs_nonneg (p 0), abs_nonneg (p 1)]

/-- At a transversal crossing there is a positive chart in which both segments run along the axes
at unit speed, the first one forwards along the first axis. -/
theorem exists_vertexPatch (S T : Segment o) {r s : ℝ} (h : (r, s) ∈ S.meetings T)
    (hsurj : Surjective (fderiv ℝ (S.crossMap T) (r, s))) :
    ∃ (ψ : Plane → F) (ρ : ℝ) (k : Fin 4), 0 < ρ ∧ IsPositivePatch o (openSquare ρ) ψ ∧
      ψ 0 = S.point r ∧
      (∀ x : ℝ, |x| < ρ → S.point (r + x) = ψ (x • sideVec 0)) ∧
      ∀ x : ℝ, |x| < ρ → T.point (s + x) = ψ (x • sideVec k) := by
  set hc : ℝ → Plane := fun t => S.chart.symm (T.chart (T.line t)) with hhc
  set O : Set ℝ := T.line ⁻¹' (T.chart.source ∩ T.chart ⁻¹' S.chart.target)
  have hOo : IsOpen O :=
    (T.chart.isOpen_inter_preimage S.chart.open_target).preimage (by unfold Segment.line; fun_prop)
  have hsO : s ∈ O := S.mem_crossDomain T h
  have hhcd : ContDiffOn ℝ ∞ hc O := by
    refine (S.isPlaneChart.contDiffOn_symm_comp T.isPlaneChart.isPositivePatch).comp ?_ fun t ht =>
        ht
    unfold Segment.line; fun_prop
  have hd : HasDerivAt hc (deriv hc s) s :=
    ((hhcd.contDiffAt (hOo.mem_nhds hsO)).differentiableAt (by simp)).hasDerivAt
  set w := deriv hc s
  -- the two velocities are independent
  have hdet : area S.dir w ≠ 0 := by
    intro h0
    have hF : HasFDerivAt (S.crossMap T) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight S.dir) (r, s) := by
      refine HasFDerivAt.sub (f := fun p : ℝ × ℝ => hc p.2) (g := fun p : ℝ × ℝ => S.line p.1) ?_ ?_
      · exact (HasFDerivAt.comp (g := hc) (r, s) hd.hasFDerivAt
            (hasFDerivAt_snd (p := (r, s)))).congr_fderiv
          (by ext <;> simp)
      · exact ((hasFDerivAt_fst (p := (r, s))).smul_const S.dir).const_add S.start
    have ha : ∀ y, area S.dir (fderiv ℝ (S.crossMap T) (r, s) y) = 0 := fun y => by
      rw [hF.fderiv]
      have : area S.dir (y.2 • w - y.1 • S.dir) = y.2 * area S.dir w := by simp [area]; ring
      simpa [h0] using this
    refine S.dir_ne ?_
    obtain ⟨y0, hy0⟩ := hsurj axisVec
    obtain ⟨y1, hy1⟩ := hsurj crossVec
    have e0 := ha y0
    have e1 := ha y1
    rw [hy0] at e0
    rw [hy1] at e1
    simp [area, axisVec, crossVec] at e0 e1
    ext i; fin_cases i <;> simp [e0, e1]
  -- choose the direction of the second axis
  obtain ⟨ε, k, hk, hεk, hpos⟩ : ∃ (ε : ℝ) (k : Fin 4), sideVec k = ε • crossVec ∧
      ε * ε = 1 ∧ 0 < ε * area S.dir w := by
    rcases hdet.lt_or_gt with hneg | hgt
    · exact ⟨-1, 3, by ext i; fin_cases i <;> simp [sideVec, quarterTurn, axisVec, crossVec],
        by norm_num, by linarith⟩
    · exact ⟨1, 1, by ext i; fin_cases i <;> simp [sideVec, quarterTurn, axisVec, crossVec],
        by norm_num, by linarith⟩
  set g : Plane → Plane := fun p => hc (s + ε * p 1) + p 0 • S.dir with hg
  set D : Set Plane := (fun p : Plane => s + ε * p 1) ⁻¹' O
  have hDo : IsOpen D := hOo.preimage (by fun_prop)
  have hD0 : (0 : Plane) ∈ D := by simpa [D] using hsO
  have hgc : ContDiffOn ℝ ∞ g D :=
    (hhcd.comp (f := fun p : Plane => s + ε * p 1) (by fun_prop) fun p hp => hp).add
      (g := fun p : Plane => p 0 • S.dir) (by fun_prop)
  have hg0 : g 0 = S.line r := by
    have := S.crossMap_eq_zero T h
    simpa [hg, hhc, Segment.crossMap, Segment.point, sub_eq_zero] using this
  have hgd : HasFDerivAt g ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight (ε • w) +
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight S.dir) 0 := by
    refine HasFDerivAt.add ?_
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.smul_const S.dir)
    have h1 : HasFDerivAt (fun p : Plane => s + ε * p 1)
        (ε • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)) 0 :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.const_mul ε).const_add s
    have h2 : HasDerivAt hc w ((fun p : Plane => s + ε * p 1) 0) := by simpa using hd
    refine (h2.hasFDerivAt.comp 0 h1).congr_fderiv ?_
    ext v; simp [smul_smul, mul_comm]
  have hdet0 : 0 < LinearMap.det (fderiv ℝ g 0).toLinearMap := by
    rw [det_fderiv_eq_area, hgd.fderiv]
    simp [area, axisVec, crossVec] at hpos ⊢
    nlinarith
  have hstrict := (hgc.contDiffAt (hDo.mem_nhds hD0)).hasStrictFDerivAt (n := ∞) (by simp)
  let A : Plane ≃L[ℝ] Plane := (LinearMap.equivOfDetNeZero
    (fderiv ℝ g 0).toLinearMap hdet0.ne').toContinuousLinearEquiv
  have hA : HasStrictFDerivAt g (A : Plane →L[ℝ] Plane) 0 := hstrict
  have hsrc : g ⁻¹' S.chart.source ∈ 𝓝 (0 : Plane) :=
    (hgc.contDiffAt (hDo.mem_nhds hD0)).continuousAt.preimage_mem_nhds
      (S.chart.open_source.mem_nhds (hg0 ▸ S.line_mem r h.1.1))
  have hdetc : (fun p => LinearMap.det (fderiv ℝ g p).toLinearMap) ⁻¹' Ioi 0 ∈ 𝓝 (0 : Plane) := by
    refine ContinuousAt.preimage_mem_nhds ?_ (Ioi_mem_nhds hdet0)
    have hc' := (hgc.continuousOn_fderiv_of_isOpen hDo (by simp)).continuousAt (hDo.mem_nhds hD0)
    simp only [det_fderiv_eq_area, area]
    fun_prop
  obtain ⟨ρ, hρ, hρs⟩ := exists_openSquare_subset
    (inter_mem (inter_mem (hDo.mem_nhds hD0) hA.eventually_left_inverse) (inter_mem hsrc hdetc))
  have hopen : IsOpen (openSquare ρ) := by
    simp only [openSquare, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have haxmem : ∀ (j : Fin 4) (x : ℝ), |x| < ρ → x • sideVec j ∈ openSquare ρ := fun j x hx i =>
    calc |(x • sideVec j) i| = |x| * |sideVec j i| := by simp [abs_mul]
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_sideVec_le j i) (abs_nonneg x)
      _ < ρ := by simpa using hx
  have hside0 : sideVec 0 = axisVec := by
    ext i; fin_cases i <;> simp [sideVec, quarterTurn, axisVec]
  refine ⟨S.chart ∘ g, ρ, k, hρ, S.isPlaneChart.isPositivePatch.comp S.chart.open_source hopen
    (hgc.mono fun p hp => (hρs hp).1.1) (fun p hp => (hρs hp).2.1)
    (fun a ha b hb hab => by rw [← (hρs ha).1.2, ← (hρs hb).1.2, hab]) fun p hp => (hρs hp).2.2,
    by simp [Segment.point, hg0], fun x hx => ?_, fun x hx => ?_⟩
  · have : g (x • sideVec 0) = S.line (r + x) := by
      have h0 : hc s = S.line r := by simpa [hg] using hg0
      rw [hside0]
      simp [hg, axisVec, h0, Segment.line, add_smul, add_assoc]
    simp [Segment.point, this]
  · have hmem := (hρs (haxmem k x hx)).1.1
    have hx' : g (x • sideVec k) = hc (s + x) := by
      rw [hk]
      simp [hg, crossVec]
      rw [show ε * (x * ε) = x by linear_combination x * hεk]
    have hO : s + x ∈ O := by
      simpa [D, hk, crossVec, show ε * (x * ε) = x by linear_combination x * hεk] using hmem
    show T.point (s + x) = S.chart (g (x • sideVec k))
    rw [hx']
    exact (S.chart.right_inv hO.2).symm

end Canon.Skein.BandModel
