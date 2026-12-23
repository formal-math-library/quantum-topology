/-
The far cap of the surface of handles.
-/
import Canon.Other.Proofs.Lemmas.Analysis.ImplicitZero
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Trisection.Proofs.Flat.Planes

/-!
# The plane about the far cap

Seen from `(0, 0, 1)` the points of the cap beyond the squared distance `16 / 9` from the origin
are those in the directions with stereographic image, from the lower pole, in the disc of radius
two.  There the surface of handles is the cap, so the part beyond the squared distance two lies in
an embedded plane of the surface.

## Main results

* `HandleCalculus.Flat.exists_capPlane`: the plane.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction with a given stereographic image from the lower pole. -/
def capDirection (q : E2) : E3 :=
  !₂[2 * q 0 / (1 + ‖q‖ ^ 2), 2 * q 1 / (1 + ‖q‖ ^ 2), (1 - ‖q‖ ^ 2) / (1 + ‖q‖ ^ 2)]

theorem norm_sq_plane (q : E2) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

theorem norm_sq_space (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_capDirection (q : E2) : ‖capDirection q‖ = 1 := by
  have hd : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  have h : ‖capDirection q‖ ^ 2 = 1 := by
    rw [norm_sq_space]
    simp [capDirection]
    field_simp
    rw [norm_sq_plane]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The point of the cap in a direction given by its stereographic image. -/
def capPoint (q : E2) : E3 :=
  (capSphereHomeomorph.symm ⟨capDirection q, by simpa using norm_capDirection q⟩ : capSphere).1

/-- The distance of that point from the centre of the rays. -/
def capRadius (q : E2) : ℝ := ‖capPoint q - capCentre‖

theorem capPoint_spec (q : E2) :
    capPoint q = capCentre + capRadius q • capDirection q ∧ 0 < capRadius q ∧
      capExcess (capDirection q) (capRadius q) = 0 := by
  set p := capSphereHomeomorph.symm ⟨capDirection q, by simpa using norm_capDirection q⟩
  have he : capProject p = ⟨capDirection q, by simpa using norm_capDirection q⟩ :=
    capSphereHomeomorph.apply_symm_apply _
  have hv : (capProject p).1 = capDirection q := congrArg Subtype.val he
  have hr : 0 < ‖(p : E3) - capCentre‖ := norm_pos_iff.2 (sub_capCentre_ne_zero p)
  refine ⟨?_, hr, hv ▸ capExcess_sub p⟩
  show (p : E3) = capCentre + ‖(p : E3) - capCentre‖ • capDirection q
  rw [← hv, capProject, smul_inv_smul₀ hr.ne', add_sub_cancel]

theorem contDiff_capDirection : ContDiff ℝ ∞ capDirection := by
  have hn : ContDiff ℝ ∞ fun q : E2 => 1 + ‖q‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [capDirection]
  · exact ContDiff.div (by fun_prop) hn fun q => by positivity
  · exact ContDiff.div (by fun_prop) hn fun q => by positivity
  · exact ContDiff.div (contDiff_const.sub (contDiff_norm_sq ℝ)) hn fun q => by positivity

theorem contDiff_capPoint : ContDiff ℝ ∞ capPoint := by
  suffices hr : ContDiff ℝ ∞ capRadius by
    rw [show capPoint = fun q => capCentre + capRadius q • capDirection q from
      funext fun q => (capPoint_spec q).1]
    exact contDiff_const.add (hr.smul contDiff_capDirection)
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  obtain ⟨-, hr0, hz⟩ := capPoint_spec q
  set G : E2 × ℝ → ℝ := fun z => capExcess (capDirection z.1) z.2
  have hray : ContDiff ℝ ∞ fun z : E2 × ℝ => capCentre + z.2 • capDirection z.1 :=
    contDiff_const.add (contDiff_snd.smul (contDiff_capDirection.comp contDiff_fst))
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_capHeight.comp (hray.norm_sq ℝ)).sub (contDiff_euclidean.1 hray 2)
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_capExcess (capDirection q) (capRadius q)
  have hne : fderiv ℝ G (q, capRadius q) (0, 1) ≠ 0 := by
    have h := (hG.differentiable (by simp) (q, capRadius q)).hasFDerivAt.comp_hasDerivAt
      (capRadius q) ((hasDerivAt_const (capRadius q) q).prodMk (hasDerivAt_id' (capRadius q)))
    rw [h.unique hd]
    intro e
    have := hd' hz
    rw [e, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨ψ, hψ, hev, -⟩ := exists_graph_zeros isOpen_univ (mem_univ (q, capRadius q))
    hG.contDiffOn hz hne
  dsimp only at hψ hev
  have hψc : ContDiffAt ℝ ∞ ψ q := hev.self_of_nhds.1
  refine hψc.congr_of_eventuallyEq ?_
  filter_upwards [hev, hψc.continuousAt.eventually (lt_mem_nhds (hψ ▸ hr0))] with q' hq hpos
  exact capExcess_unique (capPoint_spec q').2.1 hpos (capPoint_spec q').2.2 hq.2

theorem norm_sq_capPoint_gt {q : E2} (hq : ‖q‖ < 2) : 16 / 9 < ‖capPoint q‖ ^ 2 := by
  by_contra hle
  push Not at hle
  obtain ⟨he, hr, hz⟩ := capPoint_spec q
  have h2 : capPoint q 2 = 0 := by
    rw [capExcess, ← he, sub_eq_zero] at hz
    rw [← hz, capHeight_eq_zero (by linarith)]
  set a := ‖q‖ ^ 2 with ha
  have ha4 : a < 4 := by rw [ha]; nlinarith [norm_nonneg q]
  set r := capRadius q
  have hd : (0 : ℝ) < 1 + a := by positivity
  have e2 : r * ((1 - a) / (1 + a)) = -1 := by
    rw [he] at h2
    simp [capCentre, capDirection, ← ha] at h2
    linarith
  have hn : ‖capPoint q‖ ^ 2 = r ^ 2 * (4 * a / (1 + a) ^ 2) := by
    rw [norm_sq_space, h2, he]
    simp [capCentre, capDirection, ← ha]
    field_simp
    rw [ha, norm_sq_plane]
    ring
  have e2' : r * (1 - a) = -(1 + a) := by
    field_simp at e2
    linarith
  have ha0 : 0 ≤ a := sq_nonneg _
  have ha1 : 1 < a := by
    by_contra hh
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 (not_lt.1 hh))]
  rw [hn, mul_div, div_le_iff₀ (by positivity)] at hle
  have e3 : r ^ 2 * (1 - a) ^ 2 = (1 + a) ^ 2 := by rw [← mul_pow, e2', neg_sq]
  nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ (a - 1 / 4) * (4 - a) by nlinarith),
    mul_pos (pow_pos hr 2) (show 0 < (a - 1 / 4) * (4 - a) by nlinarith)]

/-- The stereographic image of the direction of a point. -/
def capChart (p : E3) : E2 := (‖p - capCentre‖ + (p 2 - 1))⁻¹ • !₂[p 0, p 1]

theorem capChart_capPoint (q : E2) : capChart (capPoint q) = q ∧
    0 < ‖capPoint q - capCentre‖ + (capPoint q 2 - 1) := by
  obtain ⟨he, hr, -⟩ := capPoint_spec q
  have hd : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  have hn : ‖capPoint q - capCentre‖ + (capPoint q 2 - 1) =
      capRadius q * (2 / (1 + ‖q‖ ^ 2)) := by
    rw [show ‖capPoint q - capCentre‖ = capRadius q from rfl, he]
    simp [capCentre, capDirection]
    field_simp
    ring
  refine ⟨?_, hn ▸ mul_pos hr (div_pos two_pos hd)⟩
  rw [capChart, hn, he]
  ext i
  fin_cases i <;> simp [capCentre, capDirection] <;> field_simp

variable {n : ℕ} (w : BraidWord (n + 1))

/-- In the windows of the handles the squared distance from the origin is less than `16 / 9`. -/
theorem norm_sq_lt_of_handleWindow {k : Fin (codeWord w).length} {p : E3}
    (h : p ∈ handleWindow w k) : ‖p‖ ^ 2 < 16 / 9 := by
  obtain ⟨hp, -, hr, hz⟩ := h
  have e : alongRay w k p ^ 2 + acrossRay w k p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simp only [alongRay, acrossRay]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq (crossingAngle w k)
  have h1 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← e, ← Real.log_nonpos_iff (by positivity)]
    have h' := (abs_lt.1 hr).1
    simp only [radialOffset, handleScale, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 64)] at h'
    linarith [one_le_letterMid w k]
  have h2 : p 2 ^ 2 < 7 / 9 :=
    (sq_lt_sq' (abs_lt.1 hz).1 (abs_lt.1 hz).2).trans_le (by norm_num [handleScale])
  rw [norm_sq_space]
  linarith

/-- An embedded plane of the surface holds the far cap in a closed disc and stays out of the
windows of the handles. -/
theorem exists_capPlane :
    ∃ π : E2 → (surfaceFunction w).ZeroSet, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ Injective π ∧
      ∃ r, {p | 2 ≤ ‖incl p‖ ^ 2} ⊆ π '' closedBall 0 r := by
  set s : E2 → E2 := fun z => (2 / √(1 + ‖z‖ ^ 2)) • z with hs_def
  have hs : ContDiff ℝ ∞ s :=
    ((contDiff_const (c := (2 : ℝ))).div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
      fun z => by positivity) fun z => by positivity).smul contDiff_id
  have hsn : ∀ z, ‖s z‖ ^ 2 = 4 * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := fun z => by
    rw [hs_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have hlt : ∀ z, ‖s z‖ < 2 := fun z => by
    refine lt_of_pow_lt_pow_left₀ 2 two_pos.le ?_
    rw [hsn, div_lt_iff₀ (by positivity)]
    linarith
  have h0 : ∀ z, (surfaceFunction w).toFun (capPoint (s z)) = 0 := fun z => by
    have hfar := norm_sq_capPoint_gt (hlt z)
    have hb : ∀ k, handleBump w k (capPoint (s z)) = 0 := fun k =>
      handleBump_eq_zero_of_notMem w fun h => (norm_sq_lt_of_handleWindow w h).not_gt hfar
    obtain ⟨he, -, hz⟩ := capPoint_spec (s z)
    rw [capExcess, ← he] at hz
    show surfaceFun w _ = 0
    simp [surfaceFun, hb, hz]
  let L : E3 → E2 := fun p => (√(4 - ‖capChart p‖ ^ 2))⁻¹ • capChart p
  have hpos : ∀ z, 0 < 4 - ‖capChart (capPoint (s z))‖ ^ 2 := fun z => by
    rw [(capChart_capPoint _).1]
    nlinarith [hlt z, norm_nonneg (s z)]
  have hdc : ∀ z, DifferentiableAt ℝ capChart (capPoint (s z)) := fun z => by
    obtain ⟨-, hden⟩ := capChart_capPoint (s z)
    have hne : capPoint (s z) - capCentre ≠ 0 := norm_pos_iff.1 (capPoint_spec (s z)).2.1
    have h : ContDiff ℝ ∞ fun p : E3 => (!₂[p 0, p 1] : E2) :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    have hn : DifferentiableAt ℝ (fun p : E3 => ‖p - capCentre‖) (capPoint (s z)) :=
      (differentiableAt_id.sub (differentiableAt_const capCentre)).norm ℝ hne
    have h2 : DifferentiableAt ℝ (fun p : E3 => p 2 - 1) (capPoint (s z)) := by fun_prop
    have hinv : DifferentiableAt ℝ (fun p : E3 => (‖p - capCentre‖ + (p 2 - 1))⁻¹)
        (capPoint (s z)) := (hn.add h2).inv hden.ne'
    exact hinv.smul ((h.differentiable (by simp)) (capPoint (s z)))
  obtain ⟨π, hπ, hinj, hincl, hball⟩ := exists_plane (c := fun z => capPoint (s z))
    (contDiff_capPoint.comp hs) h0 L
    (fun z => by
      have h : DifferentiableAt ℝ (fun p => (√(4 - ‖capChart p‖ ^ 2))⁻¹) (capPoint (s z)) :=
        (((differentiableAt_const (4 : ℝ)).sub ((hdc z).norm_sq ℝ)).sqrt (hpos z).ne').inv
          (Real.sqrt_pos.2 (hpos z)).ne'
      exact h.smul (hdc z))
    (fun z => by
      simp only [L, (capChart_capPoint _).1, hsn]
      have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
      rw [show 4 - 4 * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) = (2 / √(1 + ‖z‖ ^ 2)) ^ 2 by
        rw [div_pow, Real.sq_sqrt h1.le]; field_simp; ring, Real.sqrt_sq (by positivity),
        hs_def, inv_smul_smul₀ (by positivity)])
  refine ⟨π, hπ, hinj, hball _ ?_ fun p hp => ?_⟩
  · exact (isClosed_le continuous_const ((continuous_norm.comp
      RegularFunction.isEmbedding_incl.continuous).pow 2)).isCompact
  have hp0 : surfaceFun w (incl p) = 0 := RegularFunction.toFun_incl p
  have hp2 : 2 ≤ ‖incl p‖ ^ 2 := hp
  have hb : ∀ k, handleBump w k (incl p) = 0 := fun k => handleBump_eq_zero_of_notMem w fun h =>
    (norm_sq_lt_of_handleWindow w h).not_ge (le_trans (by norm_num) hp2)
  have hcap : incl p ∈ capSphere := by simpa [surfaceFun, hb, capSphere, sub_eq_zero] using hp0
  set u := incl p - capCentre with hu
  set a := ‖u‖ with ha
  have hu2 : u 2 = incl p 2 - 1 := by simp [hu, capCentre]
  have hu01 : u 0 = incl p 0 ∧ u 1 = incl p 1 := by simp [hu, capCentre]
  have hz0 : 0 ≤ incl p 2 := hcap ▸ capHeight_nonneg _
  have hsq : a ^ 2 = incl p 0 ^ 2 + incl p 1 ^ 2 + u 2 ^ 2 := by
    rw [ha, norm_sq_space, hu01.1, hu01.2]
  rw [norm_sq_space] at hp2
  -- otherwise the point is low, near the origin
  have hwide : -(3 / 5) * a < u 2 := by
    by_contra hle
    push Not at hle
    have h0a : 0 ≤ a := norm_nonneg _
    nlinarith [mul_le_mul hle hle (by nlinarith) (by nlinarith)]
  have hden : 0 < a + u 2 := by nlinarith [norm_nonneg u]
  set Q := capChart (incl p) with hQ
  have hQn : ‖Q‖ ^ 2 * (a + u 2) = a - u 2 := by
    rw [hQ, capChart, norm_sq_plane, ← hu, ← ha, ← hu2]
    simp
    field_simp
    linarith
  have hQlt : ‖Q‖ ^ 2 < 4 := by
    by_contra hge
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hge) hden.le]
  have hv : capDirection Q = a⁻¹ • u := by
    have ha0 : 0 < a := by nlinarith [norm_nonneg u]
    have hd : (0 : ℝ) < 1 + ‖Q‖ ^ 2 := by positivity
    have hd' : (1 + ‖Q‖ ^ 2) * (a + u 2) = 2 * a := by linarith
    have hQi : ∀ i : Fin 2, Q i = u i.castSucc / (a + u 2) := fun i => by
      rw [hQ, capChart, ← hu, ← ha, ← hu2]
      fin_cases i <;> simp [hu01.1, hu01.2, div_eq_inv_mul]
    ext i
    fin_cases i
    · simp [capDirection, hQi]
      field_simp
      linear_combination -(u 0) * hd'
    · simp [capDirection, hQi]
      field_simp
      linear_combination -(u 1) * hd'
    · simp [capDirection]
      field_simp
      linarith [hQn, mul_comm a (‖Q‖ ^ 2)]
  have hpt : capPoint Q = incl p := by
    show (capSphereHomeomorph.symm _ : capSphere).1 = _
    rw [show (⟨capDirection Q, by simpa using norm_capDirection Q⟩ : UnitSphere 2) =
      capSphereHomeomorph ⟨incl p, hcap⟩ from Subtype.ext hv, Homeomorph.symm_apply_apply]
  refine ⟨(√(4 - ‖Q‖ ^ 2))⁻¹ • Q, RegularFunction.isEmbedding_incl.injective ?_⟩
  rw [hincl, ← hpt]
  congr 1
  have h4 : 0 < 4 - ‖Q‖ ^ 2 := by linarith
  simp only [hs_def, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt h4.le]
  rw [show 1 + (4 - ‖Q‖ ^ 2)⁻¹ * ‖Q‖ ^ 2 = (2 / √(4 - ‖Q‖ ^ 2)) ^ 2 by
    rw [div_pow, Real.sq_sqrt h4.le]; field_simp; ring, Real.sqrt_sq (by positivity), smul_smul]
  convert one_smul ℝ Q using 2
  field_simp

end HandleCalculus.Flat

end
