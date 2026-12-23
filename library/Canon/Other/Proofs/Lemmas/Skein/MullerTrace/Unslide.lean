import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath

/-!
# Undoing the slide off the marked points

The slide is a diffeomorphism of the interior of the surface. Its inverse extends over the places
on the edges where slid arcs land: in a box it is the point `(x, x * r)`, where `r` solves
`x * r + shiftAngle r = y`, and `r` is smooth in `(x, y)` up to the edge.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Skein.Shift

lemma hasDerivAt_shiftAngle (r : ℝ) :
    HasDerivAt shiftAngle (1 / (1 + r ^ 2) / 20) r :=
  ((Real.hasDerivAt_arctan r).div_const 20).const_add (1 / 10)

lemma contDiff_shiftAngle : ContDiff ℝ ∞ shiftAngle :=
  contDiff_const.add (Real.contDiff_arctan.div_const 20)

/-- Every point of the half plane is the shear of one. -/
lemma surjOn_shiftPlane : SurjOn shiftPlane {v | 0 < v 0} {v | 0 < v 0} := by
  intro v hv
  set x := v 0
  have hc : Continuous (shiftHeight x) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_shiftHeight hv y).choose_spec.2.continuousAt
  have he : ∀ y : ℝ, 2 ≤ |y| → shiftHeight x y = y := fun y hy => by
    simp [shiftHeight, edgeBump_eq_zero hy]
  set M := max 2 |v 1|
  have hM : (2 : ℝ) ≤ M := le_max_left _ _
  obtain ⟨h1, h2⟩ := abs_le.1 (le_max_right (2 : ℝ) |v 1|)
  have hmem : v 1 ∈ Icc (shiftHeight x (-M)) (shiftHeight x M) := by
    rw [he (-M) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hM),
      he M (by rw [abs_of_nonneg (by linarith)]; exact hM)]
    exact ⟨h1, h2⟩
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith) hc.continuousOn hmem
  refine ⟨!₂[x, y], by simpa using hv, ?_⟩
  ext i
  fin_cases i
  · simp [x]
  · simpa using hy

/-- The inverse of the shear of the half plane is smooth. -/
lemma contDiffAt_invFunOn_shiftPlane {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 0) :
    ContDiffAt ℝ ∞ (invFunOn shiftPlane {v | 0 < v 0}) v := by
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 0}
  have hU : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  obtain ⟨w, hw, rfl⟩ := surjOn_shiftPlane hv
  obtain ⟨d, hd, hdet⟩ := exists_pos_fderiv_shiftPlane hw
  have hinj : Injective (fderiv ℝ shiftPlane w) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h0 : ∀ b : EuclideanSpace ℝ (Fin 2), a 0 * b 1 - b 0 * a 1 = 0 := fun b => by
      have h := hdet a b
      rw [ha] at h
      simpa [hd.ne'] using h.symm
    have h1 := h0 (EuclideanSpace.single 1 1)
    have h2 := h0 (EuclideanSpace.single 0 1)
    ext i
    fin_cases i <;> simp at h1 h2 ⊢ <;> linarith
  refine ((map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 2) (J := 𝓡 2) hU
    contDiffOn_shiftPlane.contMDiffOn injOn_shiftPlane hw ?_).2).contDiffAt
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (fderiv ℝ shiftPlane w).toLinearMap.injective_iff_surjective.1 hinj⟩

/-- The point with abscissa `x` on the line of slope `r` has height `x * r + shiftAngle r` after
the shear, and `r` is a smooth function of `x` and this height up to the edge. -/
theorem exists_unshear (r₀ : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffAt ℝ ∞ R !₂[0, shiftAngle r₀] ∧ R !₂[0, shiftAngle r₀] = r₀ ∧
    ∀ᶠ v in 𝓝 !₂[0, shiftAngle r₀],
      v 0 * R v + shiftAngle (R v) = v 1 ∧ |v 0| < 1 ∧ |v 0 * R v| < 1 := by
  let Ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1, q.1 * q.2 + shiftAngle q.2]
  set v₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, shiftAngle r₀]
  have hv₀ : Ψ (0, r₀) = v₀ := by simp [Ψ, v₀]
  have hc : ContDiff ℝ ∞ Ψ := contDiff_euclidean.2 fun i => by
    fin_cases i
    · simpa [Ψ] using contDiff_fst
    · simpa [Ψ] using
        (contDiff_fst.mul contDiff_snd).add (contDiff_shiftAngle.comp contDiff_snd)
  set a := 1 / (1 + r₀ ^ 2) / 20
  have ha : 0 < a := by positivity
  set D := fderiv ℝ Ψ (0, r₀)
  have hD : ∀ z : ℝ × ℝ, D z 0 = z.1 ∧ D z 1 = z.1 * r₀ + z.2 * a := fun z => by
    have hd : HasFDerivAt Ψ D (0, r₀) := (hc.differentiable (by simp) _).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (t * z.1, r₀ + t * z.2)) (z.1, z.2) 0 :=
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.1 :
        HasDerivAt (fun t : ℝ => t * z.1) z.1 0).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z.2).const_add r₀)
    have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have k₀ : HasDerivAt (fun t : ℝ => t * z.1) z.1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.1
    have k₁ : HasDerivAt (fun t : ℝ => t * z.1 * (r₀ + t * z.2) + shiftAngle (r₀ + t * z.2))
        (z.1 * r₀ + z.2 * a) 0 := by
      have k₂ : HasDerivAt (fun t : ℝ => r₀ + t * z.2) z.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z.2).const_add r₀
      have k₃ := (hasDerivAt_shiftAngle r₀).comp_of_eq (0 : ℝ) k₂ (by simp)
      have := (k₀.mul k₂).add k₃
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => rfl)
      simp [a]; ring
    exact ⟨h₀.unique (k₀.congr_of_eventuallyEq (.of_forall fun t => by simp [Ψ])),
      h₁.unique (k₁.congr_of_eventuallyEq (.of_forall fun t => by simp [Ψ]))⟩
  have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨h0, h1⟩ := hD z
    rw [hz] at h0 h1
    simp at h0 h1
    exact Prod.ext h0.symm (by simpa [← h0, ha.ne'] using h1.symm)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩)
      |>.toContinuousLinearEquiv
  have hL : HasFDerivAt Ψ (L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (0, r₀) :=
    (hc.differentiable (by simp) _).hasFDerivAt
  have hs := hc.contDiffAt.hasStrictFDerivAt' hL hn
  set I := hc.contDiffAt.localInverse hL hn
  have hI0 : I v₀ = (0, r₀) := hv₀ ▸ hc.contDiffAt.localInverse_apply_image hL hn
  have hI : ContDiffAt ℝ ∞ I v₀ := hv₀ ▸ hc.contDiffAt.to_localInverse hL hn
  have hright : ∀ᶠ v in 𝓝 v₀, Ψ (I v) = v := hv₀ ▸ hs.eventually_right_inverse
  refine ⟨fun v => (I v).2, contDiffAt_snd.comp v₀ hI, congrArg Prod.snd hI0, ?_⟩
  have h0 : ∀ᶠ v in 𝓝 v₀, |v 0| < 1 :=
    ((PiLp.continuous_apply 2 _ 0).abs.tendsto v₀).eventually
      (eventually_lt_nhds (by simp [v₀]))
  have h1 : ∀ᶠ v in 𝓝 v₀, |v 0 * (I v).2| < 1 :=
    (((PiLp.continuous_apply 2 _ 0).continuousAt.mul
      (continuousAt_snd.comp hI.continuousAt)).abs).eventually
      (eventually_lt_nhds (by simp [v₀]))
  filter_upwards [hright, h0, h1] with v hv hv0 hv1
  refine ⟨?_, hv0, hv1⟩
  have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hv
  have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hv
  simp [Ψ] at e0 e1
  rw [← e0]
  exact e1

/-- The shear carries the point of slope `r` with abscissa `x` to the height `x * r + shiftAngle r`,
near the origin. -/
lemma shiftPlane_slopePoint {x r : ℝ} (hx : x ≠ 0) (h₀ : |x| ≤ 1) (h₁ : |x * r| ≤ 1) :
    shiftPlane !₂[x, x * r] = !₂[x, x * r + shiftAngle r] := by
  ext i
  fin_cases i
  · simp
  · simp [shiftHeight, edgeBump_eq_one h₀, edgeBump_eq_one h₁, mul_div_cancel_left₀ r hx]

end Canon.Skein.Shift

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

open Classical in
/-- The inverse of the slide on the interior of the surface. -/
def unslide (x : S.carrier) : S.carrier :=
  if h : ∃ y ∉ S.boundary, B.slide y = x then h.choose else x

/-- Every point inside the surface is slid to from one. -/
lemma exists_slide_eq {x : S.carrier} (hx : x ∉ S.boundary) :
    ∃ y ∉ S.boundary, B.slide y = x := by
  by_cases h : ∃ p, x ∈ (B.box p).nbhd
  · obtain ⟨p, hp⟩ := h
    obtain ⟨w, hw, hwe⟩ := surjOn_shiftPlane (B.coord_pos hp hx)
    have hwm : w ∈ (B.box p).coord '' (B.box p).nbhd := by
      by_cases hq : ∀ i, |w i| < 2
      · exact (B.box p).mem_image _ (le_of_lt hw) fun i => (hq i).le
      · push Not at hq
        rw [shiftPlane_eq_self hq] at hwe
        exact hwe ▸ mem_image_of_mem _ hp
    obtain ⟨y, hy, rfl⟩ := hwm
    have hyb : y ∉ S.boundary := fun hb =>
      (ne_of_gt (show 0 < (B.box p).coord y 0 from hw)) (((B.box p).coord_zero_iff y hy).2 hb)
    exact ⟨y, hyb, by rw [B.slide_eq hy hyb, hwe, (B.box p).point_coord x hp]⟩
  · exact ⟨x, hx, B.slide_eq_self fun p hp => absurd ⟨p, hp⟩ h⟩

lemma slide_unslide {x : S.carrier} (hx : x ∉ S.boundary) : B.slide (B.unslide x) = x := by
  rw [unslide, dif_pos (B.exists_slide_eq hx)]
  exact (B.exists_slide_eq hx).choose_spec.2

lemma unslide_notMem_boundary {x : S.carrier} (hx : x ∉ S.boundary) :
    B.unslide x ∉ S.boundary := by
  rw [unslide, dif_pos (B.exists_slide_eq hx)]
  exact (B.exists_slide_eq hx).choose_spec.1

lemma unslide_eq_of_slide_eq {x y : S.carrier} (hy : y ∉ S.boundary) (h : B.slide y = x) :
    B.unslide x = y := by
  have hx : x ∉ S.boundary := h ▸ B.slide_notMem_boundary hy
  exact B.injOn_slide (B.unslide_notMem_boundary hx) hy ((B.slide_unslide hx).trans h.symm)

lemma unslide_slide {y : S.carrier} (hy : y ∉ S.boundary) : B.unslide (B.slide y) = y :=
  B.unslide_eq_of_slide_eq hy rfl

theorem contMDiffAt_unslide {x : S.carrier} (hx : x ∉ S.boundary) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ B.unslide x := by
  rcases B.exists_box_or_eventually_eq x with ⟨p, hp⟩ | h
  · set K := B.box p
    set J := invFunOn shiftPlane {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0}
    have hO : K.nbhd ∩ S.boundaryᶜ ∈ 𝓝 x :=
      (K.isOpen_nbhd.inter isOpen_compl_boundary).mem_nhds ⟨hp, hx⟩
    have hJ : ∀ z ∈ K.nbhd ∩ S.boundaryᶜ,
        J (K.coord z) ∈ K.coord '' K.nbhd ∧ B.unslide z = K.point (J (K.coord z)) := by
      rintro z ⟨hz, hzb⟩
      set v := K.coord z
      have hv : 0 < v 0 := B.coord_pos hz hzb
      have hJv : 0 < J v 0 := invFunOn_mem (surjOn_shiftPlane hv)
      have hJe : shiftPlane (J v) = v := invFunOn_eq (surjOn_shiftPlane hv)
      have hm : J v ∈ K.coord '' K.nbhd := by
        by_cases hq : ∀ i, |J v i| < 2
        · exact K.mem_image _ hJv.le fun i => (hq i).le
        · push Not at hq
          rw [shiftPlane_eq_self hq] at hJe
          rw [hJe]
          exact mem_image_of_mem _ hz
      obtain ⟨hpn, hpc⟩ := K.point_mem hm
      have hpb : K.point (J v) ∉ S.boundary := fun hb => by
        have := (K.coord_zero_iff _ hpn).2 hb
        rw [hpc] at this
        exact hJv.ne' this
      exact ⟨hm, B.unslide_eq_of_slide_eq hpb
        (by rw [B.slide_eq hpn hpb, hpc, hJe, K.point_coord z hz])⟩
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem hO fun z hz => (hJ z hz).2)
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (fun z => J (K.coord z)) x :=
      (contDiffAt_invFunOn_shiftPlane (B.coord_pos hp hx)).contMDiffAt.comp x
        (K.contMDiffOn_coord.contMDiffAt (K.isOpen_nbhd.mem_nhds hp))
    refine ((K.contMDiffOn_point _ (hJ x ⟨hp, hx⟩).1).comp
      (s := K.nbhd ∩ S.boundaryᶜ) x h1.contMDiffWithinAt fun z hz => (hJ z hz).1).contMDiffAt hO
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [h, isOpen_compl_boundary.mem_nhds hx] with z hz hzb
    exact B.unslide_eq_of_slide_eq hzb hz

end Canon.MarkedSurface.ShiftBoxes

end
