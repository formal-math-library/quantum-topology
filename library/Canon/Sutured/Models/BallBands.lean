import Canon.Sutured.Models.BandFrame
import Canon.Sutured.Models.BallField
import Canon.Sutured.Models.BallSlice

/-!
# Balls with one annulus between two parallels

For `a < e` the part of the band between the heights of `a` and `e` is the annulus of a sutured
structure on the ball, the caps above and below it being `R₊` and `R₋`.

## Main definitions

* `Sutured.Test.bandHeight`: the height of the band at the parameter `t`.
* `Sutured.Test.bandBall`: the sutured structure.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- The height of the band at the parameter `t`. -/
def bandHeight (t : ℝ) : ℝ := t / Real.sqrt (1 + t ^ 2)

theorem val_band_two (p : Circle × ℝ) : (band p).val 2 = bandHeight p.2 := bandPoint_apply_two p

theorem bandHeight_zero : bandHeight 0 = 0 := by simp [bandHeight]

theorem bandHeight_neg (t : ℝ) : bandHeight (-t) = -bandHeight t := by
  simp [bandHeight, neg_div]

theorem sq_bandHeight (t : ℝ) : bandHeight t ^ 2 = t ^ 2 / (1 + t ^ 2) := by
  rw [bandHeight, div_pow, Real.sq_sqrt (by positivity)]

theorem abs_bandHeight_lt_one (t : ℝ) : |bandHeight t| < 1 := by
  have h : bandHeight t ^ 2 < 1 := by
    rw [sq_bandHeight, div_lt_one (by positivity)]; linarith
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

/-- The band between the parameters `a` and `e`, as an image of the standard band. -/
def bandBetween (a e : ℝ) (p : Circle × ℝ) : ClosedBall 3 :=
  band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)

theorem contMDiff_bandBetween (a e : ℝ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (bandBetween a e) :=
  contMDiff_band.comp (contMDiff_fst.prodMk
    (((contDiff_const.mul contDiff_id).add contDiff_const).comp_contMDiff contMDiff_snd))

theorem isEmbedding_bandBetween {a e : ℝ} (h : a < e) :
    Topology.IsEmbedding (bandBetween a e) :=
  band_isEmbedding.comp ((Homeomorph.refl Circle).prodCongr
    ((Homeomorph.mulLeft₀ ((e - a) / 2) (by linarith)).trans
      (Homeomorph.addRight ((e + a) / 2)))).isEmbedding

theorem bandHeight_le_iff {s t : ℝ} : bandHeight s ≤ bandHeight t ↔ s ≤ t :=
  strictMono_heightFun.le_iff_le

theorem bandHeight_lt_iff {s t : ℝ} : bandHeight s < bandHeight t ↔ s < t :=
  strictMono_heightFun.lt_iff_lt

/-- A point of the sphere strictly between two heights of the band lies there on the band. -/
theorem exists_bandBetween_eq {a e : ℝ} (h : a < e) {x : ClosedBall 3} (hx : ‖x.val‖ = 1)
    (ha : bandHeight a ≤ x.val 2) (he : x.val 2 ≤ bandHeight e) :
    ∃ p, p.2 ∈ Icc (-1 : ℝ) 1 ∧ bandBetween a e p = x := by
  obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hx (by
    have := abs_lt.1 (abs_bandHeight_lt_one a)
    have := abs_lt.1 (abs_bandHeight_lt_one e)
    nlinarith)
  rw [val_band_two, bandHeight_le_iff] at ha he
  dsimp only at ha he
  have hw : 0 < e - a := by linarith
  refine ⟨(z, (t - (e + a) / 2) / ((e - a) / 2)), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith
  · show band _ = _
    congr 2
    field_simp
    ring

/-- Scaling the last vector of a positive frame of the ball by a positive number. -/
theorem isPositiveFrame_smul_last {p : ClosedBall 3} {u v w : TangentSpace (𝓡∂ 3) p} {c : ℝ}
    (hc : 0 < c) (h : IsPositiveFrame (ClosedBall.orientation 3) p ![u, v, w]) :
    IsPositiveFrame (ClosedBall.orientation 3) p ![u, v, c • w] := by
  obtain ⟨b, hb, ho⟩ := h
  have hd := (ClosedBall.orientation_eq_iff_det_pos p b).1 ho
  refine exists_basis_orientation_eq _ ?_
  simp only [hb] at hd
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set D := mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p
  have e : (fun i => D (![u, v, c • w] i)) =
      Function.update (fun i => D (![u, v, w] i)) 2 (c • D w) := by
    funext i
    fin_cases i <;> simp
  rw [e, AlternatingMap.map_update_smul]
  refine smul_pos hc (hd.trans_eq ?_)
  congr 1
  funext i
  fin_cases i <;> simp

theorem positive_bandBetween {a e : ℝ} (h : a < e) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (bandBetween a e (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (bandBetween a e (z, t)) ν) :
    IsPositiveFrame (ClosedBall.orientation 3) (bandBetween a e (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => bandBetween a e (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => bandBetween a e (z, s)) t (1 : ℝ)] := by
  set k := (e - a) / 2
  set l := fun s : ℝ => k * s + (e + a) / 2
  have hk : 0 < k := by simp only [k]; linarith
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) (l t) :=
    ((contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) (l t)).mdifferentiableAt (by simp)
  have hl : HasDerivAt l k t := by
    simpa [l] using ((hasDerivAt_id t).const_mul k).add_const ((e + a) / 2)
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => bandBetween a e (z, s)) t (1 : ℝ) =
      k • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) (l t) (1 : ℝ) := by
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t hg hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    refine (congrArg (fun L => L (1 : ℝ)) h1).trans ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) (l t))
      (show (ContinuousLinearMap.toSpanSingleton ℝ k) (1 : ℝ) = k • (1 : ℝ) by simp)) ?_
    exact ContinuousLinearMap.map_smul _ k (1 : ℝ)
  rw [hd]
  exact isPositiveFrame_smul_last hk (positive_band z (l t) ν hν)

/-- The ball with the annulus between the parameters `a` and `e`. -/
def bandBall {a e : ℝ} (h : a < e) : SuturedManifold (ClosedBall.orientation 3) where
  numAnnuli := 1
  collar _ := ⟨bandBetween a e, contMDiff_bandBetween a e⟩
  collar_isEmbedding _ := isEmbedding_bandBetween h
  collar_subset _ := by
    rintro _ ⟨p, rfl⟩
    rw [ClosedBall.boundary_eq]
    exact norm_bandPoint _
  collar_disjoint i j hij := (hij (Subsingleton.elim i j)).elim
  tori := ∅
  rPlus := {x | ‖x.val‖ = 1 ∧ bandHeight e ≤ x.val 2}
  rMinus := {x | ‖x.val‖ = 1 ∧ x.val 2 ≤ bandHeight a}
  isClosed_tori := isClosed_empty
  isClosed_rPlus := (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
    (isClosed_le continuous_const
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val))
  isClosed_rMinus := (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
    (isClosed_le
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val) continuous_const)
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    linarith [bandHeight_lt_iff.2 h]
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ClosedBall.boundary_eq]
    ext x
    constructor
    · intro hx
      rcases le_or_gt (bandHeight e) (x.val 2) with he | he
      · exact Or.inl (Or.inl (Or.inl ⟨hx, he⟩))
      rcases le_or_gt (x.val 2) (bandHeight a) with ha | ha
      · exact Or.inl (Or.inl (Or.inr ⟨hx, ha⟩))
      obtain ⟨p, hp, rfl⟩ := exists_bandBetween_eq h hx ha.le he.le
      refine Or.inr (mem_iUnion.2 ⟨0, p, ?_, rfl⟩)
      simp only [bandBetween, val_band_two, bandHeight_lt_iff] at ha he
      show p.2 ∈ Ioo (-1 : ℝ) 1
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact norm_bandPoint _]
  mem_rPlus_iff _ p := by
    have hw : 0 < e - a := by linarith
    show ‖(band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val‖ = 1 ∧
      bandHeight e ≤ (band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val 2 ↔ _
    rw [and_iff_right (show ‖(band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val‖ = 1 from
        norm_bandPoint _),
      val_band_two, bandHeight_le_iff]
    constructor <;> intro <;> nlinarith
  mem_rMinus_iff _ p := by
    have hw : 0 < e - a := by linarith
    show ‖(band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val‖ = 1 ∧
      (band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val 2 ≤ bandHeight a ↔ _
    rw [and_iff_right (show ‖(band (p.1, (e - a) / 2 * p.2 + (e + a) / 2)).val‖ = 1 from
        norm_bandPoint _),
      val_band_two, bandHeight_le_iff]
    constructor <;> intro <;> nlinarith
  positive _ := positive_bandBetween h

/-- Its annulus is the part of the sphere between the two heights. -/
theorem annuli_bandBall {a e : ℝ} (h : a < e) : (bandBall h).annuli =
    {x | ‖x.val‖ = 1 ∧ bandHeight a ≤ x.val 2 ∧ x.val 2 ≤ bandHeight e} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨norm_bandPoint _, ?_, ?_⟩ <;>
    · show _ ≤ _
      simp only [bandBall, ContMDiffMap.coeFn_mk, bandBetween, val_band_two, bandHeight_le_iff]
      nlinarith
  · rintro ⟨hx, ha, he⟩
    obtain ⟨p, hp, rfl⟩ := exists_bandBetween_eq h hx ha he
    exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, p, hp, rfl⟩

end Sutured.Test
