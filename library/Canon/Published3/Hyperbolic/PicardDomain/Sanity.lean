/-
Tests for the fundamental domain of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.PicardDomain
import Canon.Published3.Hyperbolic.PicardDomain

/-!
# Tests for the fundamental domain of the Picard group

* Every point of hyperbolic 3-space is carried into the domain by a matrix of `SL(2, ℤ[i])`.
* A matrix that carries an interior point of the domain to an interior point is `1` or `-1`.
* The interior is given by the strict inequalities; the point `(0, 1)` and the corner over
  `(1 + i)/2` lie in the domain, and the point `(0, 1/2)` does not.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic Matrix

/-- The point `(0, 1)` lies in the fundamental domain. -/
theorem zero_one_mem_picardDomain : UpperHalfSpace.mk 0 1 one_pos ∈ picardDomain := by
  simp [picardDomain]

/-- A lowest point of the fundamental domain: the corner over `(1 + i)/2`, at the height `√(1/2)`.
-/
theorem corner_mem_picardDomain :
    UpperHalfSpace.mk ⟨1 / 2, 1 / 2⟩ (Real.sqrt (1 / 2)) (by positivity) ∈ picardDomain := by
  have h : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [picardDomain, Set.mem_ofPred_eq, Complex.normSq_apply, UpperHalfSpace.mk_z,
    UpperHalfSpace.mk_t, h]
  norm_num [abs_of_pos]

/-- The point `(0, 1/2)` does not lie in the fundamental domain: it is below the hemisphere. -/
theorem zero_half_notMem_picardDomain :
    UpperHalfSpace.mk 0 (1 / 2) (by norm_num) ∉ picardDomain := by
  rintro ⟨-, -, -, h⟩
  norm_num at h

/-- The interior of the fundamental domain of the Picard group is given by strict inequalities. -/
theorem interior_picardDomain : interior picardDomain =
    {p | |p.z.re| < 1 / 2 ∧ 0 < p.z.im ∧ p.z.im < 1 / 2 ∧ 1 < Complex.normSq p.z + p.t ^ 2} := by
  have key : ∀ p ∈ interior picardDomain, ∀ v : ℂ × ℝ, ∃ s : ℝ, 0 < s ∧
      (∃ q ∈ picardDomain, q.z = p.z + s * v.1 ∧ q.t = p.t + s * v.2) ∧
        ∃ q ∈ picardDomain, q.z = p.z - s * v.1 ∧ q.t = p.t - s * v.2 := by
    intro p hp v
    have hc : Filter.Tendsto (fun s : ℝ => UpperHalfSpace.coords p + s • v) (nhds 0)
        (nhds (UpperHalfSpace.coords p)) := by
      have h : Continuous fun s : ℝ => UpperHalfSpace.coords p + s • v := by fun_prop
      simpa using h.tendsto 0
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually
      (UpperHalfSpace.isOpenEmbedding_coords.isOpenMap.image_mem_nhds
        (mem_interior_iff_mem_nhds.1 hp)))
    obtain ⟨q, hq, hqp⟩ := h (y := ε / 2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    obtain ⟨r, hr, hrp⟩ := h (y := -(ε / 2)) (by
      rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    refine ⟨ε / 2, half_pos hε, ⟨q, hq, ?_, ?_⟩, r, hr, ?_, ?_⟩
    · simpa using congrArg Prod.fst hqp
    · simpa using congrArg Prod.snd hqp
    · simpa [sub_eq_add_neg] using congrArg Prod.fst hrp
    · simpa [sub_eq_add_neg] using congrArg Prod.snd hrp
  refine Set.Subset.antisymm (fun p hp => ?_) (interior_maximal (fun p hp => ?_) ?_)
  · obtain ⟨s, hs, ⟨q, hq, hqz, -⟩, r, hr, hrz, -⟩ := key p hp (1, 0)
    obtain ⟨s', hs', ⟨q', hq', hqz', -⟩, r', hr', hrz', -⟩ := key p hp (Complex.I, 0)
    obtain ⟨u, hu, -, w, hw, hwz, hwt⟩ := key p hp (0, 1)
    have h1 := abs_le.1 hq.1
    have h2 := abs_le.1 hr.1
    have h3 := hq'.2.2.1
    have h4 := hr'.2.1
    have h5 := hw.2.2.2
    have h6 := w.t_pos
    simp [hqz, hrz] at h1 h2
    simp [hqz', hrz'] at h3 h4
    rw [hwz, hwt] at h5
    rw [hwt] at h6
    simp at h5 h6
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by nlinarith⟩
  · exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  · exact Picard.isOpen_halfSetInterior

/-- Every point is carried into the domain by a matrix with Gaussian integers as coefficients. -/
theorem exists_smul_mem_picardDomain (p : UpperHalfSpace) :
    ∃ g : SpecialLinearGroup (Fin 2) GaussianInt,
      SpecialLinearGroup.map GaussianInt.toComplex g • p ∈ picardDomain := by
  obtain ⟨g, h1, h2⟩ := Picard.exists_smul_mem_halfSet p
  exact ⟨g, h1.1, h1.2.1, h1.2.2, h2⟩

/-- Only the matrices `1` and `-1` carry an interior point of the domain to an interior point. -/
theorem eq_one_or_eq_neg_one {g : SpecialLinearGroup (Fin 2) GaussianInt} {p : UpperHalfSpace}
    (hp : p ∈ interior picardDomain)
    (hg : SpecialLinearGroup.map GaussianInt.toComplex g • p ∈ interior picardDomain) :
    g = 1 ∨ g = -1 := by
  rw [interior_picardDomain] at hp hg
  exact Picard.eq_one_or_eq_neg_one_of_smul_mem hp hg

end Published3.Hyperbolic
