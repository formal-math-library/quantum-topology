import Canon.Other.Proofs.Lemmas.Skein.HalfPlanePoint

/-!
# Parabolic arches over the edge of the half plane

An arch of height `a / 4` whose two ends are the points `c - l / 2` and `c + l / 2` of the edge,
with its smoothness, velocity and position.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The point of the half plane with the given coordinates, the first one taken non-negative. -/
def planeCoords (u v : ℝ) : EuclideanHalfSpace 2 := halfPlanePoint !₂[u, v, 0]

lemma planeCoords_zero {u v : ℝ} (h : 0 ≤ u) : (planeCoords u v).1 0 = u := by
  rw [planeCoords, val_halfPlanePoint (by simpa using h)]; simp

lemma planeCoords_one {u v : ℝ} (h : 0 ≤ u) : (planeCoords u v).1 1 = v := by
  rw [planeCoords, val_halfPlanePoint (by simpa using h)]; simp

lemma planeCoords_inj {u v u' v' : ℝ} (h : 0 ≤ u) (h' : 0 ≤ u')
    (e : planeCoords u v = planeCoords u' v') : u = u' ∧ v = v' :=
  ⟨by rw [← planeCoords_zero (v := v) h, e, planeCoords_zero h'],
    by rw [← planeCoords_one (v := v) h, e, planeCoords_one h']⟩

lemma contMDiffOn_planeCoords {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u v : P → ℝ}
    {s : Set P} (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) (h0 : ∀ t ∈ s, 0 ≤ u t) :
    ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ (fun t => planeCoords (u t) (v t)) s := by
  refine contMDiffOn_iff.2 ⟨?_, fun a b => ?_⟩
  · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (contDiffOn_val_halfPlanePoint hu hv h0).continuousOn
  · simp only [planeCoords, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps]
    exact (contDiffOn_val_halfPlanePoint hu hv h0).mono (by simp)

lemma mfderivWithin_planeCoords {u v : ℝ → ℝ} {t u' v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ u r) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun r => planeCoords (u r) (v r)) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = !₂[u', v'] := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℝ (!₂[u', v'] : EuclideanSpace ℝ (Fin 2))
  have h : HasFDerivWithinAt (fun r => (!₂[u r, v r] : EuclideanSpace ℝ (Fin 2))) L (Icc 0 1) t :=
      by
    refine hasFDerivWithinAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact (hu.hasDerivWithinAt.hasFDerivWithinAt).congr_fderiv (by ext; simp [L])
    · exact (hv.hasDerivWithinAt.hasFDerivWithinAt).congr_fderiv (by ext; simp [L])
  have hw : HasFDerivWithinAt (fun r => (planeCoords (u r) (v r)).1) L (Icc 0 1) t := by
    refine h.congr' (fun r hr => ?_) ht
    rw [planeCoords, val_halfPlanePoint (by simpa using h0 r hr)]
    simp
  have hm : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun r => planeCoords (u r) (v r)) (Icc 0 1) t L := by
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hw.continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    exact hw
  rw [hm.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
  show (1 : ℝ) • (!₂[u', v'] : EuclideanSpace ℝ (Fin 2)) = _
  exact one_smul ℝ _

/-- The arch of height `a / 4` over the segment of length `l` about `c` of the edge. -/
def arch (a l c t : ℝ) : EuclideanHalfSpace 2 :=
  planeCoords (a * (t * (1 - t))) (c + l * (t - 1 / 2))

lemma arch_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ a * (t * (1 - t)) :=
  mul_nonneg ha (mul_nonneg ht.1 (sub_nonneg.2 ht.2))

lemma arch_start (a l c : ℝ) : arch a l c 0 = planeCoords 0 (c - l / 2) := by
  simp only [arch]; norm_num; ring_nf

lemma arch_finish (a l c : ℝ) : arch a l c 1 = planeCoords 0 (c + l / 2) := by
  simp only [arch]; norm_num; ring_nf

lemma contMDiffOn_arch {a : ℝ} (ha : 0 ≤ a) (l c : ℝ) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (arch a l c) (Icc 0 1) :=
  contMDiffOn_planeCoords (by fun_prop) (by fun_prop) fun _ ht => arch_nonneg ha ht

lemma velocity_arch {a : ℝ} (ha : 0 ≤ a) (l c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (arch a l c) (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      !₂[a * (1 - 2 * t), l] := by
  refine mfderivWithin_planeCoords ht (fun _ hr => arch_nonneg ha hr)
    ((((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).const_mul a).congr_deriv
      (by ring)) ?_
  exact ((((hasDerivAt_id' t).sub_const (1 / 2)).const_mul l).const_add c).congr_deriv (mul_one l)

lemma arch_interior {a : ℝ} (ha : 0 < a) (l c : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (𝓡∂ 2).IsInteriorPoint (arch a l c t) := by
  rw [isInteriorPoint_halfPlane, arch, planeCoords_zero
      (arch_nonneg ha.le (Ioo_subset_Icc_self ht))]
  exact mul_pos ha (mul_pos ht.1 (sub_pos.2 ht.2))

lemma arch_coords {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {l m c d s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : arch a l c s = arch b m d t) :
    a * (s * (1 - s)) = b * (t * (1 - t)) ∧ c + l * (s - 1 / 2) = d + m * (t - 1 / 2) :=
  planeCoords_inj (arch_nonneg ha hs) (arch_nonneg hb ht) h

end Canon.Skein
