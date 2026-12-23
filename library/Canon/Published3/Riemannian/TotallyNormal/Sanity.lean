/-
Tests for totally normal neighbourhoods.
-/
import Canon.Lemmas.Links3.Riemannian.TotallyNormal
import Canon.Published3.Riemannian.TotallyNormal

/-!
# Tests for totally normal neighbourhoods

* Every point in the domain of a smooth metric has a totally normal neighbourhood.
* Any two of its points are joined by exactly one geodesic from the first point with an initial
  velocity shorter than the radius, and the exponential map is determined by the metric.
* On the Euclidean line the interval `(-1, 1)` is a totally normal neighbourhood with the radius `2`
  and the exponential map `p + v`, but not with the radius `1`.
-/

namespace Published3.Riemannian.TotallyNormalSanity

open Set
open scoped Manifold ContDiff Topology
open _root_.Riemannian (IsMetricOn)

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- **Property.** Every point has a totally normal neighbourhood. -/
theorem exists_isTotallyNormal_nhds (hg : IsMetricOn g U) {p : E} (hp : p ∈ U) :
    ∃ (W : Set E) (δ : ℝ) (Φ : OpenPartialHomeomorph (E × E) (E × E)), W ∈ 𝓝 p ∧
      IsTotallyNormal g U W δ Φ :=
  exists_isTotallyNormal hg hp

omit [FiniteDimensional ℝ E] in
/-- **Property.** A point of a totally normal neighbourhood is reached from another one with exactly
one initial velocity shorter than the radius. -/
theorem existsUnique_velocity {W : Set E} {δ : ℝ} {Φ : OpenPartialHomeomorph (E × E) (E × E)}
    (h : IsTotallyNormal g U W δ Φ) {p q : E} (hp : p ∈ W) (hq : q ∈ W) :
    ∃! v, √(g p v v) < δ ∧ Φ (p, v) = (p, q) := by
  obtain ⟨-, hs, ht, he⟩ := h
  have hpq : (p, q) ∈ Φ.target := ht ⟨hp, hq⟩
  have h1 := Φ.map_target hpq
  have h2 := Φ.right_inv hpq
  obtain ⟨c, s, -, -, -, -, -, h3⟩ := he _ h1
  have h4 : (Φ.symm (p, q)).1 = p := (congrArg Prod.fst (h3.symm.trans h2))
  have h5 : Φ.symm (p, q) = (p, (Φ.symm (p, q)).2) := Prod.ext h4 rfl
  rw [h5] at h1 h2
  rw [hs] at h1
  refine ⟨_, ⟨h1.2, h2⟩, fun v hv => ?_⟩
  exact congrArg Prod.snd (Φ.injOn (x₁ := (p, v)) (by rw [hs]; exact ⟨hp, hv.1⟩)
    (by rw [hs]; exact h1) (hv.2.trans h2.symm))

/-- **Property.** The exponential map of a totally normal neighbourhood is determined by the
metric. -/
theorem isTotallyNormal_unique (hg : IsMetricOn g U) {W W' : Set E} {δ δ' : ℝ}
    {Φ Φ' : OpenPartialHomeomorph (E × E) (E × E)} (h : IsTotallyNormal g U W δ Φ)
    (h' : IsTotallyNormal g U W' δ' Φ') : EqOn Φ Φ' (Φ.source ∩ Φ'.source) := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨c, s, hs, hU, hc, h0, h1, hΦ⟩ := h.2.2.2 z hz
  obtain ⟨c', s', hs', hU', hc', h0', h1', hΦ'⟩ := h'.2.2.2 z hz'
  have hJ : Icc (0 : ℝ) 1 ⊆ connectedComponentIn (s ∩ s') 0 :=
    isPreconnected_Icc.subset_connectedComponentIn (by simp) (subset_inter hs hs')
  have hJo : IsOpen (connectedComponentIn (s ∩ s') 0) :=
    (hc.isOpen.inter hc'.isOpen).connectedComponentIn
  have hJs := connectedComponentIn_subset (s ∩ s') 0
  have h2 := ((isGeodesicOn_iff.2 ⟨hU, hc⟩).mono hJo fun t ht => (hJs ht).1).eqOn_of_eq
    ((isGeodesicOn_iff.2 ⟨hU', hc'⟩).mono hJo fun t ht => (hJs ht).2) hg
    isPreconnected_connectedComponentIn (hJ (by simp)) (h0.trans h0'.symm) (h1.trans h1'.symm)
  rw [hΦ, hΦ', h2 (hJ (by simp))]

end Metric

section Line

/-- **Example.** On the Euclidean line the interval `(-1, 1)` is a totally normal neighbourhood with
the radius `2`, and `exp_p v = p + v`. -/
theorem exists_isTotallyNormal_line :
    ∃ Φ, IsTotallyNormal (fun _ : ℝ => innerSL ℝ) univ (Ioo (-1) 1) 2 Φ ∧
      ∀ z ∈ Φ.source, Φ z = (z.1, z.1 + z.2) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_shear one_ne_zero (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) 2
  refine ⟨Φ, ⟨h1, h2, ?_, fun z _ => ?_⟩, fun z _ => by rw [h3, one_mul]⟩
  · rintro ⟨p, q⟩ ⟨hp, hq⟩
    rw [h4]
    refine ⟨hp, ?_⟩
    rw [abs_one, one_mul, abs_lt]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  · have hl := (isGeodesicOn_const_univ (innerSL ℝ) fun t : ℝ => z.1 + t • z.2).2
      ⟨z.1, z.2, fun _ => rfl⟩
    have hd : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z.2).const_add z.1
    exact ⟨_, univ, subset_univ _, mapsTo_univ _ _, hl, by simp, hd.deriv, by simp [h3]⟩

/-- **Non-example.** With the radius `1` the interval `(-1, 1)` of the Euclidean line is not a
totally normal neighbourhood: it has points at a distance more than one. -/
theorem not_isTotallyNormal_line :
    ¬ ∃ Φ, IsTotallyNormal (fun _ : ℝ => innerSL ℝ) univ (Ioo (-1) 1) 1 Φ := by
  rintro ⟨Φ, h⟩
  have hg : IsMetricOn (fun _ : ℝ => innerSL ℝ) univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ u v => real_inner_comm v u,
      fun _ _ _ hu => real_inner_self_pos.2 hu⟩
  obtain ⟨Φ', h', hΦ'⟩ := exists_isTotallyNormal_line
  have hp : (-(3 / 4) : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨v, ⟨hv, hΦ⟩, -⟩ := existsUnique_velocity h hp
    (show (3 / 4 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
  have h1 : (-(3 / 4), v) ∈ Φ.source := by
    rw [h.2.1]
    exact ⟨hp, hv⟩
  have h2 : (-(3 / 4), v) ∈ Φ'.source := by
    rw [h'.2.1]
    exact ⟨hp, hv.trans one_lt_two⟩
  have h3 := (isTotallyNormal_unique hg h h' ⟨h1, h2⟩).symm.trans hΦ
  rw [hΦ' _ h2] at h3
  have h4 : -(3 / 4) + v = 3 / 4 := congrArg Prod.snd h3
  have h5 : v = 3 / 2 := by linarith
  rw [h5] at hv
  have h6 : √((innerSL ℝ (3 / 2 : ℝ)) (3 / 2 : ℝ)) = 3 / 2 := by
    simp [Real.sqrt_sq_eq_abs, abs_of_pos]
  rw [h6] at hv
  norm_num at hv

end Line

end Published3.Riemannian.TotallyNormalSanity
