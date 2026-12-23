import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Existence

/-!
# Charts adapted to a smooth domain of a three-manifold

A closed set of a smooth 3-manifold which near each of its points is either a neighbourhood or a
half-space in a chart has at every point of the manifold small cubical charts in which it is the
whole chart, empty or a half-space through the centre. Such a set is the closure of its interior.

## Main definitions

* `Canon.IsHalfSpaceDomain`

## Main results

* `Canon.IsHalfSpaceDomain.exists_chart`
* `Canon.IsHalfSpaceDomain.interior_closure_compl`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

omit [IsManifold (𝓡 3) ∞ X] in
/-- A smooth chart at a point, restricted to a neighbourhood, translated and stretched, has a
target which contains the cube of radius 3 about the image `0` of the point. -/
theorem exists_cubicalChart_of_chart {c : OpenPartialHomeomorph X (Fin 3 → ℝ)}
    (hc : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ c.symm c.target) {W : Set X} (hW : IsOpen W)
    {p : X} (hp : p ∈ c.source) (hpW : p ∈ W) :
    ∃ (φ : OpenPartialHomeomorph X (Fin 3 → ℝ)) (a : ℝ), 0 < a ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧ φ.source ⊆ c.source ∩ W ∧
      ∀ q, φ q = a • (c q - c p) := by
  set c₁ := c.restrOpen W hW
  have hp₁ : p ∈ c₁.source := ⟨hp, hpW⟩
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (c₁.open_target.mem_nhds (c₁.map_source hp₁))
  let T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := (Homeomorph.addRight (-c p)).trans
    (Homeomorph.smulOfNeZero (3 / r) (div_ne_zero three_ne_zero hr.ne'))
  have hval : ∀ q, c₁.transHomeomorph T q = (3 / r) • (c q - c p) := fun q ↦ by
    simp [T, c₁, sub_eq_add_neg]
  refine ⟨c₁.transHomeomorph T, 3 / r, by positivity, ?_, ?_, fun q hq ↦ ?_, hp₁,
    by simp [hval], fun q hq ↦ hq, hval⟩
  · have hT : ContDiff ℝ ∞ T :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r) • (q + -c p) from
        (contDiff_id.add contDiff_const).const_smul _
    exact hT.contMDiff.comp_contMDiffOn (hc.mono inter_subset_left)
  · have hT : ContDiff ℝ ∞ T.symm :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r)⁻¹ • q + - -c p from
        (contDiff_id.const_smul _).add contDiff_const
    exact (hc'.mono inter_subset_left).comp hT.contMDiff.contMDiffOn fun q hq ↦ hq
  · refine hsub ?_
    have hq' : ‖q‖ ≤ 3 := mem_closedBall_zero_iff.1 hq
    change (3 / r)⁻¹ • q + - -c p ∈ closedBall (c p) r
    rw [mem_closedBall, dist_eq_norm, neg_neg, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hq' hr.le

/-- A closed set which about each of its points is a neighbourhood or is the half-space
`0 ≤ φ · 0` of a chart `φ` of the maximal atlas. -/
def IsHalfSpaceDomain (D : Set X) : Prop :=
  IsClosed D ∧ ∀ x ∈ D, D ∈ 𝓝 x ∨
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, x ∈ φ.source ∧ ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ φ q 0

variable {D : Set X}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] in
/-- In a chart in which the set is a half-space, the closure of its complement is the opposite
half-space. -/
theorem mem_closure_compl_iff {φ : OpenPartialHomeomorph X (Fin 3 → ℝ)}
    (hφ : ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ φ q 0) {q : X} (hq : q ∈ φ.source) :
    q ∈ closure Dᶜ ↔ φ q 0 ≤ 0 := by
  constructor
  · intro hqc
    by_contra! hlt
    obtain ⟨z, hz, hzD⟩ := mem_closure_iff.1 hqc _ ((φ.continuousOn.isOpen_inter_preimage
      φ.open_source (isOpen_lt continuous_const (continuous_apply 0)))) ⟨hq, hlt⟩
    exact hzD ((hφ z hz.1).2 (le_of_lt hz.2))
  · intro hle
    refine mem_closure_iff.2 fun O hO hqO ↦ ?_
    have hV : φ '' (φ.source ∩ O) ∈ 𝓝 (φ q) :=
      (φ.isOpen_image_of_subset_source (φ.open_source.inter hO) inter_subset_left).mem_nhds
        ⟨q, ⟨hq, hqO⟩, rfl⟩
    have hcont : Continuous fun t : ℝ ↦ φ q - t • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (by simpa using hV))
    have hmem : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
      simpa [abs_of_pos hε] using half_lt_self hε
    obtain ⟨z, ⟨hz, hzO⟩, hzq⟩ := hball hmem
    refine ⟨z, hzO, fun hzD ↦ ?_⟩
    have := (hφ z hz).1 hzD
    rw [hzq] at this
    simp at this
    linarith

namespace IsHalfSpaceDomain

/-- About every point of the manifold there is a small cubical chart in which the set is the
whole chart, empty, or a half-space whose boundary plane passes through the centre. -/
theorem exists_chart (hD : IsHalfSpaceDomain D) {W : Set X} (hW : IsOpen W) {p : X} (hp : p ∈ W) :
    ∃ φ : OpenPartialHomeomorph X (Fin 3 → ℝ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧ φ.source ⊆ W ∧
      (φ.source ⊆ interior D ∨ Disjoint φ.source D ∨
        ∀ q ∈ φ.source, (q ∈ D ↔ 0 ≤ φ q 0) ∧ (q ∈ closure Dᶜ ↔ φ q 0 ≤ 0)) := by
  by_cases hint : p ∈ interior D ∨ p ∉ D
  · have hV : ∃ V, IsOpen V ∧ p ∈ V ∧ (V ⊆ interior D ∨ Disjoint V D) := by
      rcases hint with h | h
      · exact ⟨_, isOpen_interior, h, .inl subset_rfl⟩
      · exact ⟨_, hD.1.isOpen_compl, h, .inr disjoint_compl_left⟩
    obtain ⟨V, hV, hpV, hVD⟩ := hV
    obtain ⟨φ, -, -, hφ, hφ', hball, hps, h0, hsub, -⟩ := exists_cubicalChart_of_chart
      (contMDiffOn_coordChart p) (contMDiffOn_coordChart_symm p) (hW.inter hV)
      (mem_coordChart_source p) ⟨hp, hpV⟩
    have hsV : φ.source ⊆ V := fun q hq ↦ (hsub hq).2.2
    exact ⟨φ, hφ, hφ', hball, hps, h0, fun q hq ↦ (hsub hq).2.1,
      hVD.imp hsV.trans fun h ↦ .inl (h.mono_left hsV)⟩
  push Not at hint
  obtain ⟨hnot, hpD⟩ := hint
  obtain ⟨c, hc, hpc, hcD⟩ := (hD.2 p hpD).resolve_left fun h ↦ hnot (mem_interior_iff_mem_nhds.2 h)
  set e := EuclideanSpace.equiv (Fin 3) ℝ
  set c₁ := c.transHomeomorph e.toHomeomorph
  have hc₁ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c₁ c₁.source :=
    e.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
  have hc₁' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ c₁.symm c₁.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp e.symm.contDiff.contMDiff.contMDiffOn
      fun y hy ↦ hy
  have hc₁D : ∀ q ∈ c₁.source, q ∈ D ↔ 0 ≤ c₁ q 0 := fun q hq ↦ hcD q hq
  have hp0 : c₁ p 0 = 0 := by
    refine le_antisymm ((mem_closure_compl_iff hc₁D hpc).1 ?_) ((hc₁D p hpc).1 hpD)
    rw [closure_compl]
    exact hnot
  obtain ⟨φ, a, ha, hφ, hφ', hball, hps, h0, hsub, hval⟩ :=
    exists_cubicalChart_of_chart hc₁ hc₁' hW hpc hp
  refine ⟨φ, hφ, hφ', hball, hps, h0, fun q hq ↦ (hsub hq).2, .inr (.inr ?_)⟩
  have hφD : ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ φ q 0 := fun q hq ↦ by
    rw [hc₁D q (hsub hq).1, hval, Pi.smul_apply, Pi.sub_apply, hp0, sub_zero, smul_eq_mul,
      mul_nonneg_iff_of_pos_left ha]
  exact fun q hq ↦ ⟨hφD q hq, mem_closure_compl_iff hφD hq⟩

/-- The closure of the complement has no interior outside the complement. -/
theorem interior_closure_compl (hD : IsHalfSpaceDomain D) : interior (closure Dᶜ) = Dᶜ := by
  refine Subset.antisymm (fun p hp hpD ↦ ?_) (interior_maximal subset_closure hD.1.isOpen_compl)
  obtain ⟨φ, -, -, -, hps, h0, hsub, hcase⟩ := hD.exists_chart isOpen_interior hp
  rcases hcase with h | h | h
  · have hc : p ∈ closure Dᶜ := interior_subset hp
    rw [closure_compl] at hc
    exact hc (h hps)
  · exact disjoint_left.1 h hps hpD
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hps)
    set q : Fin 3 → ℝ := Pi.single 0 (ε / 2)
    have hq : q ∈ φ.target := hball (by
      simp [h0, q, Pi.norm_single, abs_of_pos hε, half_lt_self hε])
    have := ((h _ (φ.map_target hq)).2.1
      (interior_subset (hsub (φ.map_target hq))))
    rw [φ.right_inv hq] at this
    simp [q] at this
    linarith

end IsHalfSpaceDomain

end Canon
