import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Boxes

/-!
# Curves in one box

The coordinates and velocities, in a box, of a family of curves with the shapes of a diagram. If
the velocity keeps a non-zero first coordinate, the first coordinate of the point is strictly
monotone along the parameters of the box.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- Smooth curves of the shapes of those of a diagram. -/
structure IsShapedCurves (B : CurveDiagram S) (c : Fin B.numCurves → ℝ → S.carrier) : Prop where
  periodic : ∀ i, B.isArc i = false → Function.Periodic (c i) 1
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i) (paramDomain (B.isArc i))

lemma isShapedCurves (B : CurveDiagram S) : B.IsShapedCurves B.curve :=
  ⟨fun _ hi => B.isTransverse.periodic hi, B.isTransverse.contMDiffOn⟩

/-- A shift by a period does not change velocities. -/
lemma IsShapedCurves.velocity_add {c : Fin B.numCurves → ℝ → S.carrier} (hc : B.IsShapedCurves c)
    {i : Fin B.numCurves} {k : ℤ} (hk : B.isArc i = true → k = 0) (t : ℝ) :
    curveVelocityWithin S (B.isArc i) (c i) (t + k) =
      curveVelocityWithin S (B.isArc i) (c i) t := by
  cases hi : B.isArc i
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) (t + k) := by
      have := (hc.contMDiffOn i (t + k) (by simp [hi, paramDomain])).mdifferentiableWithinAt
        (by simp)
      rw [hi] at this
      exact mdifferentiableWithinAt_univ.1 this
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k) t
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const (k : ℝ))
    have he : c i ∘ (fun u : ℝ => u + k) = c i := funext fun u => by
      simpa using (hc.periodic i hi).int_mul k u
    have h := (hd.hasMFDerivAt.comp t hs).mfderiv
    rw [he] at h
    simp only [curveVelocityWithin, paramDomain, Bool.cond_false, mfderivWithin_univ]
    rw [h]
    rfl
  · simp [hk hi]

namespace Box

variable (X : Box A B) {c : Fin B.numCurves → ℝ → S.carrier}

/-- The parameters of a box. -/
def domain : Set ℝ := Icc X.left X.right ∩ paramDomain (B.isArc X.curve)

/-- The coordinates of the points of the curve of a box. -/
def point (c : Fin B.numCurves → ℝ → S.carrier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.region.coords (c X.curve t)

/-- The coordinates of the velocities of the curve of a box. -/
def velocity (c : Fin B.numCurves → ℝ → S.carrier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.region.coords.differential (c X.curve t)
    (curveVelocityWithin S (B.isArc X.curve) (c X.curve) t)

lemma isCompact_domain : IsCompact X.domain :=
  isCompact_Icc.inter_right (by cases B.isArc X.curve <;> simp [paramDomain, isClosed_Icc])

lemma convex_domain : Convex ℝ X.domain :=
  (convex_Icc _ _).inter (convex_paramDomain _)

/-- The domain of a box with an inner parameter is a proper interval. -/
lemma uniqueDiffOn_domain {t : ℝ} (ht : t ∈ Ioo X.left X.right)
    (ht' : t ∈ innerDomain (B.isArc X.curve)) : UniqueDiffOn ℝ X.domain := by
  refine uniqueDiffOn_convex X.convex_domain ⟨t, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  exact inter_mem (Icc_mem_nhds ht.1 ht.2)
    (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht') (innerDomain_subset _))

lemma hasDerivWithinAt_point (hc : B.IsShapedCurves c) {t : ℝ} (ht : t ∈ X.domain)
    (hs : c X.curve t ∈ X.region.coords.source) :
    HasDerivWithinAt (X.point c) (X.velocity c t) X.domain t :=
  (PlaneCoords.hasDerivWithinAt_comp (hc.contMDiffOn _) ht.2 hs).mono inter_subset_right

lemma continuousOn_point (hc : B.IsShapedCurves c)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source) :
    ContinuousOn (X.point c) X.domain :=
  fun t ht => (X.hasDerivWithinAt_point hc ht (hs t ht)).continuousWithinAt

lemma contDiffOn_point (hc : B.IsShapedCurves c)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source) :
    ContDiffOn ℝ ∞ (X.point c) X.domain :=
  contMDiffOn_iff_contDiffOn.1
    (X.region.coords.contMDiffOn_toFun.comp ((hc.contMDiffOn _).mono inter_subset_right) hs)

lemma continuousOn_velocity (hc : B.IsShapedCurves c) (hd : UniqueDiffOn ℝ X.domain)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source) :
    ContinuousOn (X.velocity c) X.domain :=
  ((X.contDiffOn_point hc hs).continuousOn_derivWithin hd (by simp)).congr fun t ht =>
    ((X.hasDerivWithinAt_point hc ht (hs t ht)).derivWithin (hd t ht)).symm

/-- The first coordinate is strictly monotone where its derivative has a constant sign. -/
lemma strictMonoOn_point (hc : B.IsShapedCurves c)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source) {σ : ℝ}
    (hσ : ∀ t ∈ X.domain, 0 < σ * X.velocity c t 0) :
    StrictMonoOn (fun t => σ * X.point c t 0) X.domain := by
  refine strictMonoOn_of_hasDerivWithinAt_pos X.convex_domain
    (f' := fun t => σ * X.velocity c t 0) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · exact (continuousWithinAt_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      ).continuousAt.comp_continuousWithinAt (X.continuousOn_point hc hs t ht)))
  · exact ((((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt).comp_hasDerivWithinAt t
      (X.hasDerivWithinAt_point hc (interior_subset ht) (hs t (interior_subset ht)))).const_mul
        σ).mono interior_subset
  · exact hσ t (interior_subset ht)

/-- Where the first coordinate of the velocity does not vanish, it has a constant sign. -/
lemma exists_sign (hc : B.IsShapedCurves c) (hd : UniqueDiffOn ℝ X.domain)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source)
    (hne : ∀ t ∈ X.domain, X.velocity c t 0 ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ X.domain, 0 < σ * X.velocity c t 0 := by
  have hcont : ContinuousOn (fun t => X.velocity c t 0) X.domain :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
      (X.continuousOn_velocity hc hd hs)
  rcases X.domain.eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · exact ⟨1, .inl rfl, by simp [he]⟩
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * X.velocity c t₀ 0 := by
    rcases lt_or_gt_of_ne (hne t₀ ht₀) with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  refine ⟨σ, hσ, fun t ht => ?_⟩
  by_contra h
  obtain ⟨u, hu, hu0⟩ := X.convex_domain.isPreconnected.intermediate_value ht ht₀
    (continuousOn_const.mul hcont) (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h, hσ0.le⟩)
  rcases hσ with rfl | rfl <;> simp at hu0 <;> exact hne u hu hu0

/-- The first coordinate is injective where its derivative does not vanish. -/
lemma injOn_point (hc : B.IsShapedCurves c) (hd : UniqueDiffOn ℝ X.domain)
    (hs : ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source)
    (hne : ∀ t ∈ X.domain, X.velocity c t 0 ≠ 0) :
    InjOn (fun t => X.point c t 0) X.domain := by
  obtain ⟨σ, -, hσ⟩ := X.exists_sign hc hd hs hne
  exact fun t ht u hu h => (X.strictMonoOn_point hc hs hσ).injOn ht hu (congrArg (σ * ·) h)

/-- On a box the first coordinates of the velocities of the diagram are bounded away from zero,
with a constant sign. -/
lemma exists_bound_velocity (hd : UniqueDiffOn ℝ X.domain) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ m > 0, ∀ t ∈ X.domain, m ≤ σ * X.velocity B.curve t 0 := by
  obtain ⟨σ, hσ, hpos⟩ := X.exists_sign B.isShapedCurves hd X.source X.monotone
  rcases X.domain.eq_empty_or_nonempty with he | hne
  · exact ⟨σ, hσ, 1, one_pos, by simp [he]⟩
  obtain ⟨m, hm, hmin⟩ := X.isCompact_domain.exists_isMinOn hne
    (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
      (X.continuousOn_velocity B.isShapedCurves hd X.source)) :
      ContinuousOn (fun t => σ * X.velocity B.curve t 0) _)
  exact ⟨σ, hσ, _, hpos m hm, fun t ht => hmin ht⟩

end Box

end Canon.MarkedSurface.CurveDiagram

end
