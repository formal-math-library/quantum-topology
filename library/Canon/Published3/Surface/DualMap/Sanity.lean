import Canon.Lemmas.Links3.Surface.DualMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.DualMaps
import Canon.Published3.Surface.DualMap

/-!
# Tests for maps dual to closed curves

On the torus the map `(x, y) ↦ -y` is dual to the circle `u ↦ (u, 1)`, and its complex conjugate is
not. Along a closed curve transverse to `c` the degree of a map dual to `c` is the intersection
number. Every embedded circle on a compact Riemann surface has a dual map.
-/

namespace Published3.DualMapSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open HeegaardFloer FurtherProofs.RationalSurgery Published3.DualMap Set

/-- The map `(x, y) ↦ -y` of the torus is dual to the circle `u ↦ (u, 1)`: a curve that crosses
this circle upwards moves the value counterclockwise through `-1`. -/
theorem isPoincareDualMap_height : IsPoincareDualMap (fun u => AngleTorus.mk u 1) height := by
  refine ⟨fun x => neg_inj.trans ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, ?_⟩,
    fun δ hδ s t h htr => ?_⟩
  · rintro ⟨u, rfl⟩
    rfl
  · have h2 : (δ (Circle.exp t)).2 = 1 := (congrArg Prod.snd h).symm
    simp only [velocity_horizontal, map_one, one_mul] at htr ⊢
    filter_upwards [eventually_im_zpow hδ h2 htr one_pos] with θ hθ
    rw [zpow_one] at hθ
    have : ((height (δ (Circle.exp θ)) : Circle) : ℂ).im = -((δ (Circle.exp θ)).2 : ℂ).im := rfl
    rw [this, mul_neg]
    exact neg_neg_of_pos hθ

section Degree

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}
  {u : C(S, Circle)}

/-- The degree of a map dual to `c` along a closed curve `δ` transverse to `c` is the number of
crossings, counted with the sign of the area spanned by the velocities of `c` and of `δ`. The set
`P` holds the parameters of `δ` at the crossings, and `σ` gives those of `c`. -/
theorem mapDegree_comp (h : IsPoincareDualMap c u) (δ : C(Circle, S))
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) (P : Finset Circle)
    (σ : Circle → Circle) (hP : ∀ v, δ v ∈ range c ↔ v ∈ P)
    (hσ : ∀ v ∈ P, c (σ v) = δ v ∧ (conj (velocity c (σ v)) * velocity δ v).im ≠ 0) :
    Circle.mapDegree (u.comp δ) =
      ∑ v ∈ P, (SignType.sign (conj (velocity c (σ v)) * velocity δ v).im : ℤ) := by
  let a : P → ℝ := fun v => (conj (velocity c (σ v)) * velocity δ v).im
  let e : P → ℤˣ := fun v => if 0 < a v then 1 else -1
  have hea (v : P) : 0 < ((e v : ℤ) : ℝ) * a v := by
    simp only [e]
    split_ifs with h0
    · simpa using h0
    · have := lt_of_le_of_ne (not_lt.1 h0) (hσ v v.2).2
      simpa using this
  have hsign (v : P) : (SignType.sign (a v) : ℤ) = e v := by
    simp only [e]
    split_ifs with h0
    · simp [sign_pos h0]
    · simp [sign_neg (lt_of_le_of_ne (not_lt.1 h0) (hσ v v.2).2)]
  have hc (v : P) (t : ℝ) (ht : Circle.exp t = v) : ∀ᶠ θ in 𝓝[≠] t,
      ((e v : ℤ) : ℝ) * (θ - t) * (u (δ (Circle.exp θ)) : ℂ).im < 0 := by
    have hv := hσ v v.2
    have h1 := hea v
    simp only [a, ← ht] at hv h1
    filter_upwards [h.im_change δ hδ (σ (Circle.exp t)) t hv.1 hv.2] with θ hθ
    rw [mul_assoc] at hθ ⊢
    rcases Int.units_eq_one_or (e v) with he | he <;> rw [he] at h1 ⊢
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1 ⊢
      exact (pos_iff_neg_of_mul_neg hθ).1 h1
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Left.neg_pos_iff, Left.neg_neg_iff] at h1 ⊢
      exact pos_of_mul_neg_right hθ h1.le
  rw [mapDegree_eq_degree, ← Finset.sum_coe_sort P fun v =>
    (SignType.sign (conj (velocity c (σ v)) * velocity δ v).im : ℤ)]
  rw [FloerAnalysis.BDC.degree_eq_sum_of_crossings (φ := u.comp δ) (fun v : P => (v : Circle))
    Subtype.val_injective (fun w => by
      rw [ContinuousMap.comp_apply, h.eq_neg_one_iff, hP]
      exact ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩) e
    (fun v t ht => by
      filter_upwards [nhdsGT_le_nhdsNE t (hc v t ht), self_mem_nhdsWithin] with θ hθ (h : t < θ)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h])
    (fun v t ht => by
      filter_upwards [nhdsLT_le_nhdsNE t (hc v t ht), self_mem_nhdsWithin] with θ hθ (h : θ < t)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h])]
  exact Finset.sum_congr rfl fun v _ => (hsign v).symm

/-- A map dual to `c` has degree zero along `c`. -/
theorem mapDegree_comp_self (h : IsPoincareDualMap c u) (hc : Continuous c) :
    Circle.mapDegree (u.comp ⟨c, hc⟩) = 0 := by
  rw [mapDegree_eq_degree, show u.comp ⟨c, hc⟩ = ContinuousMap.const _ (-1) from
    ContinuousMap.ext fun z => (h.eq_neg_one_iff _).2 (mem_range_self z), Circle.degree_const]

end Degree

/-- The degree of `(x, y) ↦ -y` along the vertical circle of the torus is the intersection number
`1` of the horizontal circle with it. -/
theorem mapDegree_height : Circle.mapDegree (height.comp vertical) = 1 := by
  rw [mapDegree_comp isPoincareDualMap_height _ contMDiff_vertical {1} id (fun v => ?_)
    fun v hv => ?_]
  · simp [velocity_horizontal, vertical, velocity_vertical]
  · rw [Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ => (congrArg Prod.snd hu).symm, fun h => ⟨1, by rw [h]; rfl⟩⟩
  · rw [Finset.mem_singleton] at hv
    subst hv
    exact ⟨rfl, by simp [velocity_horizontal, vertical, velocity_vertical]⟩

/-- The complex conjugate of a dual map need not be dual to the same curve: on the torus
`(x, y) ↦ -y⁻¹` is not dual to the circle `u ↦ (u, 1)`. -/
theorem not_isPoincareDualMap_inv :
    ¬ IsPoincareDualMap (fun u => AngleTorus.mk u 1) height⁻¹ := fun h => by
  have htr : (conj (velocity (fun u => AngleTorus.mk u 1) 1) *
      velocity vertical (Circle.exp 0)).im ≠ 0 := by
    simp [velocity_horizontal, vertical, velocity_vertical]
  have h0 : AngleTorus.mk 1 1 = vertical (Circle.exp 0) := by rw [Circle.exp_zero]; rfl
  obtain ⟨θ, h1, h2⟩ := ((h.im_change vertical contMDiff_vertical 1 0 h0 htr).and
    (isPoincareDualMap_height.im_change vertical contMDiff_vertical 1 0 h0 htr)).exists
  have h3 : ((height⁻¹ (vertical (Circle.exp θ)) : Circle) : ℂ).im =
      -((height (vertical (Circle.exp θ)) : Circle) : ℂ).im := by
    rw [ContinuousMap.inv_apply, Circle.coe_inv_eq_conj, Complex.conj_im]
  rw [h3] at h1
  linarith

/-- Every smoothly embedded circle on a compact Riemann surface has a dual map. -/
theorem exists_isPoincareDualMap {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) : ∃ u, IsPoincareDualMap c u := by
  obtain ⟨u, h1, -, h2, -⟩ := FloerAnalysis.GenusDetection.exists_dualMaps
    (c := fun _ : Fin 1 => c) (fun _ => hc) fun i j hij => absurd (Subsingleton.elim i j) hij
  refine ⟨u 0, h1 0, fun δ hδ s t h htr => ?_⟩
  filter_upwards [h2 0 δ hδ s _ h htr t rfl] with θ hθ
  rw [HeegaardFloer.ClassMaslov.lineSign_eq, mul_assoc] at hθ
  rw [mul_assoc]
  split_ifs at hθ with h0
  · simp only [Units.val_one, Int.cast_one, one_mul] at hθ
    exact mul_neg_of_pos_of_neg h0 hθ
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_neg_iff] at hθ
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 h0) htr) hθ

end Published3.DualMapSanity
