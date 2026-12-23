import Canon.Skein.MultiCurve.DehnThurston

namespace DehnThurston.MirrorSanity

open Set Topology ComplexConjugate Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}

/-- Every parametrised pants decomposition `P` has a mirror image `P'`: the same numbers `d` and
`s`, and annulus charts `(z, h) ↦ P.annulus i (z⁻¹, h)`. In the proof the pants charts of `P'` are
those of `P` precomposed with the reflection `z ↦ -conj z` of the model pants, which exchanges
`∂₁P` and `∂₂P`, so the legs `1` and `2` of every pair of pants are exchanged. The statement fixes
only `d`, `s` and the annulus charts of `P'`.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
theorem exists_mirror_annulus (P : ParametrizedPantsDecomposition I S B) :
    ∃ P' : ParametrizedPantsDecomposition I S B, P'.d = P.d ∧ P'.s = P.s ∧
      ∀ (i : Fin (P.d + P.s)) (i' : Fin (P'.d + P'.s)), (i' : ℕ) = i →
        ∀ z h, P'.annulus i' (z, h) = P.annulus i (z⁻¹, h) := by
  let σ : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)
  have hσ : ∀ z, σ z = -conj z := fun _ ↦ rfl
  have hσσ : ∀ z, σ (σ z) = z := fun z ↦ by simp [hσ]
  have hn2 : ∀ z : ℂ, ‖-conj z - -2‖ = ‖z - 2‖ := fun z ↦ by
    rw [show -conj z - -2 = -conj (z - 2) by rw [map_sub, map_ofNat]; ring, norm_neg,
      Complex.norm_conj]
  have hn3 : ∀ z : ℂ, ‖-conj z - 2‖ = ‖z - -2‖ := fun z ↦ by
    rw [show -conj z - 2 = -conj (z - -2) by rw [map_sub, map_neg, map_ofNat]; ring, norm_neg,
      Complex.norm_conj]
  have hP : ∀ z ∈ pants, σ z ∈ pants := by
    intro z hz
    simp only [pants, mem_sdiff, Metric.mem_closedBall, mem_union, Metric.mem_ball,
      dist_eq_norm, hσ] at hz ⊢
    rw [sub_zero, norm_neg, Complex.norm_conj, hn2, hn3]
    rw [sub_zero] at hz
    tauto
  have hσP : σ '' pants = pants :=
    Subset.antisymm (image_subset_iff.2 hP) fun z hz ↦ ⟨σ z, hP z hz, hσσ z⟩
  have hσF : σ '' frontier pants = frontier pants := by rw [σ.image_frontier, hσP]
  have hσI : σ '' interior pants = interior pants := by rw [σ.image_interior, hσP]
  let sw : Fin 3 → Fin 3 := ![0, 2, 1]
  have hsw : ∀ k, (sw k = 0 ↔ k = 0) := by decide
  have hE : ∀ a : ℝ, -conj (Complex.exp (a * Complex.I)) =
      Complex.exp ((π - a : ℝ) * Complex.I) := by
    intro a
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show ((π - a : ℝ) : ℂ) * Complex.I = π * Complex.I + a * -Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have key : ∀ (c : ℂ) (r a : ℝ), -conj (c + r * Complex.exp (a * Complex.I)) =
      -conj c + r * Complex.exp ((π - a : ℝ) * Complex.I) := by
    intro c r a
    rw [map_add, map_mul, Complex.conj_ofReal, ← hE a]
    ring
  have hc : ∀ k θ, σ (pantsCircle k (![4, 1, 1] k) θ) =
      pantsCircle (sw k) (![4, 1, 1] (sw k)) (-θ) := by
    intro k θ
    rw [hσ, pantsCircle, pantsCircle, key]
    fin_cases k
    · show -conj (0 : ℂ) + ((4 : ℝ) : ℂ) * Complex.exp ((π - (π / 2 + θ) : ℝ) * Complex.I) =
        (0 : ℂ) + ((4 : ℝ) : ℂ) * Complex.exp ((π / 2 + -θ : ℝ) * Complex.I)
      rw [show π - (π / 2 + θ) = π / 2 + -θ by ring, map_zero, neg_zero]
    · show -conj (-2 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((π - (0 + θ) : ℝ) * Complex.I) =
        (2 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((π + -θ : ℝ) * Complex.I)
      rw [show π - (0 + θ) = π + -θ by ring, map_neg, map_ofNat, neg_neg]
    · show -conj (2 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((π - (π + θ) : ℝ) * Complex.I) =
        (-2 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp ((0 + -θ : ℝ) * Complex.I)
      rw [show π - (π + θ) = 0 + -θ by ring, map_ofNat]
  have hA : ∀ (i : Fin (P.d + P.s)) (T : Set ℝ),
      (fun x : Circle × ℝ ↦ P.annulus i (x.1⁻¹, x.2)) '' (univ ×ˢ T) =
        P.annulus i '' (univ ×ˢ T) := by
    intro i T
    ext y
    constructor
    · rintro ⟨⟨z, h⟩, ⟨-, hh⟩, rfl⟩
      exact ⟨(z⁻¹, h), ⟨trivial, hh⟩, rfl⟩
    · rintro ⟨⟨z, h⟩, ⟨-, hh⟩, rfl⟩
      exact ⟨(z⁻¹, h), ⟨trivial, hh⟩, by simp⟩
  have hK : ∀ (p : P.Pants) (X : Set ℂ), (fun z ↦ P.chart p (σ z)) '' X = P.chart p '' (σ '' X) :=
    fun p X ↦ (image_image _ _ _).symm
  have hgA : IsEmbedding fun x : ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) ↦
      (⟨(x.1.1⁻¹, x.1.2), ⟨trivial, x.2.2⟩⟩ : ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ))) := by
    have hc : Continuous fun x : ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) ↦
        (⟨(x.1.1⁻¹, x.1.2), ⟨trivial, x.2.2⟩⟩ : ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ))) :=
      Continuous.subtype_mk (by fun_prop) _
    exact (Homeomorph.mk ⟨_, _, fun x ↦ by simp, fun x ↦ by simp⟩ hc hc).isEmbedding
  have hgP : IsEmbedding fun x : ↥pants ↦ (⟨σ x, hP x x.2⟩ : ↥pants) := by
    have hc : Continuous fun x : ↥pants ↦ (⟨σ x, hP x x.2⟩ : ↥pants) :=
      (σ.continuous.comp continuous_subtype_val).subtype_mk _
    exact (Homeomorph.mk ⟨_, _, fun x ↦ Subtype.ext (hσσ x), fun x ↦ Subtype.ext (hσσ x)⟩
      hc hc).isEmbedding
  refine ⟨{
    d := P.d
    s := P.s
    isConnectedSurface := P.isConnectedSurface
    finite_pants := P.finite_pants
    leg_injective := fun q q' h ↦ by
      have h2 := P.leg_injective (a₁ := (q.1, sw q.2)) (a₂ := (q'.1, sw q'.2)) h
      simp only [Prod.mk.injEq] at h2
      refine Prod.ext h2.1 ?_
      have : ∀ a b : Fin 3, sw a = sw b → a = b := by decide
      exact this _ _ h2.2
    exists_leg_bottom := fun i ↦ by
      rw [← P.exists_leg_bottom i]
      exact ⟨fun ⟨p, k, h⟩ ↦ ⟨p, sw k, h⟩, fun ⟨p, k, h⟩ ↦ ⟨p, sw k, by
        have : ∀ a : Fin 3, sw (sw a) = a := by decide
        rwa [this]⟩⟩
    exists_leg_top := fun i ↦ (P.exists_leg_top i).imp id fun ⟨p, k, h⟩ ↦ ⟨p, sw k, by
      have : ∀ a : Fin 3, sw (sw a) = a := by decide
      rwa [this]⟩
    annulus := fun i x ↦ P.annulus i (x.1⁻¹, x.2)
    isEmbedding_annulus := fun i ↦ (P.isEmbedding_annulus i).comp hgA
    disjoint_annulus := fun i j hij ↦ by
      simp only [hA]
      exact P.disjoint_annulus hij
    inter_boundary := fun i ↦ by
      simp only [hA]
      exact P.inter_boundary i
    boundary_subset := by
      simp only [hA]
      exact P.boundary_subset
    subset_boundary := P.subset_boundary
    base_mem := fun i h hh hB ↦ by
      simp only [hA] at hB
      simpa using P.base_mem i h hh hB
    Pants := P.Pants
    leg := fun p k ↦ P.leg p (sw k)
    chart := fun p z ↦ P.chart p (σ z)
    isEmbedding_chart := fun p ↦ (P.isEmbedding_chart p).comp hgP
    chart_boundary := fun p k θ ↦ by
      dsimp only
      rw [hc, P.chart_boundary]
      simp only [hsw k]
      congr 2
      split_ifs <;> simp [Circle.exp_neg]
    inter_annulus := fun p ↦ by
      simp only [hA, hK, hσP, hσF]
      exact P.inter_annulus p
    disjoint_chart := fun p q hpq ↦ by
      simp only [hK, hσP, hσI]
      exact P.disjoint_chart hpq
    cover := by
      simp only [hA, hK, hσP]
      exact P.cover }, rfl, rfl, ?_⟩
  intro i i' hi z h
  obtain rfl : i' = i := Fin.ext hi
  rfl

end DehnThurston.MirrorSanity
