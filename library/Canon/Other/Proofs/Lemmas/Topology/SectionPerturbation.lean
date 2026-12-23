import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension

/-!
# Sections of a field of subspaces without zeros

On a compact subset of `ℝᵐ` let `L` be a continuous field of linear maps, each of rank at least
`r`. If `m < N + r`, a map `G` to `ℝᴺ` is close to a map over whose zeros some continuous vector is
not killed by `L`: in charts where a fixed linear map inverts `L`, a value missed by a smooth
approximation is subtracted.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Canon

namespace SectionPerturbation

variable {m N r : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The map to `ℝᴺ` and the vector have no common zero on `S`. -/
def IsNonvanishingOn (L : (Fin m → ℝ) → A →L[ℝ] A) (S : Set (Fin m → ℝ))
    (Φ : C(Fin m → ℝ, Fin N → ℝ)) (v : (Fin m → ℝ) → A) : Prop :=
  ∀ y ∈ S, Φ y = 0 → L y (v y) ≠ 0

/-- A small enough perturbation keeps a pair without common zeros so. -/
theorem exists_pos_isNonvanishingOn {L : (Fin m → ℝ) → A →L[ℝ] A} {S : Set (Fin m → ℝ)}
    (hS : IsCompact S) (hL : ContinuousOn L S) {Φ : C(Fin m → ℝ, Fin N → ℝ)}
    {v : (Fin m → ℝ) → A} (hv : ContinuousOn v S) (h : IsNonvanishingOn L S Φ v) :
    ∃ ε > 0, ∀ (Φ' : C(Fin m → ℝ, Fin N → ℝ)) (v' : (Fin m → ℝ) → A),
      (∀ y ∈ S, ‖Φ' y - Φ y‖ < ε) → (∀ y ∈ S, ‖v' y - v y‖ < ε) →
        IsNonvanishingOn L S Φ' v' := by
  have hh : ContinuousOn (fun y => ‖Φ y‖ + ‖L y (v y)‖) S :=
    Φ.continuous.norm.continuousOn.add (hL.clm_apply hv).norm
  obtain ⟨c, hc, hle⟩ := hS.exists_forall_le' hh (a := 0) fun y hy => by
    by_cases h0 : Φ y = 0
    · have := norm_pos_iff.2 (h y hy h0)
      have := norm_nonneg (Φ y)
      linarith
    · have := norm_pos_iff.2 h0
      have := norm_nonneg (L y (v y))
      linarith
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hL
  refine ⟨c / (2 * (max C 0 + 1)), by positivity, fun Φ' v' hΦ hv' y hy h0 h1 => ?_⟩
  have hM : (0 : ℝ) < max C 0 + 1 := by positivity
  have e1 : ‖Φ y‖ < c / (2 * (max C 0 + 1)) := by simpa [h0] using hΦ y hy
  have e2 : ‖L y (v y)‖ ≤ max C 0 * ‖v' y - v y‖ := by
    have := (L y).le_opNorm (v' y - v y)
    rw [map_sub, h1, zero_sub, norm_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _))
      (norm_nonneg _))
  have e3 : max C 0 * ‖v' y - v y‖ ≤ max C 0 * (c / (2 * (max C 0 + 1))) :=
    mul_le_mul_of_nonneg_left (hv' y hy).le (le_max_right _ _)
  have e4 : (max C 0 + 1) * (c / (2 * (max C 0 + 1))) = c / 2 := by field_simp
  have := hle y hy
  linarith [add_mul (max C 0) 1 (c / (2 * (max C 0 + 1)))]

/-- Every pair is as close as wanted to one without common zeros on `S`. -/
def IsRemovable (L : (Fin m → ℝ) → A →L[ℝ] A) (S : Set (Fin m → ℝ)) : Prop :=
  ∀ (Φ : C(Fin m → ℝ, Fin N → ℝ)) (v : C(Fin m → ℝ, A)), ∀ ε > (0 : ℝ),
    ∃ (Φ' : C(Fin m → ℝ, Fin N → ℝ)) (v' : C(Fin m → ℝ, A)),
      (∀ y, ‖Φ' y - Φ y‖ < ε) ∧ (∀ y, ‖v' y - v y‖ < ε) ∧ IsNonvanishingOn L S Φ' v'

theorem isRemovable_of_isUnit (hm : m < N + r) {L : (Fin m → ℝ) → A →L[ℝ] A}
    {S : Set (Fin m → ℝ)} (hS : IsClosed S) (hL : ContinuousOn L S)
    (P : A →L[ℝ] Fin r → ℝ) (J : (Fin r → ℝ) →L[ℝ] A)
    (hu : ∀ y ∈ S, IsUnit (P ∘L L y ∘L J)) : IsRemovable (N := N) L S := by
  intro Φ v ε hε
  let M : (Fin m → ℝ) → (Fin r → ℝ) →L[ℝ] Fin r → ℝ := fun y => P ∘L L y ∘L J
  have hM : ContinuousOn M S :=
    continuousOn_const.clm_comp (hL.clm_comp continuousOn_const)
  have hinv : ContinuousOn (fun y => Ring.inverse (M y)) S := fun y hy => by
    obtain ⟨u, hu'⟩ := hu y hy
    exact ContinuousAt.comp_continuousWithinAt
      (show ContinuousAt Ring.inverse (M y) by
        rw [show M y = (u : (Fin r → ℝ) →L[ℝ] Fin r → ℝ) from hu'.symm]
        exact NormedRing.inverse_continuousAt u) (hM y hy)
  have hF : ContinuousOn (fun y => Ring.inverse (M y) (P (L y (v y)))) S :=
    hinv.clm_apply (P.continuous.comp_continuousOn (hL.clm_apply v.continuous.continuousOn))
  obtain ⟨F, hFeq⟩ := ContinuousMap.exists_restrict_eq hS ⟨_, hF.domRestrict⟩
  let H : (Fin m → ℝ) → Fin (N + r) → ℝ := fun y => Fin.append (Φ y) (F y)
  have hH : Continuous H := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [H, Function.comp_def] using (continuous_apply j).comp Φ.continuous
    · simpa [H, Function.comp_def] using (continuous_apply j).comp F.continuous
  let δ := ε / (2 * (‖J‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, hQ, hQH, -⟩ := hH.exists_contDiff_approx (n := 1) (ε := fun _ => δ / 2)
    continuous_const fun _ => half_pos hδ
  obtain ⟨c, hc, hcd⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank hQ
    (by simpa using hm)).exists_dist_lt (0 : Fin (N + r) → ℝ) (half_pos hδ)
  rw [dist_zero_left] at hcd
  have hd : ∀ y, ‖Q y - c - H y‖ < δ := fun y => by
    have h1 := hQH y
    rw [dist_eq_norm] at h1
    rw [show Q y - c - H y = (Q y - H y) - c by abel]
    linarith [norm_sub_le (Q y - H y) c]
  have hle : δ * (‖J‖ + 1) < ε := by
    simp only [δ]
    field_simp
    linarith
  let w : C(Fin m → ℝ, Fin r → ℝ) :=
    ⟨fun y j => Q y (Fin.natAdd N j) - c (Fin.natAdd N j) - F y j, continuous_pi fun j =>
      (((continuous_apply _).comp hQ.continuous).sub continuous_const).sub
        ((continuous_apply j).comp F.continuous)⟩
  have hw : ∀ y, ‖w y‖ ≤ δ := fun y => (pi_norm_le_iff_of_nonneg hδ.le).2 fun j => by
    have := (norm_le_pi_norm (Q y - c - H y) (Fin.natAdd N j)).trans (hd y).le
    simpa [H, w] using this
  refine ⟨⟨fun y j => Q y (Fin.castAdd r j) - c (Fin.castAdd r j), continuous_pi fun j =>
      ((continuous_apply _).comp hQ.continuous).sub continuous_const⟩,
    ⟨fun y => v y + J (w y), v.continuous.add (J.continuous.comp w.continuous)⟩,
    fun y => ?_, fun y => ?_, fun y hy h0 h1 => hc ⟨y, funext fun i => ?_⟩⟩
  · refine (pi_norm_lt_iff hε).2 fun j => ?_
    have := (norm_le_pi_norm (Q y - c - H y) (Fin.castAdd r j)).trans_lt (hd y)
    have h2 : δ ≤ δ * (‖J‖ + 1) := le_mul_of_one_le_right hδ.le (by simp)
    exact lt_of_lt_of_le (by simpa [H] using this) (h2.trans hle.le)
  · show ‖v y + J (w y) - v y‖ < ε
    rw [add_sub_cancel_left]
    have := (J.le_opNorm (w y)).trans (mul_le_mul_of_nonneg_left (hw y) (norm_nonneg J))
    nlinarith
  · refine Fin.addCases (fun j => sub_eq_zero.1 (congrFun h0 j)) (fun j => sub_eq_zero.1 ?_) i
    have e : F y + w y = 0 := by
      obtain ⟨u, hu'⟩ := hu y hy
      have e1 : Ring.inverse (M y) * M y = 1 := Ring.inverse_mul_cancel _ ⟨u, hu'⟩
      have e2 : F y = Ring.inverse (M y) (P (L y (v y))) :=
        congrFun (congrArg DFunLike.coe hFeq) ⟨y, hy⟩
      have e3 : P (L y (v y)) + M y (w y) = 0 := by
        show P (L y (v y)) + P (L y (J (w y))) = 0
        rw [← map_add, ← map_add]
        exact (congrArg P h1).trans (map_zero P)
      have := congrArg (fun z => (Ring.inverse (M y) : (Fin r → ℝ) →L[ℝ] Fin r → ℝ) z) e3
      simp only [map_add, map_zero, ← e2] at this
      rwa [show Ring.inverse (M y) (M y (w y)) = w y from
        DFunLike.congr_fun e1 (w y)] at this
    simpa [w] using congrFun e j

/-- Over a compact set the common zeros go away in finitely many steps. -/
theorem exists_isNonvanishingOn (hm : m < N + r) {L : (Fin m → ℝ) → A →L[ℝ] A}
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hL : ContinuousOn L K)
    (hr : ∀ y ∈ K, ∃ (P : A →L[ℝ] Fin r → ℝ) (J : (Fin r → ℝ) →L[ℝ] A),
      IsUnit (P ∘L L y ∘L J))
    (G : C(Fin m → ℝ, Fin N → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : C(Fin m → ℝ, Fin N → ℝ)) (v : C(Fin m → ℝ, A)),
      (∀ y, ‖Φ y - G y‖ < ε) ∧ IsNonvanishingOn L K Φ v := by
  obtain ⟨S, hKS, -, -, hS⟩ : ∃ S, K ⊆ S ∧ IsCompact S ∧ S ⊆ K ∧
      IsRemovable (N := N) L S := by
    refine hK.induction_on (p := fun U => ∃ S, U ⊆ S ∧ IsCompact S ∧ S ⊆ K ∧
      IsRemovable (N := N) L S) ?_ ?_ ?_ ?_
    · exact ⟨∅, subset_rfl, isCompact_empty, empty_subset K, fun Φ v δ hδ =>
        ⟨Φ, v, fun y => by simpa using hδ, fun y => by simpa using hδ, fun y hy => hy.elim⟩⟩
    · exact fun U V hUV ⟨S, hS, h⟩ => ⟨S, hUV.trans hS, h⟩
    · intro U V ⟨S, hUS, hS, hSK, hrS⟩ ⟨T, hVT, hT, hTK, hrT⟩
      refine ⟨S ∪ T, union_subset_union hUS hVT, hS.union hT, union_subset hSK hTK,
        fun Φ v δ hδ => ?_⟩
      obtain ⟨Φ₁, v₁, hΦ₁, hv₁, h₁⟩ := hrS Φ v (δ / 2) (half_pos hδ)
      obtain ⟨η, hη, hkeep⟩ :=
        exists_pos_isNonvanishingOn hS (hL.mono hSK) v₁.continuous.continuousOn h₁
      obtain ⟨Φ₂, v₂, hΦ₂, hv₂, h₂⟩ := hrT Φ₁ v₁ (min η (δ / 2)) (lt_min hη (half_pos hδ))
      refine ⟨Φ₂, v₂, fun y => ?_, fun y => ?_, fun y hy => hy.elim
        (hkeep Φ₂ v₂ (fun z _ => (hΦ₂ z).trans_le (min_le_left _ _))
          (fun z _ => (hv₂ z).trans_le (min_le_left _ _)) y) (h₂ y)⟩
      · linarith [norm_sub_le_norm_sub_add_norm_sub (Φ₂ y) (Φ₁ y) (Φ y), hΦ₁ y, hΦ₂ y,
          min_le_right η (δ / 2)]
      · linarith [norm_sub_le_norm_sub_add_norm_sub (v₂ y) (v₁ y) (v y), hv₁ y, hv₂ y,
          min_le_right η (δ / 2)]
    · intro y hy
      obtain ⟨P, J, hu⟩ := hr y hy
      have hc : ContinuousWithinAt (fun z => P ∘L L z ∘L J) K y :=
        continuousWithinAt_const.clm_comp ((hL y hy).clm_comp continuousWithinAt_const)
      obtain ⟨ρ, hρ, hρu⟩ := (Metric.nhdsWithin_basis_ball).mem_iff.1
        (hc.preimage_mem_nhdsWithin (Units.isOpen.mem_nhds hu))
      refine ⟨K ∩ closedBall y (ρ / 2), inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y (half_pos hρ))),
        K ∩ closedBall y (ρ / 2), subset_rfl, hK.inter_right isClosed_closedBall,
        inter_subset_left, isRemovable_of_isUnit hm (hK.isClosed.inter isClosed_closedBall)
          (hL.mono inter_subset_left) P J fun z hz => hρu ⟨?_, hz.1⟩⟩
      exact lt_of_le_of_lt (mem_closedBall.1 hz.2) (half_lt_self hρ)
  obtain ⟨Φ, v, hΦ, -, h⟩ := hS G 0 ε hε
  exact ⟨Φ, v, hΦ, fun y hy => h y (hKS hy)⟩

end SectionPerturbation

end Canon

end
