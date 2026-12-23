import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Connected.Clopen

/-!
# Moving a point inside a connected open set of a surface

In a connected open set of interior points of a surface any point is carried to any other by a
diffeomorphism of the surface which is the identity off a compact part of that set.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Some smooth homeomorphism with injective differentials carries `x` to `y` and fixes every
point off some compact subset of `O`. -/
def IsMovedIn (I : ModelWithCorners ℝ E H) (O : Set S) (x y : S) : Prop :=
  ∃ (Φ : S ≃ₜ S) (K : Set S), IsCompact K ∧ K ⊆ O ∧ (∀ z ∉ K, Φ z = z) ∧
    ContMDiff I I ∞ Φ ∧ (∀ z, Injective (mfderiv I I Φ z)) ∧ Φ x = y

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Moves compose. -/
lemma IsMovedIn.trans {O : Set S} {x y z : S} (h : IsMovedIn I O x y) (h' : IsMovedIn I O y z) :
    IsMovedIn I O x z := by
  obtain ⟨Φ, K, hK, hKO, hΦ, hs, hd, rfl⟩ := h
  obtain ⟨Ψ, L, hL, hLO, hΨ, ht, he, rfl⟩ := h'
  refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset hKO hLO, fun w hw => ?_,
    ht.comp hs, fun w => ?_, rfl⟩
  · rw [mem_union, not_or] at hw
    show Ψ (Φ w) = w
    rw [hΦ w hw.1, hΨ w hw.2]
  · show Injective (mfderiv I I (Ψ ∘ Φ) w)
    rw [mfderiv_comp w ((ht _).mdifferentiableAt (by simp)) ((hs w).mdifferentiableAt (by simp))]
    exact (he _).comp (hd w)

variable [T2Space S]

/-- Near the origin of a plane chart in `O` any two points are moved to each other. -/
lemma IsPlaneChartAt.exists_nhd_isMovedIn
    (hE : Module.finrank ℝ E = 2) {e : ℂ → S} {v : S} (h : IsPlaneChartAt I e v) {O : Set S}
    (hO : range e ⊆ O) : ∀ᶠ y in 𝓝 v, IsMovedIn I O v y ∧ IsMovedIn I O y v := by
  let g : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ :=
      ((g.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (g.hasCompactSupport.fderiv ℝ)
  let δ : ℝ := min 1 (1 / (2 * (|C| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℂ) I e q) := fun q =>
    let f : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I e q
    ⟨h.injective_mfderiv q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) (Complex.finrank_real_complex.trans hE.symm)).1
      (h.injective_mfderiv q)⟩
  have key : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b - a‖ < δ → IsMovedIn I O (e a) (e b) := by
    intro a b ha hab
    let X : ℂ → ℂ := fun q => g q • (b - a)
    have hX : ContDiff ℝ ∞ X := g.contDiff.smul contDiff_const
    have hsmall : ∀ q, ‖fderiv ℝ X q‖₊ ≤ 1 / 2 := fun q => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
        (g.contDiffAt (n := ⊤) |>.differentiableAt (by simp)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ g q‖ * ‖b - a‖ ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) := by
            refine mul_le_mul ((hC q).trans (by linarith [le_abs_self C]))
              (hab.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
        _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
    obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, hfix⟩ := exists_isotopy_of_small hX hsmall
    have hX0 : ∀ q, q ∉ closedBall (0 : ℂ) 2 → X q = 0 := fun q hq => by
      simp [X, g.zero_of_le_dist (x := q)
        (le_of_lt (not_le.1 (show ¬dist q 0 ≤ g.rOut from hq)))]
    have hTC : ∀ t q, q ∉ closedBall (0 : ℂ) 2 → T t q = q := fun t q hq => hfix t q (hX0 q hq)
    have hUC : ∀ t q, q ∉ closedBall (0 : ℂ) 2 → U t q = q := fun t q hq => by
      conv_lhs => rw [← hTC t q hq, hUT]
    have hcpt := isCompact_closedBall (0 : ℂ) 2
    have hext : ∀ {P Q : ℝ → ℂ → ℂ} (t : ℝ) (w : S), (∀ q, P t (Q t q) = q) →
        extendById e (P t) (extendById e (Q t) w) = w := fun {P Q} t w hq => by
      by_cases hw : w ∈ range e
      · obtain ⟨q, rfl⟩ := hw
        rw [extendById_apply h.isOpenEmbedding.injective,
          extendById_apply h.isOpenEmbedding.injective, hq]
      · simp only [extendById, extend_apply' _ _ _ hw, id]
    have hTs := contMDiff_extendById h.contMDiff h.isOpenEmbedding hbij (g := T) hT hcpt hTC
    have hUs := contMDiff_extendById h.contMDiff h.isOpenEmbedding hbij (g := U) hU hcpt hUC
    have hTd : ∀ t q, Injective (fderiv ℝ (T t) q) := fun t q => by
      have hTt : Differentiable ℝ (T t) :=
        (hT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hUt : Differentiable ℝ (U t) :=
        (hU.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hid := fderiv_comp q (hUt (T t q)) (hTt q)
      rw [show U t ∘ T t = id from funext (hUT t), fderiv_id] at hid
      exact LeftInverse.injective (g := fderiv ℝ (U t) (T t q)) fun x =>
        (DFunLike.congr_fun hid x).symm
    refine ⟨⟨⟨extendById e (T 1), extendById e (U 1), fun w => hext 1 w (hUT 1),
      fun w => hext 1 w (hTU 1)⟩, (hTs.comp (contMDiff_const.prodMk contMDiff_id)).continuous,
      (hUs.comp (contMDiff_const.prodMk contMDiff_id)).continuous⟩, e '' closedBall 0 2,
      hcpt.image h.contMDiff.continuous, (image_subset_range _ _).trans hO,
      fun z hz => extendById_of_notMem h.isOpenEmbedding hTC hz,
      hTs.comp (contMDiff_const.prodMk contMDiff_id),
      injective_mfderiv_extendById h.contMDiff h.isOpenEmbedding hbij hT hcpt hTC hTd 1, ?_⟩
    show extendById e (T 1) (e a) = e b
    rw [extendById_apply h.isOpenEmbedding.injective, hT1]
    simp [X, g.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ha)]
  rw [← h.apply_zero, ← h.isOpenEmbedding.map_nhds_eq, eventually_map]
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with q hq
  rw [mem_ball_zero_iff] at hq
  exact ⟨key 0 q (by simp) (by simpa using hq),
    key q 0 (hq.le.trans (min_le_left _ _)) (by simpa using hq)⟩

/-- In a connected open set of interior points any point is moved to any other. -/
theorem exists_isMovedIn (hE : Module.finrank ℝ E = 2) {O : Set S} (hO : IsOpen O)
    (hc : IsPreconnected O) (hint : ∀ x ∈ O, I.IsInteriorPoint x) {x y : S} (hx : x ∈ O)
    (hy : y ∈ O) : IsMovedIn I O x y := by
  refine hc.induction₂' (IsMovedIn I O) (fun z hz => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') hx hy
  obtain ⟨e, he, hsub⟩ := exists_isPlaneChartAt hE I z (hint z hz) (hO.mem_nhds hz)
  exact nhdsWithin_le_nhds (he.exists_nhd_isMovedIn hE hsub)

end Canon.Skein

end
