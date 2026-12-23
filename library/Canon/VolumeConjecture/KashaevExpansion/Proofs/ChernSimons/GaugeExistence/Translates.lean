/-
Sums of the translates of a vector field of the half-space.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ExactDensity

/-!
# Sums of translates

For a group of isometries lifted to `SL(2, ℂ)` the sum of the translates of a vector field is
smooth and equivariant as soon as near every point only finitely many translates occur.  A bump
of small support is the only one of its translates near its centre.

## Main definitions

* `VolumeConjecture.Expansion.vectorTranslateSum`

## Main results

* `VolumeConjecture.Expansion.contDiffAt_vectorTranslateSum`
* `VolumeConjecture.Expansion.vectorTranslateSum_smul`
* `VolumeConjecture.Expansion.exists_smallBump`
-/

noncomputable section

open Matrix Set Filter Topology Metric
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The sum of the translates of a vector field. -/
def vectorTranslateSum (L : Γ →* SL(2, ℂ)) (m : ℂ × ℝ → Fin 2 → ℂ) (y : ℂ × ℝ) : Fin 2 → ℂ :=
  ∑' γ : Γ, (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
    m (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)

/-- The sum of the translates at a point of the half-space. -/
theorem vectorTranslateSum_coords (L : Γ →* SL(2, ℂ)) (m : ℂ × ℝ → Fin 2 → ℂ) (p : UpperHalfSpace) :
    vectorTranslateSum L m (coords p) =
      ∑' γ : Γ, (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ m (coords (γ⁻¹ • p)) := by
  refine tsum_congr fun γ => ?_
  rw [coordinateMap_coords]
  rfl

/-- Near every point only finitely many translates of the field occur. -/
def HasFiniteTranslates (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (m : ℂ × ℝ → Fin 2 → ℂ) : Prop :=
  ∀ p : UpperHalfSpace, ∃ s : Finset Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, m (coords (γ⁻¹ • q)) = 0

variable {L : Γ →* SL(2, ℂ)} {m : ℂ × ℝ → Fin 2 → ℂ}

/-- A locally finite sum of translates of a smooth field is smooth. -/
theorem contDiffAt_vectorTranslateSum (hm : ContDiffOn ℝ ∞ m {y | 0 < y.2})
    (hfin : HasFiniteTranslates Γ m) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ ∞ (vectorTranslateSum L m) y := by
  obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
  obtain ⟨s, hs⟩ := hfin p
  have h1 : ContDiffAt ℝ ∞ (fun y => ∑ γ ∈ s, (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      m (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) (coords p) := by
    refine ContDiffAt.sum fun γ _ => contDiffAt_pi.2 fun i => ?_
    have hco : ContDiffAt ℝ ∞ (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace))
        (coords p) :=
      (contDiffOn_coordinateMap _).contDiffAt (isOpen_upperHalf.mem_nhds hy)
    have hm' : ContDiffAt ℝ ∞ m (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (coords p)) :=
      hm.contDiffAt (isOpen_upperHalf.mem_nhds
        (SpineCalculus.InfinitesimalRigidity.coordinateMap_pos _ hy))
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => contDiffAt_const.mul
      (contDiffAt_pi.1 (hm'.comp (coords p) hco) j)
  refine h1.congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← map_coords_nhds p, eventually_map]
  filter_upwards [hs] with q hq
  rw [vectorTranslateSum_coords, tsum_eq_sum fun γ hγ => by rw [hq γ hγ, mulVec_zero]]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [coordinateMap_coords]
  rfl

/-- The sum of the translates is equivariant. -/
theorem vectorTranslateSum_smul (hfin : HasFiniteTranslates Γ m) (δ : Γ) (p : UpperHalfSpace) :
    vectorTranslateSum L m (coords (δ • p)) =
      (L δ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ vectorTranslateSum L m (coords p) := by
  obtain ⟨s, hs⟩ := hfin p
  rw [vectorTranslateSum_coords, vectorTranslateSum_coords, ← (Equiv.mulLeft δ).tsum_eq]
  have hsum : Summable fun γ : Γ => (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ m (coords (γ⁻¹ • p)) :=
    summable_of_ne_finset_zero (s := s) fun γ hγ => by rw [hs.self_of_nhds γ hγ, mulVec_zero]
  have hmap := (Matrix.toLin' (L δ : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap.map_tsum hsum
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at hmap
  rw [hmap]
  refine tsum_congr fun γ => ?_
  show (L (δ * γ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ m (coords ((δ * γ)⁻¹ • δ • p)) = _
  rw [map_mul, _root_.mul_inv_rev, mul_smul, inv_smul_smul, mulVec_mulVec]
  rfl

/-- Near every point only finitely many translates meet a compact set. -/
theorem exists_finset_eventually_inv_smul_notMem {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) {C : Set UpperHalfSpace} (hC : IsCompact C) (p : UpperHalfSpace) :
    ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, γ⁻¹ • q ∉ C := by
  obtain ⟨F, hF⟩ := SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S
  obtain ⟨s, hs⟩ := exists_finset_eventually_notMem hF hC p
  exact ⟨s.map (Equiv.inv S.Γ).toEmbedding, hs.mono fun q hq γ hγ => hq γ⁻¹ fun hmem =>
    hγ (Finset.mem_map.2 ⟨γ⁻¹, hmem, inv_inv γ⟩)⟩

/-- A field supported in a compact set has finitely many translates near every point. -/
theorem hasFiniteTranslates_of_isCompact {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) {m : ℂ × ℝ → Fin 2 → ℂ} {C : Set UpperHalfSpace} (hC : IsCompact C)
    (h0 : ∀ p, p ∉ C → m (coords p) = 0) : HasFiniteTranslates S.Γ m := fun p =>
  let ⟨s, hs⟩ := exists_finset_eventually_inv_smul_notMem S hC p
  ⟨s, hs.mono fun _ hq γ hγ => h0 _ (hq γ hγ)⟩

/-- A smooth non-negative bump around a point that vanishes off a compact set which its translates
by the group do not meet. -/
theorem exists_smallBump {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (p : UpperHalfSpace) :
    ∃ (φ : ℂ × ℝ → ℝ) (C : Set UpperHalfSpace), ContDiff ℝ ∞ φ ∧ IsCompact C ∧
      φ (coords p) ≠ 0 ∧ (∀ q, q ∉ C → φ (coords q) = 0) ∧
      (∀ y, φ y ≠ 0 → 0 < y.2) ∧ ∀ γ : S.Γ, γ ≠ 1 → ∀ q ∈ C, γ • q ∉ C := by
  obtain ⟨F, hF⟩ := SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S
  set P := {γ : S.Γ | γ ≠ 1 ∧ ∃ q ∈ closedBall p 1, γ • q ∈ closedBall p 1}
  have hP : P.Finite := (hF.finite_of_isCompact (isCompact_closedBall p 1)).subset
    fun γ hγ => hγ.2
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 ∧ ∀ γ ∈ P, 2 * r < dist (γ • p) p := by
    refine Filter.Eventually.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds one_pos)) ((eventually_all_finite hP).2 fun γ hγ => ?_)
    have hne : γ • p ≠ p := fun h => hγ.1 (Subtype.ext (S.free γ γ.2 p h))
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const
      (dist_pos.2 hne)
  obtain ⟨r, ⟨hr1, hr⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1
    (isOpenEmbedding_coords.isOpenMap _ isOpen_ball) (coords p)
      (mem_image_of_mem _ (mem_ball_self (show 0 < r from hr0)))
  let b : ContDiffBump (coords p) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsub : ∀ y, b y ≠ 0 → y ∈ coords '' ball p r := fun y hy => hεB (by
    have h : y ∈ Function.support b := hy
    rw [b.support_eq, mem_ball] at h
    exact mem_ball.2 (h.trans (half_lt_self hε)))
  refine ⟨b, closedBall p r, b.contDiff, isCompact_closedBall p r, ?_, fun q hq => ?_,
    fun y hy => ?_, fun γ hγ q hq hγq => ?_⟩
  · rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  · by_contra h
    obtain ⟨q', hq', he⟩ := hsub _ h
    exact hq (ball_subset_closedBall (coords_injective he ▸ hq'))
  · obtain ⟨q, -, rfl⟩ := hsub y hy
    exact q.t_pos
  · have hmem : γ ∈ P :=
      ⟨hγ, q, closedBall_subset_closedBall hr1 hq, closedBall_subset_closedBall hr1 hγq⟩
    have h1 : dist (γ • p) (γ • q) = dist p q := γ.1.dist_eq p q
    have := dist_triangle (γ • p) (γ • q) p
    rw [h1] at this
    linarith [hr γ hmem, mem_closedBall'.1 hq, mem_closedBall.1 hγq]

end VolumeConjecture.Expansion
