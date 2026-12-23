/-
The scalar of a gauge around a closed geodesic or a point.
-/
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.Companion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.Translates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Data around the translates of a compact set

Let `C` be a compact set whose translates meet it only by powers of one element `A`. A
neighbourhood of `C` has the same property, the exponent of a power is additive, and the weighted
mean of the exponents of the translates near a point gives a smooth function that `A` moves by one.

## Main definitions

* `VolumeConjecture.Expansion.weightSum`: a weighted sum of the translates of a function.

## Main results

* `VolumeConjecture.Expansion.exists_separated_nhd`
* `VolumeConjecture.Expansion.exists_exponent`
* `VolumeConjecture.Expansion.exists_invariant_separated`
* `VolumeConjecture.Expansion.weightSum_smul`
-/

noncomputable section

open Matrix Set Filter Topology Metric
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

/-- An eigenvector of a matrix is one of each power. -/
theorem zpow_mulVec_eq {G : Type*} [Group G] (L : G →* SL(2, ℂ)) {A : G} {ξ : Fin 2 → ℂ} {a : ℂ}
    (ha : a ≠ 0) (h : (L A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ = a • ξ) (n : ℤ) :
    (L (A ^ n) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ = a ^ n • ξ := by
  have hinv : (L A⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ = a⁻¹ • ξ := by
    have e : (L A⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((L A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ) = ξ := by
      rw [← coe_mul_mulVec, ← map_mul, inv_mul_cancel, map_one]
      exact one_mulVec _
    rw [h, mulVec_smul] at e
    rw [← e, smul_smul, inv_mul_cancel₀ ha, one_smul, e]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, map_mul, coe_mul_mulVec, h, mulVec_smul, ih,
      smul_smul, zpow_add_one₀ ha, mul_comm]
  | pred k ih =>
    rw [_root_.zpow_sub_one, map_mul, coe_mul_mulVec, hinv, mulVec_smul, ih,
      smul_smul, zpow_sub_one₀ ha, mul_comm]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The exponent of a power of an element of an oriented group can be chosen additively. -/
theorem exists_exponent (hor : ∀ γ ∈ S.Γ, ∃ a, moebius a = γ) (A : S.Γ) :
    ∃ n : S.Γ → ℤ, (∀ δ ∈ Subgroup.zpowers A, A ^ n δ = δ) ∧
      ∀ δ ∈ Subgroup.zpowers A, ∀ η ∈ Subgroup.zpowers A, n (δ * η) = n δ + n η := by
  classical
  rcases eq_or_ne A 1 with rfl | hA
  · refine ⟨fun _ => 0, fun δ hδ => ?_, fun δ _ η _ => rfl⟩
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hδ
    rw [hδ, _root_.one_zpow]
  have hinj : Function.Injective fun k : ℤ => A ^ k := injective_zpow_iff_not_isOfFinOrder.2
    fun hfin => hA (Subtype.ext (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one
      (fun γ hγ => MonoidHom.mem_range.2 (hor γ hγ)) S.free A.2
      (S.Γ.subtype.isOfFinOrder hfin)))
  let n : S.Γ → ℤ := fun δ => if h : δ ∈ Subgroup.zpowers A then h.choose else 0
  have hn : ∀ δ ∈ Subgroup.zpowers A, A ^ n δ = δ := fun δ hδ => by
    simp only [n, dif_pos hδ]
    exact hδ.choose_spec
  refine ⟨n, hn, fun δ hδ η hη => hinj ?_⟩
  show A ^ n (δ * η) = A ^ (n δ + n η)
  rw [hn _ (mul_mem hδ hη), _root_.zpow_add, hn δ hδ, hn η hη]

variable {S}

/-- A compact set met only by the powers of `A` among its translates has a closed neighbourhood
with this property. -/
theorem exists_separated_nhd {C : Set UpperHalfSpace} (hC : IsCompact C) {A : S.Γ}
    (hsep : ∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A) :
    ∃ ε > 0, ∀ δ : S.Γ, ∀ q ∈ cthickening ε C, δ • q ∈ cthickening ε C →
      δ ∈ Subgroup.zpowers A := by
  obtain ⟨U, hU⟩ := exists_isUnfolding S
  have hC1 : IsCompact (cthickening 1 C) := hC.cthickening
  set P := {δ : S.Γ | δ ∉ Subgroup.zpowers A ∧
    ∃ q ∈ cthickening 1 C, δ • q ∈ cthickening 1 C}
  have hP : P.Finite := (hU.finite_of_isCompact hC1).subset fun δ hδ => hδ.2
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 ∧ ∀ δ ∈ P,
      Disjoint (cthickening r ((fun q => δ • q) '' C)) (cthickening r C) := by
    refine Filter.Eventually.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds one_pos)) ((eventually_all_finite hP).2 fun δ hδ => ?_)
    have hdis : Disjoint ((fun q => δ • q) '' C) C := by
      rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hmem
      exact hδ.1 (hsep δ q hq hmem)
    obtain ⟨r₀, hr₀, hr⟩ := hdis.exists_cthickenings
      ((hC.image δ.1.continuous)) hC.isClosed
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr'
    exact hr.mono (cthickening_mono hr'.2.le _) (cthickening_mono hr'.2.le _)
  obtain ⟨r, ⟨hr1, hr⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun δ q hq hδq => ?_⟩
  by_contra hδ
  have hmem : δ ∈ P := ⟨hδ, q, cthickening_mono hr1 _ hq, cthickening_mono hr1 _ hδq⟩
  refine disjoint_left.1 (hr δ hmem) ?_ hδq
  rw [mem_cthickening_iff] at hq ⊢
  refine le_trans (le_of_eq ?_) hq
  exact Metric.infEDist_image δ.1.isometry

/-- The translates by the powers of `A` of an open set met only by these powers among its
translates form an invariant open set with the same property. -/
theorem exists_invariant_separated {A : S.Γ} {O : Set UpperHalfSpace} (hO : IsOpen O)
    (hsep : ∀ δ : S.Γ, ∀ q ∈ O, δ • q ∈ O → δ ∈ Subgroup.zpowers A) :
    ∃ W : Set UpperHalfSpace, IsOpen W ∧ O ⊆ W ∧
      (∀ δ ∈ Subgroup.zpowers A, ∀ q ∈ W, δ • q ∈ W) ∧
      (∀ δ : S.Γ, ∀ q ∈ W, δ • q ∈ W → δ ∈ Subgroup.zpowers A) ∧
      ∀ q ∈ W, ∃ δ ∈ Subgroup.zpowers A, δ⁻¹ • q ∈ O := by
  refine ⟨⋃ δ ∈ Subgroup.zpowers A, (fun q => (δ⁻¹ : S.Γ) • q) ⁻¹' O,
    isOpen_biUnion fun δ _ => hO.preimage (δ⁻¹ : S.Γ).1.continuous, fun q hq => ?_,
    fun δ hδ q hq => ?_, fun δ q hq hδq => ?_, fun q hq => ?_⟩
  · exact mem_iUnion₂.2 ⟨1, Subgroup.one_mem _, by rwa [mem_preimage, inv_one, one_smul]⟩
  · obtain ⟨η, hη, hq⟩ := mem_iUnion₂.1 hq
    refine mem_iUnion₂.2 ⟨δ * η, mul_mem hδ hη, ?_⟩
    rwa [mem_preimage, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  · obtain ⟨δ₁, h1, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨δ₂, h2, hδq⟩ := mem_iUnion₂.1 hδq
    have h3 := hsep (δ₂⁻¹ * δ * δ₁) (δ₁⁻¹ • q) hq (by
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact hδq)
    simpa [mul_assoc] using mul_mem (mul_mem h2 h3) ((Subgroup.zpowers A).inv_mem h1)
  · obtain ⟨δ, hδ, hq⟩ := mem_iUnion₂.1 hq
    exact ⟨δ, hδ, hq⟩

/-! ### Weighted sums of translates -/

/-- A weighted sum of the translates of a function. -/
def weightSum (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (w : Γ → ℂ) (χ : ℂ × ℝ → ℝ)
    (y : ℂ × ℝ) : ℂ :=
  ∑' γ : Γ, w γ * χ (coordinateMap ((γ⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)

variable {χ : ℂ × ℝ → ℝ} {w : S.Γ → ℂ}

/-- The weighted sum of the translates at the coordinates of a point. -/
theorem weightSum_coords (p : UpperHalfSpace) :
    weightSum S.Γ w χ (coords p) = ∑' γ : S.Γ, w γ * χ (coords (γ⁻¹ • p)) := by
  refine tsum_congr fun γ => ?_
  rw [coordinateMap_coords]
  rfl

variable {C : Set UpperHalfSpace}

/-- Near every point only finitely many of the terms do not vanish. -/
theorem exists_weightSum_finset (hC : IsCompact C) (h0 : ∀ p ∉ C, χ (coords p) = 0)
    (p : UpperHalfSpace) :
    ∃ s : Finset S.Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, χ (coords (γ⁻¹ • q)) = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_inv_smul_notMem S hC p
  exact ⟨s, hs.mono fun _ hq γ hγ => h0 _ (hq γ hγ)⟩

/-- A weighted sum of the translates of a smooth function of compact support is smooth. -/
theorem contDiffAt_weightSum (hχ : ContDiff ℝ ∞ χ) (hC : IsCompact C)
    (h0 : ∀ p ∉ C, χ (coords p) = 0) {y : ℂ × ℝ} (hy : 0 < y.2) :
    ContDiffAt ℝ ∞ (weightSum S.Γ w χ) y := by
  obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
  obtain ⟨s, hs⟩ := exists_weightSum_finset (S := S) hC h0 p
  have h1 : ContDiffAt ℝ ∞ (fun y => ∑ γ ∈ s, w γ *
      (χ (coordinateMap ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) : ℂ)) (coords p) :=
    ContDiffAt.sum fun γ _ => contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (hχ.contDiffAt.comp _ ((contDiffOn_coordinateMap _).contDiffAt
        (isOpen_upperHalf.mem_nhds hy))))
  refine h1.congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← map_coords_nhds p, eventually_map]
  filter_upwards [hs] with q hq
  rw [weightSum_coords, tsum_eq_sum fun γ hγ => by rw [hq γ hγ]; simp]
  exact Finset.sum_congr rfl fun γ _ => by rw [coordinateMap_coords]; rfl

/-- The weights are shifted by the group. -/
theorem weightSum_smul (η : S.Γ) (p : UpperHalfSpace) :
    weightSum S.Γ w χ (coords (η • p)) =
      weightSum S.Γ (fun γ => w (η * γ)) χ (coords p) := by
  rw [weightSum_coords, weightSum_coords, ← (Equiv.mulLeft η).tsum_eq]
  refine tsum_congr fun γ => ?_
  simp [_root_.mul_inv_rev, mul_smul]

/-- With weights one the sum is a non-negative real, positive where a translate is. -/
theorem weightSum_one (hC : IsCompact C) (h0 : ∀ p ∉ C, χ (coords p) = 0) (hnn : ∀ y, 0 ≤ χ y)
    (p : UpperHalfSpace) :
    ∃ r : ℝ, weightSum S.Γ (fun _ => 1) χ (coords p) = r ∧
      ((∃ γ : S.Γ, χ (coords (γ • p)) ≠ 0) → 0 < r) := by
  obtain ⟨s, hs⟩ := exists_weightSum_finset (S := S) hC h0 p
  refine ⟨∑ γ ∈ s, χ (coords (γ⁻¹ • p)), ?_, ?_⟩
  · rw [weightSum_coords, Complex.ofReal_sum,
      tsum_eq_sum fun γ hγ => by rw [hs.self_of_nhds γ hγ]; simp]
    simp
  · rintro ⟨γ, hγ⟩
    refine Finset.sum_pos' (fun _ _ => hnn _) ⟨γ⁻¹, ?_, ?_⟩
    · by_contra hmem
      exact hγ (by simpa using hs.self_of_nhds _ hmem)
    · rw [inv_inv]
      exact lt_of_le_of_ne (hnn _) hγ.symm

end VolumeConjecture.Expansion
