import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Smoothing.Proofs.FramedCondition

/-!
# The conditions of the minima and of the extrema on marked members

Framed height for the covector `0` says that every horizontal point is a minimum, and framed
height for a covector and for its opposite that every horizontal point is a minimum or a maximum
at which the covector does not vanish on the velocity.  So these are two open conditions on marked
points, kept by affine changes of time.

## Main definitions

* `TangleGeneral.Continuous.minimaCondition k`, `extremaCondition k`.

## Main results

* `TangleGeneral.Continuous.isOpenCondition_minimaCondition`,
  `isOpenCondition_extremaCondition`.
* `TangleGeneral.Continuous.minimaCondition_good_le`: minima are extrema.
* `TangleGeneral.Generation.isFramedAt_zero_iff`, `isFramedAt_and_neg_iff`: on smooth families
  these are the conditions of `minimumPoint` and `extremumPoint`.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {c : ℝ → Fin (k + 1) → ℝ} {w : Fin (k + 1) → ℝ}

/-- For the covector `0` the framed data are those which are not critical or are minima. -/
theorem heightData_zero_mem_iff :
    heightData c 0 ∈ framedHeightData ↔ heightDeriv c 1 ≠ 0 ∨ 0 < heightDeriv c 2 := by
  simp [heightData, framedHeightData]

/-- For a covector and its opposite the framed data are those which are not critical, are minima,
or are maxima at which the covector does not vanish on the velocity. -/
theorem heightData_and_neg_mem_iff :
    heightData c w ∈ framedHeightData ∧ heightData c (-w) ∈ framedHeightData ↔
      heightDeriv c 1 ≠ 0 ∨ 0 < heightDeriv c 2 ∨ heightDeriv c 2 < 0 ∧ w ⬝ᵥ deriv c 0 ≠ 0 := by
  simp only [heightData, framedHeightData, mem_ofPred_eq, neg_dotProduct, neg_ne_zero, mul_neg,
    Left.neg_pos_iff]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rcases h' with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact absurd h' h.not_gt
  · rcases h with h | h | h
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inl h), Or.inr (Or.inl h)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inl h))⟩

/-- **On a smooth family** framed height for `0` is the condition of the minima. -/
theorem isFramedAt_zero_iff (σ : PBordSimplex 0 1 (k + 1) kk l) {x : Total 0 (k + 1) l}
    (hx : x ∈ σ.M) :
    IsFramedAt {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1 0 ↔
      (IsHorizontal σ.M x → IsMinimum σ.M x) := by
  rw [isFramedAt_iff_framedPoint σ hx]
  refine imp_congr_right fun _ ↦ ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with h | ⟨-, c, -, -, h⟩ | ⟨-, c, -, -, h⟩
  · exact h
  · exact absurd (zero_dotProduct _) h
  · rw [zero_dotProduct, mul_zero] at h
    exact absurd h (lt_irrefl 0)

/-- **On a smooth family** framed height for a covector and its opposite is the condition of the
extrema. -/
theorem isFramedAt_and_neg_iff (σ : PBordSimplex 0 1 (k + 1) kk l) {x : Total 0 (k + 1) l}
    (hx : x ∈ σ.M) :
    IsFramedAt {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1 w ∧
      IsFramedAt {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1 (-w) ↔
      (IsHorizontal σ.M x → extremumPoint σ.M x w) := by
  obtain ⟨c, hc, -⟩ := exists_isCurveAt_factor σ hx
  refine ⟨fun ⟨h, h'⟩ hh ↦ ?_, fun h ↦ ?_⟩
  · rcases heightData_and_neg_mem_iff.1 ⟨h c hc.1 hc.2 hc.3 hc.4, h' c hc.1 hc.2 hc.3 hc.4⟩
      with h | h | h
    · exact absurd ((isHorizontal_iff_heightDeriv_one σ hx hc).1 hh) h
    · exact Or.inl ⟨hh, c, hc, h⟩
    · exact Or.inr ⟨hh, c, hc, h⟩
  · rw [isFramedAt_iff_framedPoint σ hx, isFramedAt_iff_framedPoint σ hx]
    refine ⟨fun hh ↦ (h hh).imp_right Or.inl, fun hh ↦ (h hh).imp_right fun h ↦ Or.inl ?_⟩
    exact ⟨h.1, h.2.imp fun _ hc ↦ ⟨hc.1, hc.2.1, by simpa [neg_dotProduct] using hc.2.2⟩⟩

end TangleGeneral.Generation

namespace TangleGeneral.Continuous

variable {k : ℕ}

/-- **The condition of the minima:** framed height for the covector `0`. -/
def minimaCondition (k : ℕ) : MarkCondition k 1 (Fin (k + 1) → ℝ) where
  Good U e _ := (framedCondition k).Good U e 0
  scale := (framedCondition k).scale
  good_congr := (framedCondition k).good_congr
  scale_one := (framedCondition k).scale_one
  continuous_scale := (framedCondition k).continuous_scale
  good_affine a b ha h := by
    have := (framedCondition k).good_affine a b ha h
    rwa [show (framedCondition k).scale a 0 = 0 from
      funext fun i ↦ zero_div (a i)] at this

/-- **The condition of the extrema:** framed height for the covector and for its opposite. -/
def extremaCondition (k : ℕ) : MarkCondition k 1 (Fin (k + 1) → ℝ) where
  Good U e w := (framedCondition k).Good U e w ∧ (framedCondition k).Good U e (-w)
  scale := (framedCondition k).scale
  good_congr hU h :=
    ⟨(framedCondition k).good_congr hU h.1, (framedCondition k).good_congr hU h.2⟩
  scale_one := (framedCondition k).scale_one
  continuous_scale := (framedCondition k).continuous_scale
  good_affine {U e v} a b ha h := by
    have h₂ := (framedCondition k).good_affine a b ha h.2
    rw [show (framedCondition k).scale a (-v) = -(framedCondition k).scale a v from
      funext fun i ↦ neg_div (a i) (v i)] at h₂
    exact ⟨(framedCondition k).good_affine a b ha h.1, h₂⟩

/-- The condition of the minima is open. -/
theorem isOpenCondition_minimaCondition (k : ℕ) : (minimaCondition k).IsOpenCondition :=
  fun P _ S hS _ _ ↦ isOpen_setOf_framedCondition P S hS (fun _ ↦ 0) continuous_const

/-- The condition of the extrema is open. -/
theorem isOpenCondition_extremaCondition (k : ℕ) : (extremaCondition k).IsOpenCondition :=
  fun P _ S hS u hu ↦ (isOpen_setOf_framedCondition P S hS u hu).inter
    (isOpen_setOf_framedCondition P S hS (fun p ↦ -u p) hu.neg)

/-- Minima are extrema for every covector. -/
theorem minimaCondition_good_le {U : Set (Canon.Bordism.Ambient (k + 1))}
    {e : Canon.Bordism.Ambient (k + 1)} {w : Fin (k + 1) → ℝ}
    (h : (minimaCondition k).Good U e w) : (extremaCondition k).Good U e w := by
  refine ⟨fun c hc h0 hd hA ↦ ?_, fun c hc h0 hd hA ↦ ?_⟩ <;>
    exact (Generation.heightData_zero_mem_iff.1 (h c hc h0 hd hA)).imp_right Or.inl

end TangleGeneral.Continuous
