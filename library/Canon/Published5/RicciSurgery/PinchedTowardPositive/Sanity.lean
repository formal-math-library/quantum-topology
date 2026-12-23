/-
Tests of curvature pinched toward positive.
-/
import Canon.Lemmas.Published5.BergerMetric
import Canon.Lemmas.Published5.HamiltonIvey
import Canon.Published5.RicciSurgery.PinchedTowardPositive
import Canon.Published5.RicciSurgery.SectionalCurvatures.Sanity

/-!
# Tests for `Published5.RicciSurgery.IsPinchedTowardPositive`
-/

namespace Published5.RicciSurgery.IsPinchedTowardPositive

open scoped Manifold ContDiff
open Real Riemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {s t : ℝ}

/-- A metric without negative sectional curvatures is pinched toward positive at all times. -/
theorem of_nonneg (ht : 0 ≤ t) (h : ∀ x, ∀ κ ∈ sectionalCurvatures g x, 0 ≤ κ) :
    IsPinchedTowardPositive t g where
  le_scalarCurvature x := by
    have h1 := sectionalCurvatures.mul_le_scalarCurvature (h x)
    have h2 : -6 / (4 * t + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    linarith
  le_of_isLeast x X hX hl := absurd (h x _ hl.1) (by linarith)

/-- At the time `0` it is enough that the sectional curvatures are at least `-1`. -/
theorem of_neg_one_le (h : ∀ x, ∀ κ ∈ sectionalCurvatures g x, -1 ≤ κ) :
    IsPinchedTowardPositive 0 g where
  le_scalarCurvature x := by
    have := sectionalCurvatures.mul_le_scalarCurvature (h x)
    norm_num at this ⊢
    exact this
  le_of_isLeast x X hX hl := by
    have h1 := sectionalCurvatures.mul_le_scalarCurvature hl.2
    have h2 : log X ≤ 0 := log_nonpos hX.le (neg_le_neg_iff.1 (h x _ hl.1))
    norm_num at h1 ⊢
    nlinarith

/-- The condition becomes stronger with time. -/
theorem anti (h : IsPinchedTowardPositive t g) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsPinchedTowardPositive s g where
  le_scalarCurvature x := by
    refine le_trans ?_ (h.le_scalarCurvature x)
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  le_of_isLeast x X hX hl := by
    refine le_trans ?_ (h.le_of_isLeast x X hX hl)
    gcongr

/-- A metric of constant curvature `-X < 0` is pinched toward positive at the time `t` if and only
if `X ≤ 1 / (4 t + 1)`. -/
theorem iff_of_hasConstantCurvature [Nonempty M] {X : ℝ} (hX : 0 < X)
    (h : HasConstantCurvature g (-X)) (ht : 0 ≤ t) :
    IsPinchedTowardPositive t g ↔ X ≤ 1 / (4 * t + 1) := by
  have hR (x : M) : scalarCurvature g x = -6 * X := by
    rw [scalarCurvature.of_hasConstantCurvature h]
    norm_num
  have h1 : 0 < 4 * t + 1 := by linarith
  constructor
  · intro hp
    obtain ⟨x⟩ := ‹Nonempty M›
    have := hp.le_scalarCurvature x
    rw [hR, div_le_iff₀ h1] at this
    rw [le_div_iff₀ h1]
    linarith
  · intro hX'
    rw [le_div_iff₀ h1] at hX'
    refine ⟨fun x => ?_, fun x Y hY hl => ?_⟩
    · rw [hR, div_le_iff₀ h1]
      linarith
    · rw [sectionalCurvatures.of_hasConstantCurvature (by norm_num) h] at hl
      obtain rfl : Y = X := neg_injective hl.1
      have h2 : log Y + log (1 + t) ≤ 0 := by
        rw [← log_mul hY.ne' (by linarith)]
        exact log_nonpos (by positivity) (by nlinarith)
      rw [hR]
      nlinarith

/-- A metric that is pinched toward positive at all times has no negative sectional curvature. -/
theorem nonneg_of_forall (h : ∀ t, 0 ≤ t → IsPinchedTowardPositive t g) (x : M) :
    ∀ κ ∈ sectionalCurvatures g x, 0 ≤ κ := by
  obtain ⟨ν, hν⟩ := (sectionalCurvatures.isCompact g x).exists_isLeast
    (sectionalCurvatures.nonempty (by norm_num) g x)
  refine fun κ hκ => le_trans (not_lt.1 fun hν0 => ?_) (hν.2 hκ)
  obtain ⟨X, rfl⟩ : ∃ X, ν = -X := ⟨-ν, (neg_neg ν).symm⟩
  have hX : 0 < X := neg_lt_zero.1 hν0
  set R := scalarCurvature g x
  -- at a late time the bound is violated
  have h1 := (h (exp (|R| / (2 * X) + 4 + |log X|) - 1)
    (sub_nonneg.2 (one_le_exp (by positivity)))).le_of_isLeast
    x X hX hν
  rw [add_sub_cancel, log_exp] at h1
  have h2 : 2 * X * (log X + (|R| / (2 * X) + 4 + |log X|) - 3) =
      2 * (X * (log X + |log X|)) + |R| + 2 * X := by
    field_simp
    ring
  have h3 : 0 ≤ X * (log X + |log X|) := mul_nonneg hX.le (by linarith [neg_abs_le (log X)])
  linarith [le_abs_self R]

/-- A metric of scalar curvature `1 / 2` that has the sectional curvatures `-5 / 4`, `3 / 4` and
`3 / 4` in three orthogonal planes, as a sphere with long Hopf fibres has: it is pinched toward
positive at the time `t` if and only if `5 (1 + t) ≤ 4 exp (16 / 5)`. -/
theorem exists_iff_le_exp : ∃ g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)),
    (∀ x, scalarCurvature g x = 1 / 2 ∧ IsLeast (sectionalCurvatures g x) (-(5 / 4))) ∧
      ∀ t, 0 ≤ t → (IsPinchedTowardPositive t g ↔ 5 * (1 + t) ≤ 4 * exp (16 / 5)) := by
  obtain ⟨g, hg⟩ := exists_metric_berger (k := 3) (by norm_num)
  have h1 (x : EuclideanSpace ℝ (Fin 3)) :
      scalarCurvature g x = 1 / 2 ∧ IsLeast (sectionalCurvatures g x) (-(5 / 4)) := by
    refine ⟨(scalarCurvature.eq_scal g x).trans ((hg x).1.trans (by norm_num)), ?_⟩
    have := (hg x).2
    norm_num at this ⊢
    exact this
  refine ⟨g, h1, fun t ht => ?_⟩
  have h2 : 2 * (5 / 4) * (log (5 / 4) + log (1 + t) - 3) ≤ 1 / 2 ↔
      5 * (1 + t) ≤ 4 * exp (16 / 5) := by
    have ht1 : 0 < 1 + t := by linarith
    rw [← log_mul (by norm_num) ht1.ne', show 5 * (1 + t) ≤ 4 * exp (16 / 5) ↔
      5 / 4 * (1 + t) ≤ exp (16 / 5) by constructor <;> intro h <;> linarith,
      ← log_le_iff_le_exp (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← h2]
  constructor
  · intro h
    exact ((h.le_of_isLeast 0 (5 / 4) (by norm_num) (h1 0).2)).trans_eq (h1 0).1
  · refine fun h => ⟨fun x => ?_, fun x X hX hl => ?_⟩
    · rw [(h1 x).1]
      exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)).trans (by norm_num)
    · obtain rfl : X = 5 / 4 := neg_injective (hl.unique (h1 x).2)
      exact h.trans_eq (h1 x).1.symm

/-- **The theorem of Hamilton and Ivey:** a Ricci flow on a closed three-manifold is pinched toward
positive if its sectional curvatures are at least `-1` at the time `0`. -/
theorem of_isRicciFlowOn [CompactSpace M] {g : ℝ → RiemannianMetric 3 M} {T : ℝ}
    (hg : IsRicciFlowOn g (Set.Icc 0 T)) (h0 : ∀ x, ∀ κ ∈ sectionalCurvatures (g 0) x, -1 ≤ κ)
    (ht : t ∈ Set.Icc 0 T) : IsPinchedTowardPositive t (g t) :=
  isPinchedTowardPositive hg h0 ht

end Published5.RicciSurgery.IsPinchedTowardPositive
