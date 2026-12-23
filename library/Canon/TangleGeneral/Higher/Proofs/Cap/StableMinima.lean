import Canon.TangleGeneral.Higher.Proofs.Cap.MemberPoints
import Canon.TangleGeneral.Higher.Proofs.StepLocal.ChartData
import Canon.TangleGeneral.Higher.Proofs.StepLocal.Nondegenerate
import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel

/-!
# The horizontal points of the first step are stable minima

The allowed critical data of the first step of the filtration by the index are those of Morse
points of index zero, so in every chart of a member the Hessian of the height at a horizontal
point is positive.  Hence in continuous families of marked members of this step the horizontal
points are strict minima which move continuously, and the model has stable extrema.

## Main results

* `TangleGeneral.Higher.pos_hessian_of_step_one`: positive Hessians.
* `TangleGeneral.Higher.isExtremumIn_one_of_step_one`: horizontal points are minima.
* `TangleGeneral.Higher.hasStableExtrema_step_one`: stable extrema.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism CobordismGeneral HigherBord
open TangleGeneral.Continuous (Plane markedCutModel isFamily_markedCutModel_iff)
open TangleGeneral.Generation (IsHorizontalIn IsExtremumIn timeHeight)
open TangleGeneral.Excision (CutModel)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A critical point allowed in the first step has a positive Hessian in every chart. -/
theorem pos_hessian_of_step_one {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {w : Mark k n}
    {c : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hd : (filtrationCondition k n 1).Good U ((0 : ℕ → ℝ), c 0) w) (hc : ContDiffAt ℝ ∞ c 0)
    (hci : Function.Injective (fderiv ℝ c 0)) (hmem : ∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ U)
    (hcrit : fderiv ℝ (fun ξ ↦ c ξ (Fin.natAdd k (Fin.last n))) 0 = 0) {u : Fin (n + 1) → ℝ}
    (hu : u ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.natAdd k (Fin.last n))) 0 u u := by
  obtain ⟨B, J, -, hQ, hH⟩ := exists_data_of_chart hd hc hci hmem hcrit
  rcases (CriticalData.isInFiltration_succ J).1 hQ with ⟨i, hi, hM⟩ | ⟨i, hi, -⟩
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    obtain ⟨_, P, hP, hpos, -⟩ := hM
    have hP0 : P = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 hP.finrank_range)
    obtain ⟨v, rfl⟩ := B.surjective u
    rw [← hH]
    exact hpos v (by simp [hP0]) fun h ↦ hu (by simp [h])
  · exact absurd hi (Nat.not_lt_zero i)

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {P : Type} [TopologicalSpace P]

/-- **Stable minima**: near a horizontal point of a family of marked members of the first step
each member has one horizontal point, a strict minimum there which tends to the point. -/
theorem eventually_minimum_of_step_one
    {v : P → (markedCutModel (filtrationCondition k n 1) π).Member K}
    (hv : (markedCutModel (filtrationCondition k n 1) π).IsFamily v) {x : P}
    {e : Canon.Bordism.Ambient (k + n + 1)}
    (he : IsHorizontalIn (k := k + n) ((markedCutModel (filtrationCondition k n 1) π).base (v x))
        e) :
    ∃ U ∈ 𝓝 e,
      (∀ᶠ q in 𝓝 x, ∃ c ∈ U,
        IsHorizontalIn (k := k + n) ((markedCutModel (filtrationCondition k n 1) π).base (v q)) c ∧
        ∀ y ∈ U, y ∈ ((markedCutModel (filtrationCondition k n 1) π).base (v q)).part 0 → y ≠ c →
          ¬ IsHorizontalIn (k := k + n)
            ((markedCutModel (filtrationCondition k n 1) π).base (v q)) y ∧
            timeHeight (k := k + n) c < timeHeight (k := k + n) y) ∧
      ∀ V ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∃ c ∈ V,
        IsHorizontalIn (k := k + n)
          ((markedCutModel (filtrationCondition k n 1) π).base (v q)) c := by
  have h0 : ∀ s, ∀ e ∈ ((markedCutModel (filtrationCondition k n 1) π).base (v s)).part 0,
      e.1 = 0 := fun s e he ↦
    hv.1.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  refine eventually_existsUnique_minimum (k := k + n) (n := n + 1)
    ((markedCutModel (filtrationCondition k n 1) π).isMemberFamily hv) h0 he fun c hc hc0 hci hcm
        hcrit u hu ↦ ?_
  obtain ⟨z, -, hz⟩ :=
    (isFamily_markedCutModel_iff.1 hv).exists_good (e := e) (mem_iUnion.2 ⟨0, he.1⟩)
  have he0 : e = ((0 : ℕ → ℝ), c 0) := Prod.ext (h0 x e he.1) hc0.symm
  have hi : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := Fin.ext rfl
  rw [← hi] at hcrit ⊢
  exact pos_hessian_of_step_one (he0 ▸ hz) hc hci
    (hcm.mono fun ξ hξ ↦ mem_iUnion.2 ⟨0, hξ⟩) hcrit hu

/-- **The horizontal points of the first step are minima.** -/
theorem isExtremumIn_one_of_step_one
    {v : P → (markedCutModel (filtrationCondition k n 1) π).Member K}
    (hv : (markedCutModel (filtrationCondition k n 1) π).IsFamily v) {x : P}
    {e : Canon.Bordism.Ambient (k + n + 1)}
    (he : IsHorizontalIn (k := k + n) ((markedCutModel (filtrationCondition k n 1) π).base (v x))
        e) :
    IsExtremumIn (k := k + n) 1 ((markedCutModel (filtrationCondition k n 1) π).base (v x)) e := by
  refine ⟨he, ?_⟩
  obtain ⟨U, hU, hev, -⟩ := eventually_minimum_of_step_one hv he
  obtain ⟨c, -, -, hmin⟩ := hev.self_of_nhds
  have hec : e = c := by_contra fun h ↦ (hmin e (mem_of_mem_nhds hU) he.1 h).1 he
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hym
  rcases eq_or_ne y c with rfl | hne
  · rw [hec]
  · rw [hec, one_mul, one_mul]
    exact (hmin y hy hym hne).2.le

/-- **The marked members of the first step have stable extrema.** -/
theorem hasStableExtrema_step_one (π : C(X, Plane k (n + 1))) :
    (markedCutModel (filtrationCondition k n 1) π :
      CutModel (n + 1) (k + n + 1)).HasStableExtrema := by
  intro K P _ v hv x e he
  obtain ⟨U, hU, hev, hV⟩ := eventually_minimum_of_step_one hv he
  exact ⟨1, Or.inl rfl, U, hU, hev.mono fun q ⟨c, hc, hh, hlt⟩ ↦
    ⟨c, hc, hh, fun y hy hym hne ↦ ⟨(hlt y hy hym hne).1, by
      rw [one_mul, one_mul]
      exact (hlt y hy hym hne).2⟩⟩, hV⟩

end TangleGeneral.Higher
