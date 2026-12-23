import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.Charts.Basic

/-!
# The points of a fold

A point of a family of tangles is a point of the fold when its vertical space does not submerse
onto the last horizontal coordinate together with the last time.  Such a point avoids the
intervals of all horizontal directions, and the points of the fold are closed in the family.

## Main definitions

* `TangleGeneral.Higher.axisDir k n`: the last horizontal direction.
* `TangleGeneral.Higher.IsFoldTangent M x`: the points of the fold.

## Main results

* `TangleGeneral.Higher.IsFoldTangent.not_isSubmersiveOnAt`: no cut before the last time is
  submersive there.
* `TangleGeneral.Higher.IsFoldTangent.notMem_interval`: they avoid the horizontal intervals.
* `TangleGeneral.Higher.isFoldTangent_of_mem_closure`: they are closed.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The last horizontal direction. -/
def axisDir (k n : ℕ) : Fin (k + (n + 1)) :=
  ⟨k + n - 1, by omega⟩

/-- The directions other than the last time come up to the axis. -/
theorem le_axisDir {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) : i ≤ axisDir k n := by
  have h : (i : ℕ) ≠ k + n := fun e ↦ hi (Fin.ext e)
  have h' := i.isLt
  exact Fin.le_def.2 (by simp [axisDir]; omega)

/-- The axis comes before the last time. -/
theorem axisDir_ne_last (hn : 0 < n) : axisDir k n ≠ Fin.last (k + n) := fun h ↦ by
  have := congrArg Fin.val h
  simp [axisDir] at this
  omega

/-- The vertical space does not submerse onto the axis direction and the last time. -/
def IsFoldTangent (M : Set (Total 0 (k + (n + 1)) l)) (x : Total 0 (k + (n + 1)) l) : Prop :=
  ∀ v ∈ verticalSpace M x, ∀ w ∈ verticalSpace M x,
    v.2 (axisDir k n) * w.2 (Fin.last (k + n)) = w.2 (axisDir k n) * v.2 (Fin.last (k + n))

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {x : Total 0 (k + (n + 1)) l}

/-- **No cut before the last time is submersive at the fold.** -/
theorem IsFoldTangent.not_isSubmersiveOnAt (h : IsFoldTangent σ.M x) (hn : 0 < n)
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) :
    ¬ IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  rintro ⟨hxS, m, F, -, hF, -, honto⟩
  have key : ∀ u : {j // i ≤ j} → ℝ, ∃ v ∈ verticalSpace σ.M x,
      ∀ j (hj : i ≤ j), v.2 j = u ⟨j, hj⟩ := fun u ↦ by
    obtain ⟨e, he, hpe⟩ := honto (u, 0) ⟨trivial, Submodule.zero_mem _⟩
    obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
    refine ⟨(e.1, e.2.1), ?_, fun j hj ↦ congrFun hp₁ ⟨j, hj⟩⟩
    show ((e.1, e.2.1, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hF hxS,
      show ((e.1, e.2.1, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) = e from
        Prod.ext rfl (Prod.ext rfl hp₂.symm)]
    exact he
  obtain ⟨v, hv, hv'⟩ := key fun j ↦ if j.1 = axisDir k n then 1 else 0
  obtain ⟨w, hw, hw'⟩ := key fun j ↦ if j.1 = Fin.last (k + n) then 1 else 0
  have hax := le_axisDir hi
  have hne := axisDir_ne_last (k := k) hn
  have hlast : i ≤ Fin.last (k + n) := Fin.le_last i
  simpa [hv' _ hax, hv' _ hlast, hw' _ hax, hw' _ hlast, hne, hne.symm] using h v hv w hw

/-- **The fold avoids the horizontal intervals.** -/
theorem IsFoldTangent.notMem_interval (h : IsFoldTangent σ.M x) (hn : 0 < n) (hx : x ∈ σ.M)
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) (c : Fin (K i + 1)) :
    ¬ ((σ.I i).a c x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b c x.2.2) := fun h' ↦
  h.not_isSubmersiveOnAt hn hi (σ.cut_submersive i c x hx h'.1 h'.2)

/-- **The fold is closed in the family.** -/
theorem isFoldTangent_of_mem_closure (hx : x ∈ σ.M)
    (hcl : ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ σ.M ∧ IsFoldTangent σ.M y) : IsFoldTangent σ.M x := by
  let V := verticalSpace σ.M x
  obtain ⟨q₀, hq₀⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hid : q₀.toContinuousLinearMap.toLinearMap.domRestrict V = LinearMap.id :=
    LinearMap.ext fun v ↦ DFunLike.congr_fun hq₀ v
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hx q₀.toContinuousLinearMap
    (hid ▸ Function.bijective_id)
  set q := q₀.toContinuousLinearMap
  have hG := σ.finrank_verticalSpace hx
  let b : Total 0 (k + (n + 1)) l → V × (Fin (l + 1) → ℝ) := fun y ↦ (q (y.1, y.2.1), y.2.2.1)
  have hb : Continuous b :=
    (q.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (continuous_subtype_val.comp continuous_snd.snd)
  -- the vertical spaces near the point
  have hrange : ∀ y ∈ σ.M, b y ∈ Metric.ball (b x) ε → dist (y.1, y.2.1) (x.1, x.2.1) < δ →
      verticalSpace σ.M y = LinearMap.range (chartVelocity g (b y)).toLinearMap :=
    fun y hy hby hd ↦ by
    have he := (hg.mem_iff y hby hd).1 hy
    have h := hg.verticalSpace_eq_range hG (a := (b y).1) (s := y.2.2) hby
    rwa [show ((g ((b y).1, y.2.2.1)).1, (g ((b y).1, y.2.2.1)).2, y.2.2) = y by
      rw [show g ((b y).1, y.2.2.1) = (y.1, y.2.1) from he.symm]] at h
  have hx' := hrange x hx (Metric.mem_ball_self hg.pos) (by simpa using hg.pos.trans_le hg.le)
  intro v hv w hw
  rw [hx'] at hv hw
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨a', rfl⟩ := hw
  let f : V × (Fin (l + 1) → ℝ) → ℝ := fun c ↦
    chartSlope g (axisDir k n) c a * chartSlope g (Fin.last (k + n)) c a' -
      chartSlope g (axisDir k n) c a' * chartSlope g (Fin.last (k + n)) c a
  have hcs : ∀ i (u : V), ContinuousAt (fun c ↦ chartSlope g i c u) (b x) := fun i u ↦
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn
      (hg.contDiffOn_chartSlope i).continuousOn).continuousAt
      (Metric.ball_mem_nhds _ hg.pos)
  have hf : ContinuousAt f (b x) := ((hcs _ _).mul (hcs _ _)).sub ((hcs _ _).mul (hcs _ _))
  refine sub_eq_zero.1 (show f (b x) = 0 from by_contra fun hne ↦ ?_)
  obtain ⟨y, ⟨⟨hby, hd⟩, hfy⟩, hy, hfold⟩ := hcl _ (inter_mem (inter_mem
    (hb.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (b x) hg.pos))
    ((continuous_fst.prodMk continuous_snd.fst).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (x.1, x.2.1) (hg.pos.trans_le hg.le))))
    (hb.continuousAt.preimage_mem_nhds (hf.eventually_ne hne)))
  have hy' := hrange y hy hby hd
  refine hfy (sub_eq_zero.2 ?_)
  exact hfold _ (hy'.symm ▸ ⟨a, rfl⟩) _ (hy'.symm ▸ ⟨a', rfl⟩)

end TangleGeneral.Higher
