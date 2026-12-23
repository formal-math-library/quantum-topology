import Canon.Lemmas.TopManifold.Boundary
import Canon.Published2.OpenCollar.Basic

/-!
# Charts of a manifold with an external open collar

A chart of the manifold `M` with values in the closed half-space extends over the external open
collar: the point of the collar at distance `t` from the boundary goes to the point at distance `t`
behind the bounding hyperplane. So the manifold with its collar has charts in Euclidean space and
is a manifold without boundary.

## Main definitions

* `Published2.OpenCollar.extendChart Φ`: the chart `Φ` extended over the collar.
* `Published2.OpenCollar.chartedSpace n M`: the manifold without boundary with these charts.
-/

open Set
open scoped Manifold

noncomputable section

namespace Published2.OpenCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

private theorem symm_val_apply (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((𝓡∂ n).symm y).1 i = if i = 0 then max (y 0) 0 else y i :=
  Function.update_apply (α := Fin n) (β := ℝ) y.ofLp 0 (max (y 0) 0) i

private theorem symm_sub_smul (a : EuclideanHalfSpace n) {t : ℝ} (ht : 0 ≤ t)
    (h : t = 0 ∨ a.1 0 = 0) : (𝓡∂ n).symm (a.1 - t • EuclideanSpace.single 0 1) = a := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [symm_val_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rcases h with rfl | h
    · simpa using a.2
    · simpa [h] using ht
  · simp [hi]

private theorem symm_sub_max_smul (y : EuclideanSpace ℝ (Fin n)) :
    ((𝓡∂ n).symm y).1 - max (-y 0) 0 • EuclideanSpace.single 0 1 = y := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.sub_apply, symm_val_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rcases le_total 0 (y 0) with h | h <;> simp [h]
  · simp [hi]

variable (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n))

private theorem nonneg_and_lt_and_or {p : M × ℝ} (hp : p ∈ withOpenCollar n M)
    (h : p.1 ∈ Φ.source) : 0 ≤ p.2 ∧ p.2 < 1 ∧ (p.2 = 0 ∨ (Φ p.1).1 0 = 0) := by
  rcases hp with hp | hp
  · exact ⟨hp.ge, hp.trans_lt one_pos, Or.inl hp⟩
  · exact ⟨hp.2.1, hp.2.2, Or.inr ((TopManifold.mem_boundary_iff_of_mem_source Φ h).1 hp.1)⟩

private theorem symm_mem_withOpenCollar {y : EuclideanSpace ℝ (Fin n)} (h : -1 < y 0)
    (hy : (𝓡∂ n).symm y ∈ Φ.target) :
    (Φ.symm ((𝓡∂ n).symm y), max (-y 0) 0) ∈ withOpenCollar n M := by
  rcases le_or_gt 0 (y 0) with h0 | h0
  · exact Or.inl (max_eq_right (neg_nonpos.2 h0))
  · refine Or.inr ⟨(TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target hy)).2 ?_,
      le_max_right _ _, max_lt (by linarith) one_pos⟩
    rw [Φ.right_inv hy, symm_val_apply, if_pos rfl, max_eq_right h0.le]

/-- The chart `Φ` of a manifold with boundary **extended over the external open collar**: the point
`(x, t)`, with `x` in the domain of `Φ`, goes to `Φ x - t e₀`, where `e₀` is the first basis vector
of `ℝⁿ`. The half-space being `0 ≤ y₀`, the collar is sent to the points with `-1 < y₀ ≤ 0`.

See more: standard textbooks -/
def extendChart :
    OpenPartialHomeomorph (withOpenCollar n M) (EuclideanSpace ℝ (Fin n)) where
  toFun p := (Φ p.1.1).1 - p.1.2 • EuclideanSpace.single 0 1
  invFun y := open Classical in
    if h : (Φ.symm ((𝓡∂ n).symm y), max (-y 0) 0) ∈ withOpenCollar n M then ⟨_, h⟩
    else ⟨(Φ.symm ((𝓡∂ n).symm y), 0), Or.inl rfl⟩
  source := {p | p.1.1 ∈ Φ.source}
  target := {y | -1 < y 0 ∧ (𝓡∂ n).symm y ∈ Φ.target}
  map_source' p hp := by
    obtain ⟨h₁, h₂, h₃⟩ := nonneg_and_lt_and_or Φ p.2 hp
    refine ⟨?_, (symm_sub_smul _ h₁ h₃).symm ▸ Φ.map_source hp⟩
    have := (Φ p.1.1).2
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_pos, smul_eq_mul,
      mul_one]
    linarith
  map_target' y hy := by
    simp only [dif_pos (symm_mem_withOpenCollar Φ hy.1 hy.2)]
    exact Φ.map_target hy.2
  left_inv' p hp := by
    obtain ⟨h₁, h₂, h₃⟩ := nonneg_and_lt_and_or Φ p.2 hp
    have h : (Φ.symm ((𝓡∂ n).symm ((Φ p.1.1).1 - p.1.2 • EuclideanSpace.single 0 1)),
        max (-((Φ p.1.1).1 - p.1.2 • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) 0) 0) =
          p.1 := by
      rw [symm_sub_smul _ h₁ h₃, Φ.left_inv hp]
      refine Prod.ext rfl ?_
      have := (Φ p.1.1).2
      rcases h₃ with h₃ | h₃ <;> simp [h₃, this, h₁]
    have hm := p.2
    rw [← h] at hm
    exact (dif_pos hm).trans (Subtype.ext h)
  right_inv' y hy := by
    simp only [dif_pos (symm_mem_withOpenCollar Φ hy.1 hy.2)]
    rw [Φ.right_inv hy.2, symm_sub_max_smul]
  open_source := Φ.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (Φ.open_target.preimage (𝓡∂ n).continuous_symm)
  continuousOn_toFun := by
    refine (continuous_subtype_val.comp_continuousOn (Φ.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn fun _ h => h)).sub ?_
    exact ((continuous_snd.comp continuous_subtype_val).smul continuous_const).continuousOn
  continuousOn_invFun := by
    have h : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) =>
        (Φ.symm ((𝓡∂ n).symm y), max (-y 0) 0)) {y | -1 < y 0 ∧ (𝓡∂ n).symm y ∈ Φ.target} :=
      (Φ.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun _ h => h.2).prodMk
        ((PiLp.continuous_apply 2 _ 0).neg.max continuous_const).continuousOn
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (h.congr fun y hy => ?_)
    simp only [Function.comp_apply, dif_pos (symm_mem_withOpenCollar Φ hy.1 hy.2)]

variable (n M)

/-- A manifold `M` of dimension `n` with boundary, together with an external open collar, as a
**manifold without boundary**: it has charts with values in `ℝⁿ`, namely the charts of `M` extended
over the collar.

See more: fnop-foundations-four-manifolds p.116 -/
@[implicit_reducible]
def chartedSpace [ChartedSpace (EuclideanHalfSpace n) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (withOpenCollar n M) where
  atlas := extendChart '' atlas (EuclideanHalfSpace n) M
  chartAt p := extendChart (chartAt (EuclideanHalfSpace n) p.1.1)
  mem_chart_source p := mem_chart_source (EuclideanHalfSpace n) p.1.1
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas (EuclideanHalfSpace n) p.1.1)

end Published2.OpenCollar
