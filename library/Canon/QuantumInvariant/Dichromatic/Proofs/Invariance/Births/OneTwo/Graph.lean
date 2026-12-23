/-
The old level in the chart of a birth as a graph over space.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Exchange
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The old level in the chart

The level of `birthFlat` is a graph over the last three coordinates.  In the chart of a birth the
part over the ball of radius one hundred is an embedded copy of space in every copy of the level.

## Main definitions

* `HandleCalculus.flatCoord`, `HandleCalculus.flatPoint`: the coordinates and the graph.

## Main results

* `HandleCalculus.exists_flat_embedding`
-/

noncomputable section

open Set Filter Real Function Metric
open Kirby Kirby.Straightening
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The space over which the old level is a graph. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The last three coordinates. -/
def flatCoord (q : E4) : E3 := !₂[q 1, q 2, q 3]

/-- The first coordinate of the old level. -/
def flatRoot (y Q : ℝ) : ℝ := Classical.epsilon fun x => sheet ⟨x, y⟩ = Q

/-- The point of the old level over a point of space. -/
def flatPoint (x : E3) : E4 :=
  Straightening.join ⟨flatRoot (x 0) (x 1 ^ 2 + x 2 ^ 2), x 0⟩ ⟨x 1, x 2⟩

/-- The first coordinate solves the equation of the level. -/
theorem sheet_flatRoot (y Q : ℝ) : sheet ⟨flatRoot y Q, y⟩ = Q :=
  Classical.epsilon_spec (p := fun x => sheet ⟨x, y⟩ = Q) (exists_sheet_eq y Q)

/-- The first coordinate is the only solution. -/
theorem eq_flatRoot {x y Q : ℝ} (h : sheet ⟨x, y⟩ = Q) : x = flatRoot y Q :=
  (sheet_strictAnti y).injective (h.trans (sheet_flatRoot y Q).symm)

/-- The first coordinate is smooth. -/
theorem contDiff_flatRoot : ContDiff ℝ ∞ fun v : ℝ × ℝ => flatRoot v.1 v.2 := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hG : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ =>
      v.1.1 ^ 2 - v.2 ^ 3 / 3 - v.2 - v.1.2 :=
    ((((contDiff_fst.comp contDiff_fst).pow 2).sub ((contDiff_snd.pow 3).div_const 3)).sub
      contDiff_snd).sub (contDiff_snd.comp contDiff_fst)
  have hd : HasDerivAt (fun r : ℝ => z.1 ^ 2 - r ^ 3 / 3 - r - z.2)
      (-(flatRoot z.1 z.2 ^ 2 + 1)) (flatRoot z.1 z.2) :=
    (hasDerivAt_sheet (flatRoot z.1 z.2) z.1).sub_const z.2
  refine contDiffAt_of_solution hG hd (by nlinarith [sq_nonneg (flatRoot z.1 z.2)])
    (sub_eq_zero.2 (sheet_flatRoot z.1 z.2)) (U := univ) univ_mem
    fun v _ h => (eq_flatRoot (show sheet ⟨v.2, v.1.1⟩ = v.1.2 from sub_eq_zero.1 h)).symm

/-- The graph is smooth. -/
theorem contDiff_flatPoint : ContDiff ℝ ∞ flatPoint := by
  have hx : ∀ i, ContDiff ℝ ∞ fun x : E3 => x i := fun i => contDiff_piLp_apply 2
  have hr : ContDiff ℝ ∞ fun x : E3 => flatRoot (x 0) (x 1 ^ 2 + x 2 ^ 2) :=
    ContDiff.comp (f := fun x : E3 => (x 0, x 1 ^ 2 + x 2 ^ 2)) contDiff_flatRoot
      ((hx 0).prodMk (((hx 1).pow 2).add ((hx 2).pow 2)))
  have hc : ∀ {f g : E3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) := by
    intro f g hf hg
    have e : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x =>
        Complex.equivRealProdCLM.symm (f x, g x) :=
      funext fun x => Complex.ext (by simp) (by simp)
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact contDiff_join.comp ((hc hr (hx 0)).prodMk (hc (hx 1) (hx 2)))

/-- The coordinates are smooth. -/
theorem contDiff_flatCoord : ContDiff ℝ ∞ flatCoord := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> exact contDiff_piLp_apply 2

/-- The graph lies in the level. -/
theorem birthFlat_flatPoint (x : E3) : Cerf.birthFlat (flatPoint x) = 0 := by
  have h := sheet_flatRoot (x 0) (x 1 ^ 2 + x 2 ^ 2)
  simp only [sheet] at h
  rw [flatPoint, birthFlat_join, Complex.sq_norm, Complex.normSq_apply]
  simp only
  linarith

/-- The coordinates of the graph. -/
theorem flatCoord_flatPoint (x : E3) : flatCoord (flatPoint x) = x := by
  ext i
  fin_cases i <;> simp [flatCoord, flatPoint, Straightening.join]

/-- The graph fills the level. -/
theorem flatPoint_flatCoord {q : E4} (h : Cerf.birthFlat q = 0) :
    flatPoint (flatCoord q) = q := by
  have e : q 0 = flatRoot (q 1) (q 2 ^ 2 + q 3 ^ 2) := eq_flatRoot (by
    rw [Cerf.birthFlat] at h
    simp only [sheet]
    linarith)
  conv_rhs => rw [← join_coords q]
  simp [flatPoint, flatCoord, firstCoord, secondCoord, ← e]

/-- The coordinates shorten. -/
theorem norm_flatCoord_le (q : E4) : ‖flatCoord q‖ ≤ ‖q‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [flatCoord, Fin.sum_univ_three, Fin.sum_univ_four]
  nlinarith [sq_nonneg (q 0)]

/-- Over the ball of radius one hundred the graph stays in that of radius 128. -/
theorem norm_flatPoint_lt {x : E3} (hx : ‖x‖ < 100) : ‖flatPoint x‖ < 128 := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 10000 := by
    have e : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg x]
  set r := flatRoot (x 0) (x 1 ^ 2 + x 2 ^ 2) with hr
  have h := sheet_flatRoot (x 0) (x 1 ^ 2 + x 2 ^ 2)
  simp only [← hr, sheet] at h
  have hub : r ≤ 32 := by
    by_contra! hc
    nlinarith [mul_lt_mul'' hc hc (by norm_num) (by norm_num), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hlb : -32 ≤ r := by
    by_contra! hc
    nlinarith [mul_lt_mul'' (neg_lt_neg hc) (neg_lt_neg hc) (by norm_num) (by norm_num),
      sq_nonneg (x 0)]
  have he := Kirby.Straightening.norm_sq_join ⟨r, x 0⟩ ⟨x 1, x 2⟩
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at he
  simp only at he
  show ‖Straightening.join ⟨r, x 0⟩ ⟨x 1, x 2⟩‖ < 128
  nlinarith [norm_nonneg (Straightening.join ⟨r, x 0⟩ ⟨x 1, x 2⟩)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M}

/-- **Space in the old level.** The part of the old level over the open ball of radius one
hundred is an embedded copy of space in every copy of the level. -/
theorem exists_flat_embedding (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {ψ : OpenPartialHomeomorph M E4} {a : ℝ}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hball : closedBall (0 : E4) 128 ⊆ ψ.target)
    (hcut : ∀ x ∈ ψ.source, N.cut x = a * Cerf.birthFlat (ψ x)) :
    ∃ E : E3 → Y.carrier, Topology.IsOpenEmbedding E ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ E ∧
      (∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) E p)) ∧
      ∀ x, j (E x) = ψ.symm (flatPoint (OpenPartialHomeomorph.univBall (0 : E3) 100 x)) := by
  set b := OpenPartialHomeomorph.univBall (0 : E3) (100 : ℝ)
  have hbm : ∀ x, b x ∈ ball (0 : E3) 100 := fun x => by
    have h := b.map_source (x := x)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 100)] at h
  have ht : ∀ x, flatPoint (b x) ∈ ψ.target := fun x => hball (mem_closedBall_zero_iff.2
    (norm_flatPoint_lt (mem_ball_zero_iff.1 (hbm x))).le)
  have hfb : ContDiff ℝ ∞ fun x => flatPoint (b x) :=
    contDiff_flatPoint.comp OpenPartialHomeomorph.contDiff_univBall
  have hg : ContMDiff (𝓡 3) (𝓡 4) ∞ fun x => ψ.symm (flatPoint (b x)) := fun x =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_target.mem_nhds (ht x))).comp x
      hfb.contMDiff.contMDiffAt
  obtain ⟨E, hE, hjE⟩ := hj.exists_lift hN hg fun x => by
    show N.cut _ = 0
    rw [hcut _ (ψ.map_target (ht x)), ψ.right_inv (ht x), birthFlat_flatPoint, mul_zero]
  -- a smooth left inverse
  set H : Y.carrier → E3 := fun y => b.symm (flatCoord (ψ (j y)))
  have hHE : ∀ x, H (E x) = x := fun x => by
    simp only [H, hjE, ψ.right_inv (ht x), flatCoord_flatPoint]
    exact b.left_inv (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hH : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ H (E x) := fun x => by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun y => ψ (j y)) (E x) :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds (hjE x ▸ ψ.map_target (ht x)))).comp _ (hj.1 _)
    have h2 : ContDiffAt ℝ ∞ b.symm (flatCoord (ψ (j (E x)))) := by
      rw [hjE, ψ.right_inv (ht x), flatCoord_flatPoint]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (hbm x))
    exact h2.contMDiffAt.comp (E x) (contDiff_flatCoord.contMDiff.contMDiffAt.comp _ h1)
  have hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) E x) := fun x => by
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) E x) := fun u v e => by
      have hc := mfderiv_comp x ((hH x).mdifferentiableAt (by simp))
        (hE.mdifferentiableAt (by simp))
      rw [show H ∘ E = id from funext hHE, mfderiv_id] at hc
      have hu := DFunLike.congr_fun hc u
      have hv := DFunLike.congr_fun hc v
      exact hu.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) H (E x)) e).trans hv.symm)
    let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) E x
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ E := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hE z) (hbij x)
  exact ⟨E, .of_continuous_injective_isOpenMap hE.continuous
    (LeftInverse.injective hHE) hloc.isOpenMap, hE, hbij, hjE⟩

end HandleCalculus

end
