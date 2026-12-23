/-
Tests of the Hantzsche–Wendt manifold as a smooth manifold.
-/
import Canon.Lemmas.Links2.HantzscheWendt.Projection
import Canon.Published2.HantzscheWendt

/-!
# Tests of the Hantzsche–Wendt manifold

The smooth manifold is the Hantzsche–Wendt manifold, defined as a topological space; the projection
from `ℝ³` is a covering map and a local diffeomorphism, and its fibres are the orbits of the
Hantzsche–Wendt group.
-/

namespace Published2.HantzscheWendtSanity

open HantzscheWendt
open scoped Manifold ContDiff

/-- The smooth manifold is the Hantzsche–Wendt manifold, defined as a topological space. -/
theorem isHantzscheWendt_space : Manifold3.IsHantzscheWendt Space :=
  ⟨fun x => proj (WithLp.toLp 2 x),
    ((isLocalDiffeomorph_proj 1).isOpenMap.isQuotientMap
      (isLocalDiffeomorph_proj 1).contMDiff.continuous proj_surjective).comp
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.isQuotientMap,
    fun _ _ => proj_toLp_eq_iff⟩

/-- Two points of `ℝ³` have the same image exactly when an element of the Hantzsche–Wendt group
takes the one to the other. -/
theorem proj_eq_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    proj x = proj y ↔ ∃ A ∈ deckGroup, A x = y :=
  proj_eq_proj_iff

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω proj :=
  isLocalDiffeomorph_proj ω

/-- The projection from `ℝ³` is a covering map. -/
theorem isCoveringMap : IsCoveringMap proj := by
  let _ : MulAction deckGroup (EuclideanSpace ℝ (Fin 3)) :=
    { smul := fun A x => A.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine IsQuotientCoveringMap.isCoveringMap proj deckGroup
    { toIsQuotientMap := (isLocalDiffeomorph_proj 1).isOpenMap.isQuotientMap
        (isLocalDiffeomorph_proj 1).contMDiff.continuous proj_surjective
      continuous_const_smul := fun A => A.1.continuous
      apply_eq_iff_mem_orbit := fun {x y} => ?_
      disjoint := fun x => ⟨Metric.ball x (1 / 4), Metric.ball_mem_nhds x (by norm_num), ?_⟩ }
  · refine eq_comm.trans (proj_eq_proj_iff.trans ?_)
    exact ⟨fun ⟨A, hA, h⟩ => ⟨⟨A, hA⟩, h⟩, fun ⟨A, h⟩ => ⟨A.1, A.2, h⟩⟩
  · rintro ⟨A, hA⟩ ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    have hd (i : Fin 3) : |A y i - y i| < 1 / 2 := by
      refine (PiLp.norm_apply_le (A y - y) i).trans_lt ?_
      rw [← dist_eq_norm]
      have h := dist_triangle_right (A y) y x
      have h1 : dist (A y) x < 1 / 4 := hy'
      have h2 : dist y x < 1 / 4 := hy
      linarith
    obtain ⟨n, rfl | ⟨i, rfl⟩⟩ := exists_eq_constVAdd hA
    · have hn : WithLp.toLp 2 (fun i => (n i : ℝ)) = 0 := by
        ext i
        have h := hd i
        simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, PiLp.add_apply,
          add_sub_cancel_right] at h
        have h0 : |n i| < 1 := by exact_mod_cast h.trans (by norm_num : (1 / 2 : ℝ) < 1)
        simpa using h0
      exact Subtype.ext ((congrArg _ hn).trans AffineIsometryEquiv.constVAdd_zero)
    · exfalso
      have h : |(n i : ℝ) + 1 / 2| < 1 / 2 := by
        convert hd i using 2
        change _ = (n i : ℝ) + screw i y i - y i
        rw [screw_apply]
        fin_cases i <;> simp <;> ring
      rw [abs_lt] at h
      have h1 : (-1 : ℤ) < n i := by exact_mod_cast (by linarith [h.1] : (-1 : ℝ) < n i)
      have h2 : n i < 0 := by exact_mod_cast (by linarith [h.2] : (n i : ℝ) < 0)
      lia

end Published2.HantzscheWendtSanity
