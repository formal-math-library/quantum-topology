/-
The framing of a curve by the squeezed collar decreases the function.
-/
import Canon.Trisection.Proofs.Standard.SurfaceValue

/-!
# The framing of the squeezed collar

A collar of a zero set increases the function to first order, so the framing of a curve by the
collar squeezed and turned round decreases it.

## Main results

* `Canon.RegularFunction.LevelCollar.fderiv_differential_pos`: a collar increases the function.
* `HandleCalculus.Standard.fderiv_surfaceBand_squeezedCollar_neg`: the framing decreases it.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.RegularFunction.LevelCollar

variable {f : RegularFunction} (C : f.LevelCollar)

/-- The collar increases the function to first order. -/
theorem fderiv_differential_pos (p : f.ZeroSet) :
    0 < fderiv ℝ f.toFun (incl p)
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun (p, 0) (0, 1)) := by
  set A : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun (p, 0)
  set df := fderiv ℝ f.toFun (incl p)
  have hmd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun (p, 0) :=
    C.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hfst : ∀ u, df (A (u, 0)) = 0 := fun u => by
    have h1 : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun q : f.ZeroSet => (q, (0 : ℝ))) p
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
      (hasMFDerivAt_id p).prodMk (hasMFDerivAt_const (0 : ℝ) p)
    have h2 := ((f.contDiff.differentiable (by simp) (C.toFun (p, 0))).hasFDerivAt.hasMFDerivAt.comp
      p (hmd.hasMFDerivAt.comp p h1))
    have h3 := h2.mfderiv
    rw [show f.toFun ∘ C.toFun ∘ (fun q : f.ZeroSet => (q, (0 : ℝ))) = fun _ => (0 : ℝ) from
      funext fun q => (congrArg f.toFun (C.apply_zero q)).trans (RegularFunction.toFun_incl q),
      mfderiv_const, C.apply_zero p] at h3
    exact (DFunLike.congr_fun h3 u).symm
  have hne : df (A (0, 1)) ≠ 0 := fun h0 => f.fderiv_ne_zero _ (RegularFunction.toFun_incl p) <|
    ContinuousLinearMap.ext fun N => by
      obtain ⟨z, rfl⟩ := (bijective_differential (C.isLocalDiffeomorph (p, (0 : ℝ)))
        (by simp)).2 N
      show df (A z) = 0
      rw [show z = (z.1, 0) + z.2 • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) by simp, map_add,
        map_smul, map_add, map_smul, hfst, h0, smul_zero, add_zero]
  refine hne.symm.lt_of_le ?_
  have hline : HasDerivAt (fun s : ℝ => f.toFun (C.toFun (p, s))) (df (A (0, 1))) 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s : ℝ => (p, s)) 0
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have h2 : HasFDerivAt (fun s : ℝ => C.toFun (p, s))
        (A.comp ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
      (hmd.hasMFDerivAt.comp (0 : ℝ) h1).hasFDerivAt
    have h3 := (f.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      h2.hasDerivAt
    rw [show C.toFun (p, 0) = incl p from C.apply_zero p] at h3
    exact h3.congr_deriv (by simp [df])
  refine ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
  rw [slope_def_field, show f.toFun (C.toFun (p, 0)) = 0 by
    rw [C.apply_zero, RegularFunction.toFun_incl], sub_zero, sub_zero]
  exact (div_pos ((C.pos_iff p s).2 hs) hs).le

end Canon.RegularFunction.LevelCollar

namespace HandleCalculus

open Canon

/-- The framing of a curve by the squeezed collar decreases the function. -/
theorem Standard.fderiv_surfaceBand_squeezedCollar_neg {G : ℕ} (m : Standard.HandleModel G)
    (γ : ℝ → m.f.ZeroSet) (t : ℝ) :
    fderiv ℝ m.f.toFun (RegularFunction.incl (γ t))
      (Standard.surfaceBand (Standard.squeezedCollar m) γ t).2 < 0 := by
  rw [Standard.surfaceBand_squeezedCollar]
  show fderiv ℝ m.f.toFun _ ((-π⁻¹) •
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar.toFun (γ t, 0) (0, 1)) < 0
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.2 Real.pi_pos))
    (m.collar.fderiv_differential_pos (γ t))

end HandleCalculus

end
