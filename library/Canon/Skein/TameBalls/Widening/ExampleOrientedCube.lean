import Canon.Skein.TameBalls
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Basis.SMul


namespace Canon.Skein.StandardBallExample

open Set Metric

theorem cube_eq_closedBall :
    Canon.Skein.TrackInterval ×ˢ (Canon.Skein.TrackInterval ×ˢ Canon.Skein.TrackInterval) =
      closedBall (0 : ℝ × ℝ × ℝ) 1 := by
  ext ⟨x, y, z⟩
  simp only [mem_prod, Canon.Skein.TrackInterval, mem_Icc, mem_closedBall, Prod.dist_eq,
    Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff, abs_le]

theorem standardBall_homeomorph_closedBall :
    ∃ h : Canon.Skein.StandardBall ≃ₜ closedBall (0 : ℝ × ℝ × ℝ) 1,
      ∀ p : Canon.Skein.StandardBall,
        (h p : ℝ × ℝ × ℝ) = ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) :=
  ⟨(((Homeomorph.refl _).prodCongr (Homeomorph.Set.prod _ _).symm).trans
      (Homeomorph.Set.prod _ _).symm).trans (Homeomorph.setCongr cube_eq_closedBall),
    fun _ => rfl⟩

theorem standardBall_diameter_two :
    ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ closedBall (0 : ℝ × ℝ × ℝ) 1 ∧
      ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ closedBall (0 : ℝ × ℝ × ℝ) 1 ∧
      dist ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ), (0 : ℝ)) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [mem_closedBall, Prod.dist_eq, Real.dist_eq]

theorem orientation_eq_iff_det_pos (b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ)) :
    b.orientation = Canon.Skein.StandardBall.orientation ↔
      0 < (Matrix.of fun i j : Fin 3 => ![(b j).1, (b j).2.1, (b j).2.2] i).det := by
  rw [Canon.Skein.StandardBall.orientation, eq_comm, Module.Basis.orientation_eq_iff_det_pos,
    Module.Basis.det_apply]
  have hm : (Module.Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans
        (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))).toMatrix ⇑b =
      Matrix.of fun i j : Fin 3 => ![(b j).1, (b j).2.1, (b j).2.2] i := by
    ext i j
    fin_cases i <;> simp [Module.Basis.toMatrix_apply, LinearEquiv.finTwoArrow, Fin.consEquiv]
  rw [hm]

theorem quarterTurn_orientation :
    ∃ b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      ⇑b = ![((0 : ℝ), (1 : ℝ), (0 : ℝ)), (-1, 0, 0), (0, 0, 1)] ∧
        b.orientation = Canon.Skein.StandardBall.orientation := by
  let e : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
    Module.Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))
  have hb : ⇑((e.reindex (Equiv.swap 0 1)).unitsSMul ![1, -1, 1]) =
      ![((0 : ℝ), (1 : ℝ), (0 : ℝ)), (-1, 0, 0), (0, 0, 1)] := by
    funext i
    fin_cases i <;>
      simp [e, Module.Basis.unitsSMul_apply, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow,
        Fin.consEquiv, Fin.tail, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨_, hb, ?_⟩
  rw [orientation_eq_iff_det_pos, hb, Matrix.det_fin_three]
  simp

theorem mirror_orientation :
    ∃ b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      ⇑b = ![((-1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] ∧
        b.orientation = -Canon.Skein.StandardBall.orientation ∧
        b.orientation ≠ Canon.Skein.StandardBall.orientation := by
  let e : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) :=
    Module.Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))
  have hb : ⇑(e.unitsSMul ![-1, 1, 1]) =
      ![((-1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] := by
    funext i
    fin_cases i <;>
      simp [e, Module.Basis.unitsSMul_apply, Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow,
        Fin.consEquiv, Fin.tail]
  have ho : (e.unitsSMul ![-1, 1, 1]).orientation = -Canon.Skein.StandardBall.orientation := by
    rw [Module.Basis.orientation_unitsSMul, Fin.prod_univ_three]
    simp [e, Canon.Skein.StandardBall.orientation]
  refine ⟨_, hb, ho, ?_⟩
  rw [ho]
  exact (Module.Ray.ne_neg_self _).symm

end Canon.Skein.StandardBallExample
