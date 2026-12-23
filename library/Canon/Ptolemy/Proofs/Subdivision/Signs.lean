/-
The signs of a subdivision with centres.
-/
import Canon.Lemmas.Ptolemy.SignPairing
import Canon.Lemmas.StatementNotions.CollapseLifts
import Canon.Ptolemy.CollapseSigns
import Canon.Ptolemy.Proofs.Subdivision.Centres
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The signs of a subdivision

On the flag `(t, π)` of a subdivision with centres the map into the old tetrahedron is affine,
and its determinant is the sign of `π` times the product of the coordinates of the centres at the
last labels of their cells, so the flag has the sign of `t` times that of `π`.

## Main results

* `Ptolemy.hasCollapseSigns_subdivision`: the signs.
-/

noncomputable section

open Filter Topology Equiv Finset TetrahedralGluing
open scoped Manifold

universe u v

namespace Ptolemy

variable {τ : Type v}

/-- The linear part of the map of a flag in the coordinates at the labels `1, 2, 3`. -/
def flagMatrix (Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)) (x : τ × Perm (Fin 4)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Q x j.succ i.succ - Q x 0 i.succ

/-- Its determinant. -/
theorem det_flagMatrix {g : TetrahedralGluing τ} {Ψ : g.subdivision.space ≃ₜ g.space}
    {Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)} (hΨ : g.HasCentres Ψ Q)
    (x : τ × Perm (Fin 4)) :
    (flagMatrix Q x).det = (Perm.sign x.2 : ℤ) * ∏ k, Q x k (x.2 k) := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k => Q x k i
  have hB : B.det = (flagMatrix Q x).det := by
    have hs : ∀ k, Q x k 0 = 1 - Q x k 1 - Q x k 2 - Q x k 3 := fun k => by
      have h := stdSimplex.sum_eq_one (Q x k)
      rw [Fin.sum_univ_four] at h
      linarith
    rw [Matrix.det_succ_row_zero]
    simp [B, flagMatrix, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, hs]
    ring
  have hT : (B.submatrix x.2 id).IsUpperTriangular := fun i k hik => (hΨ.1 x k i).2 hik
  have h := Matrix.det_of_isUpperTriangular hT
  rw [Matrix.det_permute] at h
  rw [← hB]
  calc B.det = ((Perm.sign x.2 : ℤ) : ℝ) * (((Perm.sign x.2 : ℤ) : ℝ) * B.det) := by
        rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    _ = _ := by rw [h]; rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {g : TetrahedralGluing τ}
  {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ} {Ψ : g.subdivision.space ≃ₜ g.space}
  {Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)}

/-- **The signs of a subdivision with centres.** -/
theorem hasCollapseSigns_subdivision (hΨ : g.HasCentres Ψ Q) (hε : HasCollapseSigns o g h ε) :
    HasCollapseSigns o g.subdivision (Ψ.trans h) fun x => ε x.1 * Perm.sign x.2 := by
  intro x y f hy hb hev
  have hpos : ∀ k, 0 < Q x k (x.2 k) := fun k =>
    (stdSimplex.zero_le _ _).lt_of_ne' fun e => lt_irrefl k ((hΨ.1 x k k).1 e)
  have hprod : 0 < ∏ k, Q x k (x.2 k) := prod_pos fun k _ => hpos k
  have hdet : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (flagMatrix Q x)).det =
      (Perm.sign x.2 : ℤ) * ∏ k, Q x k (x.2 k) :=
    (Matrix.det_toEuclideanCLM _).trans (det_flagMatrix hΨ x)
  have hne : (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (flagMatrix Q x)).det ≠ 0 := by
    rw [hdet]
    rcases Int.units_eq_one_or (Perm.sign x.2) with e | e <;> simp [e, hprod.ne']
  let L := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
    (flagMatrix Q x)).toContinuousLinearEquivOfDetNeZero hne
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => Q x 0 i.succ
  have haff : ∀ (z : EuclideanSpace ℝ (Fin 3)) (hz : simplexPoint z ∈ stdSimplex ℝ (Fin 4)),
      simplexPoint (L z + b) = ⇑(combinePoint Q x ⟨simplexPoint z, hz⟩) := by
    intro z hz
    have e : L z + b = WithLp.toLp 2 fun i => combinePoint Q x ⟨simplexPoint z, hz⟩ i.succ := by
      ext i
      show ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (flagMatrix Q x)) z + b) i =
        ∑ k, simplexPoint z k * Q x k i.succ
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, flagMatrix, b,
        Fin.sum_univ_succ, simplexPoint]
      ring
    rw [e, simplexPoint_toLp (stdSimplex.sum_eq_one _)]
  obtain ⟨hy', -⟩ := hev.self_of_nhds
  let F : EuclideanSpace ℝ (Fin 3) → M := fun w => f (L.symm (w - b))
  have hFy : F (L y + b) = f y := by simp [F]
  have hyt : ∀ i, 0 < simplexPoint (L y + b) i := fun i => by
    rw [haff y hy']
    obtain ⟨j, rfl⟩ := x.2.surjective i
    refine (stdSimplex.zero_le _ _).lt_of_ne' fun e => ?_
    exact (hy j).ne' ((hΨ.combinePoint_eq_zero_iff x _ j).1 e j le_rfl)
  have hFev : ∀ᶠ w in 𝓝 (L y + b), LiftsAt g h x.1 F w := by
    have hc : Continuous fun w => L.symm (w - b) := by fun_prop
    have ht : Tendsto (fun w => L.symm (w - b)) (𝓝 (L y + b)) (𝓝 y) := by
      have := hc.tendsto (L y + b)
      simpa using this
    filter_upwards [ht.eventually hev] with w ⟨hw, e⟩
    have key := haff _ hw
    rw [L.apply_symm_apply, sub_add_cancel] at key
    refine ⟨key ▸ (combinePoint Q x _).2, e.trans ?_⟩
    rw [Homeomorph.trans_apply, hΨ.2]
    exact congrArg h (congrArg (fun z => Quot.mk g.Glued ⟨x.1, z⟩) (stdSimplex.ext key.symm))
  have hd : ((Perm.sign x.2 : ℤ) = 1 ∧ 0 < LinearMap.det L.toLinearEquiv.toLinearMap) ∨
      ((Perm.sign x.2 : ℤ) = -1 ∧ LinearMap.det L.toLinearEquiv.toLinearMap < 0) := by
    have e : LinearMap.det L.toLinearEquiv.toLinearMap =
        (Perm.sign x.2 : ℤ) * ∏ k, Q x k (x.2 k) := hdet
    rcases Int.units_eq_one_or (Perm.sign x.2) with hs | hs
    · exact Or.inl ⟨by simp [hs], by simpa [e, hs] using hprod⟩
    · exact Or.inr ⟨by simp [hs], by simpa [e, hs] using hprod⟩
  have := Manifold.Orientation.HasLocalSign.comp_linear_add L b hd
    (hε x.1 (L y + b) F hyt (hFy ▸ hb) hFev)
  rw [mul_comm] at this
  exact this.congr (Eventually.of_forall fun w => by simp [F])

end Ptolemy

end
