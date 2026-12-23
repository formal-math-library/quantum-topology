import Canon.TangleGeneral.Generation.Proofs.TurnCells.AmbientMove
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Tangle.Higher.Rectilinear

/-!
# Stages of isotopies of the space

The stages of an isotopy of the space of positions are smooth with mutually inverse differentials,
and carry the members of a pulled back family to those of the family.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

open HigherBord HigherTangle

section Derivative

variable {r d l : ℕ} (φ : AmbientMove r d l)

/-- Each stage of an isotopy is smooth. -/
theorem contDiff_stage (s : ExtSimplex l) (t : ℝ) : ContDiff ℝ ∞ (φ.toFun s t) := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth
  rw [← funext (hGφ s t)]
  exact hG.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The inverse of each stage is smooth. -/
theorem contDiff_stage_inv (s : ExtSimplex l) (t : ℝ) : ContDiff ℝ ∞ (φ.invFun s t) := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth_inv
  rw [← funext (hGφ s t)]
  exact hG.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The differential of a stage undoes that of its inverse. -/
theorem fderiv_apply_fderiv_inv (s : ExtSimplex l) (t : ℝ) (v u) :
    fderiv ℝ (φ.toFun s t) v (fderiv ℝ (φ.invFun s t) (φ.toFun s t v) u) = u := by
  have h := fderiv_comp (φ.toFun s t v) ((φ.contDiff_stage s t).differentiable (by simp) _)
    ((φ.contDiff_stage_inv s t).differentiable (by simp) (φ.toFun s t v))
  rw [φ.left_inv, show φ.toFun s t ∘ φ.invFun s t = id from funext (φ.right_inv s t),
    fderiv_id] at h
  exact (DFunLike.congr_fun h u).symm

/-- The differential of the inverse undoes that of a stage. -/
theorem fderiv_inv_apply_fderiv (s : ExtSimplex l) (t : ℝ) (v u) :
    fderiv ℝ (φ.invFun s t) (φ.toFun s t v) (fderiv ℝ (φ.toFun s t) v u) = u := by
  have h := fderiv_comp v ((φ.contDiff_stage_inv s t).differentiable (by simp) _)
    ((φ.contDiff_stage s t).differentiable (by simp) v)
  rw [show φ.invFun s t ∘ φ.toFun s t = id from funext (φ.left_inv s t), fderiv_id] at h
  exact (DFunLike.congr_fun h u).symm

/-- The member over a parameter of a pulled back family is the preimage of the member. -/
theorem fibre_pullback (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre (φ.pullback ⁻¹' M) s = φ.toFun s 1 ⁻¹' fibre M s := by
  ext v
  have hv : (positionCoords r d).symm (fun i => v (Sum.inl i), fun j => v (Sum.inr j)) = v :=
    (positionCoords r d).symm_apply_apply v
  simp only [fibre, pullback, Set.mem_ofPred_eq, Set.mem_preimage, hv]
  rfl

end Derivative

variable {r n e l : ℕ} (φ : AmbientMove r (e + n) l)

/-- The points of a moved family go to those of the family. -/
theorem mem_fibre_of_pullback {M : Set (Total r (e + n) l)} {s : ExtSimplex l}
    {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))} (hv : v ∈ fibre (φ.pullback ⁻¹' M) s) :
    φ.toFun s 1 v ∈ fibre M s :=
  (φ.fibre_pullback M s).subset hv

end TangleGeneral.Generation.AmbientMove
