import Canon.TangleGeneral.FramedFunctions.Proofs.OrthogonalFrames
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldModels
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.FlippedMember

/-!
# The mark of the exchange with the first horizontal axis mirrored

Negating the first horizontal coordinate in the covectors of the mark of the exchange gives a
mark for the other sign of the first covector.  The change is an isometry of the coordinates, so a
height whose mirror image has the allowed data of the exchange has allowed data with this mark.
Where there are squares the first axis is one of theirs and their sum is its own mirror image;
without squares the mirror image of a function of the plane is that of its first coordinate.

## Main definitions

* `TangleGeneral.Values.mirroredMark j ε`: the mark.

## Main results

* `TangleGeneral.Values.squaresHeight_comp_axisFlip`, `squaresHeight_comp_axisFlip_plane`: the
  mirror images of the heights.
* `TangleGeneral.Values.markedMember_mem_mirrored`: **members with mirrored data lie in the step.**
-/

open CategoryTheory Opposite Set Matrix CobordismGeneral
open TangleGeneral.Local (Sub Diagram)
open TangleGeneral.Higher
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j p : ℕ}

/-- **The mark of the exchange with the first horizontal axis mirrored.** -/
def mirroredMark (j : ℕ) (ε : Fin p → ℝ) : Mark (j + 1) (p + 1) :=
  (fun a ↦ graphPoint j (axisFlip 0 (exchangeRow ε a)) 0, standardProduct _, 0)

/-- The change of one sign as a linear equivalence. -/
def axisFlipEquiv (N : ℕ) : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  LinearEquiv.ofLinearMap (axisFlip 0).toLinearMap (axisFlip 0).toLinearMap
    (LinearMap.ext fun v ↦ axisFlip_axisFlip 0 v) (LinearMap.ext fun v ↦ axisFlip_axisFlip 0 v)

/-- It keeps inner products. -/
theorem axisFlip_dotProduct {N : ℕ} (u w : Fin N → ℝ) :
    axisFlip 0 u ⬝ᵥ axisFlip 0 w = u ⬝ᵥ w :=
  Finset.sum_congr rfl fun i _ ↦ by simp only [axisFlip_apply]; split_ifs <;> ring

/-- **Where there are squares their height is its own mirror image.** -/
theorem squaresHeight_comp_axisFlip (ε : Fin (p + 1) → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    squaresHeight ε g ∘ axisFlip 0 = squaresHeight ε g := by
  funext x
  simp only [squaresHeight, Function.comp_apply]
  refine congrArg₂ (· + ·) (congrArg g (funext fun r ↦ ?_))
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  · rw [planeProj_apply, planeProj_apply, axisFlip_apply, if_neg (by simp)]
  · rw [axisFlip_apply]
    split_ifs <;> ring

/-- Without squares the mirror image is that of the function of the plane. -/
theorem squaresHeight_comp_axisFlip_plane (ε : Fin 0 → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    squaresHeight ε g ∘ axisFlip 0 = squaresHeight ε (g ∘ axisFlip 0) := by
  funext x
  simp only [squaresHeight, Function.comp_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact congrArg g (funext fun r ↦ by simp [axisFlip_apply])

section Data

variable {ε : Fin p → ℝ} {F : (Fin (p + 2) → ℝ) → ℝ} {x : Fin (p + 2) → ℝ}
  {J : CriticalData (p + 2)}

/-- The data read in mirrored coordinates are regular. -/
theorem isRegular_mirrored (hJ : J.IsRegular) :
    CriticalData.IsRegular
      { hessian := fun u w ↦ J.hessian (axisFlip 0 u) (axisFlip 0 w)
        cubic := fun u ↦ J.cubic (axisFlip 0 u)
        slope := fun u ↦ J.slope (axisFlip 0 u)
        label := fun a ↦ axisFlip 0 (J.label a) } := by
  let A := LinearMap.toMatrix' (axisFlip (N := p + 2) 0).toLinearMap
  have hA : ∀ u, A *ᵥ u = axisFlip 0 u := LinearMap.toMatrix'_mulVec _
  have e : ∀ u w : Fin (p + 2) → ℝ, J.hessian (axisFlip 0 u) (axisFlip 0 w) =
      u ⬝ᵥ (Aᵀ * J.hessianMatrix * A) *ᵥ w := fun u w ↦ by
    rw [← hA, ← hA, hJ.hessian_mulVec]
  have hm : Matrix.of (fun a b ↦ J.hessian (axisFlip 0 (Pi.single a 1))
      (axisFlip 0 (Pi.single b 1))) = Aᵀ * J.hessianMatrix * A :=
    Matrix.ext fun a b ↦ (e _ _).trans (CriticalData.apply_eq_dotProduct _ a b).symm
  refine ⟨fun u w ↦ ?_, ?_, fun t u ↦ ?_⟩
  · exact (e u w).trans (congrArg (fun M ↦ u ⬝ᵥ M *ᵥ w) hm.symm)
  · refine ((congrArg Matrix.transpose hm).trans ?_).trans hm.symm
    rw [transpose_mul, transpose_mul, transpose_transpose, hJ.transpose_eq, Matrix.mul_assoc]
  · simpa only [map_smul] using hJ.cubic_smul t (axisFlip 0 u)

/-- Second derivatives of a mirror image. -/
theorem fderiv_fderiv_comp_axisFlip (hF : ContDiff ℝ ∞ F) (u w : Fin (p + 2) → ℝ) :
    fderiv ℝ (fderiv ℝ (F ∘ axisFlip 0)) x u w =
      fderiv ℝ (fderiv ℝ F) (axisFlip 0 x) (axisFlip 0 u) (axisFlip 0 w) := by
  have h₁ : fderiv ℝ (F ∘ axisFlip 0) = fun y ↦ (fderiv ℝ F (axisFlip 0 y)).comp (axisFlip 0) :=
    funext fun y ↦ (((hF.differentiable (by simp) _).hasFDerivAt.comp y
      (axisFlip 0).hasFDerivAt)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (axisFlip 0 x) :=
    (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp) _
  have h₂ : HasFDerivAt (fun y ↦ fderiv ℝ F (axisFlip 0 y)) _ x :=
    hd.hasFDerivAt.comp x (axisFlip 0).hasFDerivAt
  rw [h₁, (h₂.clm_comp (hasFDerivAt_const _ x)).fderiv]
  simp

/-- **Data of a mirror image with the mirrored labels are allowed** where those of the height
with the covectors of the exchange are. -/
theorem isInFiltration_mirrored (hF : ContDiff ℝ ∞ F) {i : ℕ}
    (hd : fderiv ℝ (F ∘ axisFlip 0) x = 0) (hJ : J.IsRegular)
    (hH : ∀ a b, J.hessian a b = fderiv ℝ (fderiv ℝ (F ∘ axisFlip 0)) x a b)
    (hl : ∀ a, J.label a = axisFlip 0 (exchangeRow ε a))
    (hC : ∀ u, fderiv ℝ (fderiv ℝ (F ∘ axisFlip 0)) x u = 0 → J.cubic u =
      iteratedDeriv 3 (fun r : ℝ ↦ (F ∘ axisFlip 0) (x + r • u)) 0)
    (hQ : fderiv ℝ F (axisFlip 0 x) = 0 → ∀ K : CriticalData (p + 2), K.IsRegular →
      (∀ a b, K.hessian a b = fderiv ℝ (fderiv ℝ F) (axisFlip 0 x) a b) →
      K.label = exchangeRow ε →
      (∀ u, fderiv ℝ (fderiv ℝ F) (axisFlip 0 x) u = 0 → K.cubic u =
        iteratedDeriv 3 (fun r : ℝ ↦ F (axisFlip 0 x + r • u)) 0) →
      CriticalData.IsInFiltration i K) :
    CriticalData.IsInFiltration i J := by
  have hd' : fderiv ℝ F (axisFlip 0 x) = 0 := by
    rw [((hF.differentiable (by simp) _).hasFDerivAt.comp x (axisFlip 0).hasFDerivAt).fderiv]
      at hd
    ext v
    have := DFunLike.congr_fun hd (axisFlip 0 v)
    simpa using this
  have h := hQ hd' _ (isRegular_mirrored hJ) (fun a b ↦ ?_)
    (funext fun a ↦ (congrArg (axisFlip 0) (hl a)).trans (axisFlip_axisFlip 0 _)) fun u hu ↦ ?_
  · refine FramedFunctions.isInFiltration_of_isometry (e := axisFlipEquiv (p + 2))
      axisFlip_dotProduct (fun u w ↦ ?_) (fun u ↦ ?_) (fun a ↦ rfl) h
    · simp [axisFlipEquiv]
    · simp [axisFlipEquiv]
  · simp [hH, fderiv_fderiv_comp_axisFlip hF]
  · refine (hC (axisFlip 0 u) ?_).trans ?_
    · ext w
      simp [fderiv_fderiv_comp_axisFlip hF, hu]
    · simp

end Data

variable {ε : Fin p → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Fin 3 → SimplexCategory} {G : SolidGrid E K} {q q₀ : (Fin 2 → ℝ) × E → ℝ}

/-- **Members with the mirrored mark lie in a step** when the heights are mirror images of
heights with allowed data of the exchange at the critical points in the box. -/
theorem markedMember_mem_mirrored (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) {i : ℕ}
    (hq₀ : ContDiff ℝ ∞ q₀)
    (hF : ∀ pt, squaresHeight ε (fun z ↦ q (z, pt)) =
      squaresHeight ε (fun z ↦ q₀ (z, pt)) ∘ axisFlip 0)
    (hQ : ∀ pt, ∀ x : Fin (p + 2) → ℝ, planeProj p x ∈ G.box pt →
      squaresHeight ε (fun z ↦ q (z, pt)) x ∈ G.span 2 pt →
      fderiv ℝ (squaresHeight ε fun z ↦ q (z, pt)) x = 0 →
      fderiv ℝ (squaresHeight ε fun z ↦ q₀ (z, pt)) (axisFlip 0 x) = 0 →
      ∀ J : CriticalData (p + 2), J.IsRegular →
      (∀ a b, J.hessian a b =
        fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q₀ (z, pt))) (axisFlip 0 x) a b) →
      J.label = exchangeRow ε →
      (∀ u, fderiv ℝ (fderiv ℝ (squaresHeight ε fun z ↦ q₀ (z, pt))) (axisFlip 0 x) u = 0 →
        J.cubic u = iteratedDeriv 3
          (fun r : ℝ ↦ squaresHeight ε (fun z ↦ q₀ (z, pt)) (axisFlip 0 x + r • u)) 0) →
      CriticalData.IsInFiltration i J)
    (L : SimplexCategoryᵒᵖ) (v : (SSet.codisc E).obj L) :
    (memberStep j p i).Mem ((markedMember ε (mirroredMark j ε) h hε).app L v) :=
  markedMember_mem ε _ h hε rfl (fun pt x hz hs hd J hH hl hJ hC ↦ by
    have hs' : ContDiff ℝ ∞ (squaresHeight ε fun z ↦ q₀ (z, pt)) :=
      contDiff_squaresHeight ε (hq₀.comp (contDiff_id.prodMk contDiff_const))
    exact isInFiltration_mirrored hs' (hF pt ▸ hd) hJ (hF pt ▸ hH)
      (fun a ↦ funext fun b ↦ by simp [hl, mirroredMark]) (hF pt ▸ hC)
      (hQ pt x hz hs hd)) L v

end TangleGeneral.Values
