import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisNear

/-!
# The fold map of a family of functions

The fold map of a family of functions of coordinates and parameters has as components the
coordinate along an axis less a given value, and the derivatives across the axis.  It is smooth and
vanishes exactly where the derivative across the axis does at that value of the axis coordinate.

## Main definitions

* `TangleGeneral.Higher.foldMap p f`: the map.

## Main results

* `TangleGeneral.Higher.foldMap_eq_zero_iff`: its zeros.
-/

open Set
open CobordismGeneral.Generation (apply_eq_zero_of_forall_ne)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {N : ℕ} {p : Fin N}

/-- The coordinate along the axis less a value, and the derivatives across it. -/
def foldMap (p : Fin N) (f : (Fin N → ℝ) × P → ℝ) (q : (Fin N → ℝ) × ℝ × P) : Fin N → ℝ :=
  fun i ↦ if i = p then q.1 p - q.2.1
    else fderiv ℝ f (q.1, q.2.2) (Pi.single i 1, 0)

variable {f : (Fin N → ℝ) × P → ℝ} {D : Set ((Fin N → ℝ) × P)}

/-- The fold map is smooth. -/
theorem contDiffOn_foldMap (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (foldMap p f) ((fun q : (Fin N → ℝ) × ℝ × P ↦ (q.1, q.2.2)) ⁻¹' D) := by
  refine contDiffOn_pi.2 fun i ↦ ?_
  by_cases h : i = p
  · simp only [foldMap, h, if_true]
    exact (((contDiff_apply ℝ ℝ p).comp contDiff_fst).sub
      (contDiff_fst.comp contDiff_snd)).contDiffOn
  · simp only [foldMap, h, if_false]
    exact ((((contDiffOn_infty_iff_fderiv_of_isOpen hD).1 hf).2).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun _ hq ↦ hq).clm_apply
        contDiffOn_const

/-- At a fixed parameter the derivatives of a slice are those of the function. -/
theorem fderiv_slice {y : Fin N → ℝ} {s : P} (h : DifferentiableAt ℝ f (y, s))
    (v : Fin N → ℝ) : fderiv ℝ (fun u ↦ f (u, s)) y v = fderiv ℝ f (y, s) (v, 0) :=
  DFunLike.congr_fun (HasFDerivAt.comp (f := fun u ↦ (u, s)) y h.hasFDerivAt
    (hasFDerivAt_prodMk_left y s)).fderiv v

/-- The fold map vanishes exactly where the derivative across the axis does at the given value of
the axis coordinate. -/
theorem foldMap_eq_zero_iff {q : (Fin N → ℝ) × ℝ × P}
    (h : DifferentiableAt ℝ f (q.1, q.2.2)) :
    foldMap p f q = 0 ↔ q.1 p = q.2.1 ∧
      ∀ v, v p = 0 → fderiv ℝ (fun u ↦ f (u, q.2.2)) q.1 v = 0 := by
  refine ⟨fun h0 ↦ ⟨sub_eq_zero.1 (by simpa [foldMap] using congrFun h0 p), fun v hv ↦ ?_⟩,
    fun ⟨he, hv⟩ ↦ funext fun i ↦ ?_⟩
  · refine apply_eq_zero_of_forall_ne (fun i hi ↦ ?_) hv
    rw [fderiv_slice h]
    simpa [foldMap, hi] using congrFun h0 i
  · by_cases hi : i = p
    · simp [foldMap, hi, he]
    · simp only [foldMap, if_neg hi, Pi.zero_apply, ← fderiv_slice h]
      exact hv _ (Pi.single_eq_of_ne (Ne.symm hi) _)

end TangleGeneral.Higher
