import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenKeep

/-!
# The differentials of flattening as shears

At a point the differential of a flattening magnifies the last time and shears it along the axis by
the slope of the profile less the shift.  These matrices have inverses of the same kind, so smooth
marks carried by them along smooth magnifications and slopes stay smooth.

## Main definitions

* `TangleGeneral.Higher.flattenShear a d`: the shear with magnification `a` and slope `d`.

## Main results

* `TangleGeneral.Higher.flattenShear_mul`, `flattenShear_inv`: they compose and invert.
* `TangleGeneral.Higher.timesMatrix_backMaps_squeezedMove`: **the differentials of a flattening.**
* `TangleGeneral.Higher.isSmooth_pushMatrix_flattenShear`: **the carried marks are smooth.**
-/

open Set Function HigherBord HigherTangle Matrix
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The shear of the last time** with magnification `a` about the slope `d` along the axis. -/
def flattenShear (a d : ℝ) : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  1 + (Matrix.single (Fin.last (k + n)) (Fin.last (k + n)) a -
    Matrix.single (Fin.last (k + n)) (axisDir k n) (a * d))

/-- Its values: only the last time changes. -/
theorem flattenShear_mulVec (a d : ℝ) (u : Fin (k + (n + 1)) → ℝ) :
    flattenShear a d *ᵥ u = u + Pi.single (Fin.last (k + n))
      (a * (u (Fin.last (k + n)) - d * u (axisDir k n))) := by
  rw [flattenShear, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.single_mulVec,
    Matrix.single_mulVec]
  refine congrArg (u + ·) (funext fun i ↦ ?_)
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · simp only [Pi.sub_apply, update_self, Pi.single_eq_same]
    ring
  · simp [hi]

/-- The other times stay. -/
theorem flattenShear_mulVec_of_ne (a d : ℝ) (u : Fin (k + (n + 1)) → ℝ) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) : (flattenShear a d *ᵥ u) i = u i := by
  simp [flattenShear_mulVec, hi]

variable (hn : 0 < n)
include hn

/-- **Shears about one slope compose.** -/
theorem flattenShear_mul (a b d : ℝ) :
    flattenShear (k := k) (n := n) a d * flattenShear b d = flattenShear (a + b + a * b) d := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  simp only [flattenShear_mulVec, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (axisDir_ne_last hn), add_zero]
  rw [add_assoc, ← Pi.single_add]
  congr 2
  ring

/-- The inverse shear. -/
theorem flattenShear_inv {a : ℝ} (ha : 1 + a ≠ 0) (d : ℝ) :
    (flattenShear (k := k) (n := n) a d)⁻¹ = flattenShear (-a / (1 + a)) d := by
  refine Matrix.inv_eq_right_inv ?_
  rw [flattenShear_mul hn, show a + -a / (1 + a) + a * (-a / (1 + a)) = 0 by field_simp; ring,
    flattenShear]
  simp

/-- So it is a unit. -/
theorem isUnit_flattenShear {a : ℝ} (ha : 1 + a ≠ 0) (d : ℝ) :
    IsUnit (flattenShear (k := k) (n := n) a d) := by
  refine IsUnit.of_mul_eq_one (flattenShear (-a / (1 + a)) d) ?_
  rw [flattenShear_mul hn, show a + -a / (1 + a) + a * (-a / (1 + a)) = 0 by field_simp; ring,
    flattenShear]
  simp

omit hn in
/-- Its entries are smooth in the parameters. -/
theorem isSmooth_flattenShear_entry {l : ℕ} {a d : ExtSimplex l → ℝ}
    (ha : ExtSimplex.IsSmooth a) (hd : ExtSimplex.IsSmooth d) (i j : Fin (k + (n + 1))) :
    ExtSimplex.IsSmooth fun s ↦ flattenShear (a s) (d s) i j := by
  obtain ⟨A, hA, hA'⟩ := ha
  obtain ⟨D, hD, hD'⟩ := hd
  refine ⟨fun w ↦ flattenShear (A w) (D w) i j, ?_, fun s ↦ by simp [hA', hD']⟩
  simp only [flattenShear, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
  refine contDiff_const.add (ContDiff.sub ?_ ?_) <;> split_ifs
  · exact hA
  · exact contDiff_const
  · exact hA.mul hD
  · exact contDiff_const

/-- **Smooth marks carried by the shears are smooth.** -/
theorem isSmooth_pushMatrix_flattenShear {l : ℕ} {a d : ExtSimplex l → ℝ}
    {μ : ExtSimplex l → Mark k n}
    (ha₀ : ∀ s, 0 ≤ a s) (ha : ExtSimplex.IsSmooth a) (hd : ExtSimplex.IsSmooth d)
    (hcov : ∀ i j, ExtSimplex.IsSmooth fun s ↦ (μ s).1 i j)
    (hprod : ∀ i j, ExtSimplex.IsSmooth fun s ↦ (μ s).2.1.1 i j) :
    (∀ i j, ExtSimplex.IsSmooth fun s ↦ ((μ s).pushMatrix (flattenShear (a s) (d s))).1 i j) ∧
      ∀ i j, ExtSimplex.IsSmooth fun s ↦
        ((μ s).pushMatrix (flattenShear (a s) (d s))).2.1.1 i j := by
  have ha' : ExtSimplex.IsSmooth fun s ↦ -a s / (1 + a s) := by
    obtain ⟨A, hA, hA'⟩ := ha
    refine isSmooth_of_contDiffAt fun s₀ ↦
      ⟨fun w ↦ -A w / (1 + A w), ?_, Filter.Eventually.of_forall fun s ↦ by simp [hA']⟩
    exact (hA.neg.contDiffAt).div (contDiff_const.add hA).contDiffAt
      (by rw [hA' s₀]; linarith [ha₀ s₀])
  have hS := isSmooth_flattenShear_entry (k := k) (n := n) ha' hd
  have hne : ∀ s, 1 + a s ≠ 0 := fun s ↦ by linarith [ha₀ s]
  have hsum : ∀ (f : Fin (k + (n + 1)) → ExtSimplex l → ℝ), (∀ c, ExtSimplex.IsSmooth (f c)) →
      ExtSimplex.IsSmooth fun s ↦ ∑ c, f c s := fun f hf ↦ by
    choose G hG hG' using hf
    exact ⟨fun w ↦ ∑ c, G c w, ContDiff.sum fun c _ ↦ hG c, fun s ↦ by simp [hG']⟩
  constructor <;> intro i j
  · simp only [Mark.pushMatrix, if_pos (isUnit_flattenShear hn (hne _) _),
      flattenShear_inv hn (hne _), Matrix.vecMul, dotProduct]
    exact hsum _ fun c ↦ (hcov i c).mul (hS c j)
  · simp only [Mark.pushMatrix, InnerProduct.pushMatrix,
      dif_pos (isUnit_flattenShear hn (hne _) _), flattenShear_inv hn (hne _), Matrix.mul_apply,
      Matrix.transpose_apply]
    exact hsum _ fun c ↦ (hsum _ fun c' ↦ (hS c' i).mul (hprod c' c)).mul (hS c j)

variable {l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (C : FoldStar σ.toPBordSimplex) {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ)
  (h0 : ∀ w, 0 ≤ Λ w) {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

/-- **The differentials of a flattening are shears.** -/
theorem timesMatrix_backMaps_squeezedMove (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    timesMatrix ((squeezedMove σ C hn hΛ h0 hR).backMaps s
        ((positionCoords 0 (k + (n + 1))).symm (0, y)) 0) =
      flattenShear (Λ s.1) (deriv (fun Y ↦ C.shiftedLevel e (Y, s.1))
        ((squeezedMove σ C hn hΛ h0 hR).timesAt s y (axisDir k n))) := by
  set Φ := squeezedMove σ C hn hΛ h0 hR
  set y₀ := Φ.timesAt s y
  let g : ℝ → ℝ := fun Y ↦ C.shiftedLevel e (Y, s.1)
  have hg : HasDerivAt g (deriv g (y₀ (axisDir k n))) (y₀ (axisDir k n)) :=
    (((hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)) _).hasDerivAt
  have he : Φ.invTimesAt s = fun z ↦ z + (Λ s.1 * (z (Fin.last (k + n)) - g (z (axisDir k n)))) •
      (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) := by
    funext z
    rw [invTimesAt_squeezedMove σ C hn hΛ h0 hR]
    ext i
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp [g, FoldStar.shiftedLevel, profileFunction, simplexPoint_val]
    · simp [hi]
  have hd := (hasFDerivAt_id (𝕜 := ℝ) y₀).add
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
      (Fin.last (k + n))).hasFDerivAt (x := y₀)).sub
        (hg.hasFDerivAt.comp y₀ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (axisDir k n)).hasFDerivAt)).const_mul (Λ s.1)
      |>.smul_const (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ))
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [Φ.timesMatrix_backMaps_mulVec, flattenShear_mulVec, he]
  refine (DFunLike.congr_fun hd.fderiv _).trans (funext fun j ↦ ?_)
  rcases eq_or_ne j (Fin.last (k + n)) with rfl | hj
  · simp [g, mul_comm]
  · simp [hj]

end TangleGeneral.Higher

end
