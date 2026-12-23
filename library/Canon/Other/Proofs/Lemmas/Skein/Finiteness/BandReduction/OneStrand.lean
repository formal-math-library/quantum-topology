import Canon.Other.Proofs.Lemmas.Skein.Encircling.Loop
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Induction
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.RowShift

/-!
# One loop round one strand

A loop round one straight strand is the strand times the value `-A⁴ - A⁻⁴`: of the two windings
round no other strand both are the straight strand.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- One loop round one strand is its value times the strand. -/
theorem oneStrandValue : OneStrandValue o A := by
  intro x hx φ hφ C L L₀ h h₀
  have hd : |x 0| ≤ 1 / 16 := hx.le
  have hx' : (fun i : Fin 1 => (fun _ : Fin 1 => (0 : ℝ)) i + x 0) = x := by
    funext i
    rw [zero_add, Subsingleton.elim i 0]
  have h' := (holdsInBox_rowShift_loopedRow hφ hd (x := fun _ : Fin 1 => (0 : ℝ))
    (fun _ => by norm_num) {0}).2 (by rwa [hx'])
  have h₀' := (holdsInBox_rowShift_loopedRow hφ hd (x := fun _ : Fin 1 => (0 : ℝ))
    (fun _ => by norm_num) ∅).2 (by rwa [hx'])
  have himg : Finset.univ.image (fun _ : Fin 1 => (0 : ℝ)) = insert 0 ∅ := by simp
  rw [loopedRow, himg] at h' h₀'
  have hstraight : graphSet (fun _ => (0 : ℝ × ℝ)) ∪ lineSet ∅ = lineSet (insert 0 ∅) := by
    ext q
    simp [graphSet, lineSet]
  rw [mk_encircled_eq (isPositiveEmbedding_comp_rowShift hφ hd) A (X := ∅) (by simp)
    (W := L₀) (W' := L₀) (h'.congr (by rw [Finset.set_biUnion_singleton, meridianAt_zero]))
    (h₀'.congr (by simp)) (isWinding_zero 1 (by simp)) (isWinding_zero (-1) (by simp))
    (h₀'.congr (by rw [hstraight]; simp)) (h₀'.congr (by rw [hstraight]; simp)), ← add_smul]
  congr 1
  rw [loopEigen]
  ring

end Canon.Skein.Encircling

end
