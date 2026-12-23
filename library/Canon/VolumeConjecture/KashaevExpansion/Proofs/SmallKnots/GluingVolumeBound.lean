import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Majorant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation

/-!
# A lower bound of the volume of a gluing

The Bloch–Wigner value of a shape in the upper half-plane is the sum of Lobachevsky's function at
the arguments of three fractions of elements of `ℤ[u]`.  Balls bound these arguments, and on an
interval of arguments an affine function bounds Lobachevsky's function below.

## Main definitions

* `VolumeConjecture.Expansion.lobBelow`: a lower bound of Lobachevsky's function.
* `VolumeConjecture.Expansion.GluingData.volumeTest`: the test of a lower bound of the volume.

## Main results

* `VolumeConjecture.Expansion.GluingData.le_sum_blochWigner`
-/

open scoped Real
open Canon (blochWigner lobachevsky)

namespace VolumeConjecture.Expansion

open GridTable

/-- An integer below `2 ^ 30 Λ θ / π` for every `θ` with the given bounds. -/
def lobBelow (I : ℤ × ℤ) : Option ℤ :=
  if 0 ≤ I.1 ∧ I.2 ≤ 2 ^ argPrecision then
    (lobLine (-1) (I.1 / 256).toNat ((I.2 + 255) / 256).toNat).map fun gm =>
      -(gm.1 + (max (gm.2 * I.1) (gm.2 * I.2) + 255) / 256)
  else none

/-- The bound holds. -/
theorem le_lobachevsky_of_inAngle {I : ℤ × ℤ} {θ : ℝ} {l : ℤ} (hI : InAngle I θ)
    (h : lobBelow I = some l) : (l : ℝ) ≤ lobachevsky θ / π * (unit : ℕ) := by
  have hπ := Real.pi_pos
  rw [lobBelow] at h
  split_ifs at h with hb
  obtain ⟨h0, h1⟩ := hb
  obtain ⟨gm, hline, rfl⟩ := Option.map_eq_some_iff.1 h
  set p := (I.1 / 256).toNat
  set q := ((I.2 + 255) / 256).toNat
  set a : ℝ := θ * 256 / π
  have hθ : π * a / 256 = θ := by simp [a]; field_simp
  obtain ⟨hlo, hhi⟩ := hI
  simp only [argPrecision] at hlo hhi h1
  have ha1 : (I.1 : ℝ) ≤ a * 256 := by
    rw [show a * 256 = θ * 2 ^ 16 / π by simp [a]; ring, le_div_iff₀ hπ]
    exact hlo
  have ha2 : a * 256 ≤ I.2 := by
    rw [show a * 256 = θ * 2 ^ 16 / π by simp [a]; ring, div_le_iff₀ hπ]
    exact hhi
  have hI2 : 0 ≤ I.2 := by exact_mod_cast
    (le_trans (by exact_mod_cast h0) (ha1.trans ha2) : (0 : ℝ) ≤ I.2)
  have hpZ : (p : ℤ) * 256 ≤ I.1 := by omega
  have hqZ : I.2 ≤ (q : ℤ) * 256 := by omega
  have hpa : (p : ℝ) ≤ a := by
    have : (p : ℝ) * 256 ≤ I.1 := by exact_mod_cast hpZ
    linarith
  have haq : a ≤ q := by
    have : (I.2 : ℝ) ≤ q * 256 := by exact_mod_cast hqZ
    linarith
  have hs := lobLine_spec hline (by omega) hpa haq
  rw [lobFun, hθ] at hs
  set M := max (gm.2 * I.1) (gm.2 * I.2)
  have hM : (M : ℝ) ≤ ((M + 255) / 256 : ℤ) * 256 := by
    exact_mod_cast (by omega : M ≤ (M + 255) / 256 * 256)
  have hmax : (gm.2 : ℝ) * (a * 256) ≤ M := by
    simp only [M, Int.cast_max, Int.cast_mul]
    rcases le_total 0 (gm.2 : ℝ) with hm | hm
    · exact (mul_le_mul_of_nonneg_left ha2 hm).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left ha1 hm).trans (le_max_left _ _)
  push_cast at hs ⊢
  linarith

namespace GluingData

variable {n : ℕ} {D : GluingData n} {u : ℂ}

/-- The fractions whose arguments are the angles of a tetrahedron. -/
noncomputable def angleFrac (D : GluingData n) (i : Fin n) : Fin 3 → List ℤ × List ℤ :=
  let N := D.flagNum (D.shapeFlag i)
  let M := D.flagDen (D.shapeFlag i)
  ![(N, M), (M, RootData.subElt M N), (RootData.subElt N M, N)]

/-- The test that `π L / 2 ^ 30` is below the volume. -/
noncomputable def volumeTest (D : GluingData n) (L : ℤ) : Bool :=
  decide ((∀ i k, (D.root.eltBall (D.angleFrac i k).2).neZero = true ∧
      (lobBelow (D.root.fracBall (D.angleFrac i k)).argInterval).isSome = true) ∧
    L ≤ ∑ i, ∑ k, (lobBelow (D.root.fracBall (D.angleFrac i k)).argInterval).getD 0)

/-- **A lower bound of the volume.** -/
theorem le_sum_blochWigner (hV : D.IsValid) (hu : D.root.IsRoot u) {L : ℤ}
    (h : D.volumeTest L = true) :
    (L : ℝ) * π / 2 ^ 30 ≤ ∑ i, blochWigner (D.shape u i) := by
  obtain ⟨hang, hL⟩ := of_decide_eq_true h
  set l : Fin n → Fin 3 → ℤ := fun i k =>
    (lobBelow (D.root.fracBall (D.angleFrac i k)).argInterval).getD 0
  have hl : ∀ i k, (l i k : ℝ) ≤
      lobachevsky (fracValue u (D.angleFrac i k)).arg / π * (unit : ℕ) := fun i k => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hang i k).2
    simp only [l, hb, Option.getD_some]
    exact le_lobachevsky_of_inAngle (hu.inAngle_fracBall (hang i k).1) hb
  have hi : ∀ i, ((∑ k, l i k : ℤ) : ℝ) * π / 2 ^ 30 ≤ blochWigner (D.shape u i) := fun i => by
    have him := hV.im_shape_pos hu i
    set N := coeffValue u (D.flagNum (D.shapeFlag i)) with hN
    set M := coeffValue u (D.flagDen (D.shapeFlag i)) with hM
    have hz : D.shape u i = N / M := rfl
    have hN0 : N ≠ 0 := fun e => by simp [hz, e] at him
    have hM0 : M ≠ 0 := fun e => by simp [hz, e] at him
    rw [Canon.IdealTetrahedron.blochWigner_eq_sum_lobachevsky him,
      show 1 / (1 - D.shape u i) = M / (M - N) by rw [hz, one_sub_div hM0, one_div_div],
      show 1 - 1 / D.shape u i = (N - M) / N by rw [hz, one_div_div, one_sub_div hN0],
      hz, div_le_iff₀ (by positivity), Fin.sum_univ_three]
    have h0 := hl i 0
    have h1 := hl i 1
    have h2 := hl i 2
    simp only [angleFrac, fracValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RootData.coeffValue_subElt, ← hN, ← hM, GridTable.unit] at h0 h1 h2
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos] at h0 h1 h2
    push_cast at h0 h1 h2 ⊢
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hi i)
  rw [← Finset.sum_div, ← Finset.sum_mul]
  gcongr
  exact_mod_cast hL

end GluingData

end VolumeConjecture.Expansion
