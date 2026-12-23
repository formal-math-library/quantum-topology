import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Proofs.Geometric
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.ProjectiveClass
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Representation
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio

/-!
# The matrices at a corner of a diagram

The matrices of the two regions beside an arc of a diagram have a normal form in the frame of the
arc. The frames of the arcs at a crossing differ by matrices that commute with those of the regions
between them.  In these frames the tetrahedra at a corner have the value of two dilogarithms.

## Main definitions and results

* `KashaevVolumeConjecture.DiagramOctahedra.regionMatrix`
* `KashaevVolumeConjecture.DiagramOctahedra.cornerMatrix`
* `KashaevVolumeConjecture.DiagramOctahedra.CrossingEquation`
* `KashaevVolumeConjecture.DiagramOctahedra.cornerMatrix_mul_eq_smul_one`
* `KashaevVolumeConjecture.DiagramOctahedra.blochWignerHom_cornerSymbol`
-/

noncomputable section

open Diagram Matrix Hyperbolic FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

/-- The matrix of a region of trace `t`, in the frame of an arc beside it. -/
def regionMatrix (t : ℂ) : SL(2, ℂ) := ⟨!![t, -1; 1, 0], by simp [det_fin_two]⟩

/-- The change of frame at a corner, up to a factor. -/
def cornerMatrix (b : Bool) (δ t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bif b then !![-1, δ; -δ, δ * t - 1] else !![δ * t - 1, -δ; δ, -1]

/-- The determinant of a change of frame. -/
theorem det_cornerMatrix (b : Bool) (δ t : ℂ) : (cornerMatrix b δ t).det = δ ^ 2 - δ * t + 1 := by
  cases b <;> simp [cornerMatrix, det_fin_two] <;> ring

/-- Past an overcrossing the change of frame is upper triangular. -/
theorem cornerMatrix_mul_cornerMatrix (δ s t : ℂ) :
    cornerMatrix false δ s * cornerMatrix true δ t =
      !![δ ^ 2 - δ * s + 1, δ ^ 2 * (s - t); 0, δ ^ 2 - δ * t + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerMatrix] <;> ring

/-- The equation of a crossing with the number `δ` whose corners have the traces `t₀`, ..., `t₃`. -/
def CrossingEquation (δ t₀ t₁ t₂ t₃ : ℂ) : Prop :=
  (δ ^ 2 + 1) * (t₀ + t₂ - t₁ - t₃) = δ * (t₀ * t₂ - t₁ * t₃)

/-- The changes of frame round a crossing cancel. -/
theorem cornerMatrix_mul_eq_smul_one {δ t₀ t₁ t₂ t₃ : ℂ} (h : CrossingEquation δ t₀ t₁ t₂ t₃) :
    cornerMatrix false δ t₁ * cornerMatrix true δ t₂ * cornerMatrix false δ t₃ *
      cornerMatrix true δ t₀ = ((δ ^ 2 - δ * t₁ + 1) * (δ ^ 2 - δ * t₃ + 1)) • 1 := by
  have h1 : (δ ^ 2 + 1) * (t₀ + t₂ - t₁ - t₃) = δ * (t₀ * t₂ - t₁ * t₃) := h
  rw [mul_assoc, cornerMatrix_mul_cornerMatrix, cornerMatrix_mul_cornerMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -δ ^ 2 * h1
  · linear_combination -δ * h1

/-- The inverse of the matrix of a region. -/
theorem regionMatrix_inv (t : ℂ) : (regionMatrix t)⁻¹ = ⟨!![0, 1; -1, t], by simp [det_fin_two]⟩ :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (show !![t, -1; 1, 0] * !![0, 1; -1, t] = 1 by
    ext i j
    fin_cases i <;> fin_cases j <;> simp))

/-- The change of frame at a corner commutes with the matrix of the region. -/
theorem cornerMatrix_mul_regionMatrix (b : Bool) (δ t : ℂ) :
    cornerMatrix b δ t * (regionMatrix t).1 = (regionMatrix t).1 * cornerMatrix b δ t := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cornerMatrix, regionMatrix] <;> ring

/-- The matrices of the two regions beside an arc differ by a translation. -/
theorem regionMatrix_mul_inv (s t : ℂ) :
    (regionMatrix s * (regionMatrix t)⁻¹).1 = !![1, s - t; 0, 1] := by
  rw [regionMatrix_inv]
  change !![s, -1; 1, 0] * !![0, 1; -1, t] = !![1, s - t; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- The equation of a crossing is the relation between the matrices of its regions. -/
theorem crossingEquation_iff {δ t₀ t₁ t₂ t₃ : ℂ} : CrossingEquation δ t₀ t₁ t₂ t₃ ↔
    cornerMatrix false δ t₁ * cornerMatrix true δ t₂ *
        (regionMatrix t₂ * (regionMatrix t₃)⁻¹).1 =
      (regionMatrix t₁ * (regionMatrix t₀)⁻¹).1 *
        (cornerMatrix false δ t₁ * cornerMatrix true δ t₂) := by
  rw [cornerMatrix_mul_cornerMatrix, regionMatrix_mul_inv, regionMatrix_mul_inv, CrossingEquation]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination h
  · have h1 := congrFun (congrFun h 0) 1
    simp at h1
    linear_combination h1

/-- The relation at a crossing whose overcrossing strand is beside the base region. -/
theorem base_identity_true (t : ℂ) : cornerMatrix true 1 t * (regionMatrix 2).1 =
    ((regionMatrix 2)⁻¹ * regionMatrix t).1 * cornerMatrix true 1 t := by
  rw [regionMatrix_inv]
  change !![-1, 1; -1, 1 * t - 1] * !![2, -1; 1, 0] =
    !![0, 1; -1, 2] * !![t, -1; 1, 0] * !![-1, 1; -1, 1 * t - 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The relation at a crossing whose undercrossing strand is beside the base region. -/
theorem base_identity_false (t : ℂ) : cornerMatrix false 1 t * (regionMatrix 2).1 =
    (regionMatrix t * (regionMatrix 2)⁻¹).1 * cornerMatrix false 1 t := by
  rw [regionMatrix_inv]
  change !![1 * t - 1, -1; 1, -1] * !![2, -1; 1, 0] =
    !![t, -1; 1, 0] * !![0, 1; -1, 2] * !![1 * t - 1, -1; 1, -1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The matrix of a region fixes its eigenvalues. -/
theorem moebiusAtInfinity_regionMatrix_eq_self {x : ℂ} (hx : x ≠ 0) :
    moebiusAtInfinity (regionMatrix (x + x⁻¹)) (x : OnePoint ℂ) = x :=
  moebiusAtInfinity_coe_of_smul one_ne_zero (one_smul _ _).symm
    (by simpa [regionMatrix] using hx) (by
    simp [regionMatrix]
    field_simp
    ring)

/-- The matrix of trace two fixes one point only. -/
theorem moebiusAtInfinity_regionMatrix_two (y : OnePoint ℂ) :
    moebiusAtInfinity (regionMatrix 2) y = y ↔ y = (1 : ℂ) := by
  induction y using OnePoint.rec with
  | infty =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_infty]
    simp [regionMatrix]
  | coe z =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_coe]
    by_cases hz : z = 0
    · simp [regionMatrix, hz]
    · have h1 : (2 * z + -1) / z = z ↔ z = 1 := by
        rw [div_eq_iff hz, ← sub_eq_zero, ← sub_eq_zero (a := z), ← sq_eq_zero_iff (a := z - 1),
          ← neg_eq_zero]
        ring_nf
      simpa [regionMatrix, hz] using h1

/-- The matrix of the loop round an arc fixes `∞` only. -/
theorem moebiusAtInfinity_mul_inv_eq_self {s t : ℂ} (h : s ≠ t) {y : OnePoint ℂ} :
    moebiusAtInfinity (regionMatrix s * (regionMatrix t)⁻¹) y = y ↔ y = ∞ := by
  have e : ∀ i j, (regionMatrix s * (regionMatrix t)⁻¹) i j = !![1, s - t; 0, 1] i j := fun i j =>
    congrFun (congrFun (regionMatrix_mul_inv s t) i) j
  induction y using OnePoint.rec with
  | infty =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_infty, e, e]
    simp
  | coe z =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e, e, e, e]
    simpa using sub_ne_zero.2 h

/-- A unipotent matrix that commutes with the matrix of trace `2 * ε`. -/
def shearMatrix (ε : ℤˣ) (a : ℂ) : SL(2, ℂ) := ⟨!![1 + a, -(ε * a); ε * a, 1 - a], by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [det_fin_two] <;> ring⟩

/-- These matrices form a group. -/
theorem shearMatrix_add (ε : ℤˣ) (a b : ℂ) :
    shearMatrix ε (a + b) = shearMatrix ε a * shearMatrix ε b :=
  Subtype.ext (show !![1 + (a + b), -(ε * (a + b)); ε * (a + b), 1 - (a + b)] =
      !![1 + a, -(ε * a); ε * a, 1 - a] * !![1 + b, -(ε * b); ε * b, 1 - b] by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp <;> ring)

/-- The change of frame at a corner of a region of trace `2 * ε`. -/
theorem cornerMatrix_eq_smul_shearMatrix {P : PD} {ε : ℤˣ} {δ : ℂ} (h : 1 - ε * δ ≠ 0)
    (d : P.Dart) : (shearMatrix ε (sign d * (ε * δ / (1 - ε * δ)))).1 =
      (ε * δ - 1)⁻¹ • cornerMatrix (P.isOver d) δ (ε + (ε : ℂ)⁻¹) := by
  have h' : (ε * δ - 1 : ℂ) ≠ 0 := fun h1 => h (by linear_combination -h1)
  obtain rfl | rfl := Int.units_eq_one_or ε <;> cases hd : P.isOver d <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [shearMatrix, cornerMatrix, sign, hd] at h h' ⊢ <;>
    field_simp <;> ring

/-- The matrix with the fixed points `x` and `x⁻¹` and the eigenvalues `l` and `1`, up to a factor.
-/
def axisMatrix (x l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![l * x - x⁻¹, 1 - l; l - 1, x - l * x⁻¹]

/-- The determinant of this matrix. -/
theorem det_axisMatrix {x l : ℂ} (hx : x ≠ 0) : (axisMatrix x l).det = l * (x - x⁻¹) ^ 2 := by
  simp only [axisMatrix, det_fin_two_of]
  field_simp
  ring

/-- The change of frame at a corner multiplies the quotient of the eigenvalues. -/
theorem axisMatrix_mul_cornerMatrix {P : PD} {x δ l : ℂ} (hx : x ≠ 0) (h : 1 - δ * x ≠ 0)
    (h' : 1 - δ / x ≠ 0) (d : P.Dart) :
    axisMatrix x l * cornerMatrix (P.isOver d) δ (x + x⁻¹) =
      (bif P.isOver d then δ * x - 1 else δ / x - 1) •
        axisMatrix x (l * ((1 - δ / x) / (1 - δ * x)) ^ sign d) := by
  have h1 : x - δ ≠ 0 := fun h1 => h' (by rw [← sub_eq_zero.1 h1, div_self hx, sub_self])
  have h2 : 1 - x * δ ≠ 0 := mul_comm δ x ▸ h
  cases hd : P.isOver d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [axisMatrix, cornerMatrix, sign, hd] <;> field_simp <;> ring

/-- The tetrahedra at a corner in another frame. -/
theorem cornerSymbol_conj (M Y : SL(2, ℂ)) (p a b : OnePoint ℂ) :
    cornerSymbol (M * Y * M⁻¹) (moebiusAtInfinity M p) (moebiusAtInfinity M a)
      (moebiusAtInfinity M b) = cornerSymbol Y p a b := by
  have key : ∀ (A : SL(2, ℂ)) (c : OnePoint ℂ), PreBloch.tupleSymbol ![moebiusAtInfinity M p,
      moebiusAtInfinity M b, moebiusAtInfinity M a, moebiusAtInfinity (M * A * M⁻¹)
        (moebiusAtInfinity M c)] = PreBloch.tupleSymbol ![p, b, a, moebiusAtInfinity A c] :=
    fun A c => by
      rw [← PreBloch.tupleSymbol_moebius M ![p, b, a, moebiusAtInfinity A c]]
      congr 1
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · simp [moebiusAtInfinity, mul_smul]
  rw [cornerSymbol, cornerSymbol, ← key Y⁻¹, ← key Y]
  simp [mul_assoc]

/-- The Bloch–Wigner function at a corner. -/
theorem blochWignerHom_cornerSymbol {x δ : ℂ} (hx : x ≠ 0) (hδ : δ ≠ 0) (h : δ * x ≠ 1) :
    blochWignerHom (cornerSymbol (regionMatrix (x + x⁻¹)) x (δ⁻¹ : ℂ) ∞) =
      -(Complex.blochWigner (δ * x) + Complex.blochWigner (δ / x)) := by
  have h1 : moebiusAtInfinity (regionMatrix (x + x⁻¹))⁻¹ ∞ = (0 : ℂ) := by
    rw [moebiusAtInfinity, map_inv, inv_smul_eq_iff, Kleinian.toGL_smul_coe]
    simp [regionMatrix]
  have h2 : moebiusAtInfinity (regionMatrix (x + x⁻¹)) (δ⁻¹ : ℂ) =
      ((x + x⁻¹ - δ : ℂ) : OnePoint ℂ) := by
    rw [moebiusAtInfinity, Kleinian.toGL_smul_coe]
    simp [regionMatrix, hδ]
    field_simp
    ring
  have h3 : x - δ⁻¹ ≠ 0 := fun h3 => h (by rw [sub_eq_zero.1 h3, mul_inv_cancel₀ hδ])
  have h4 : PreBloch.crossRatio x ∞ (δ⁻¹ : ℂ) (0 : ℂ) = (1 - (δ * x)⁻¹)⁻¹ := by
    simp only [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
    rw [show 1 - (δ * x)⁻¹ = (x - δ⁻¹) / x by field_simp, inv_div]
    simp
  have h5 : PreBloch.crossRatio x ∞ (δ⁻¹ : ℂ) ((x + x⁻¹ - δ : ℂ) : OnePoint ℂ) = δ / x := by
    have h5 : (x - (x + x⁻¹ - δ)) / (x - δ⁻¹) = δ / x := by
      rw [div_eq_div_iff h3 hx]
      field_simp
      ring
    simpa [PreBloch.crossRatio, PreBloch.det, PreBloch.coord] using h5
  rw [cornerSymbol, map_sub, h1, h2, blochWignerHom_tupleSymbol, blochWignerHom_tupleSymbol]
  simp only [cons_val]
  rw [h4, h5, blochWigner_inv, FurtherTheory.QuadType.blochWigner_one_sub_inv (mul_ne_zero hδ hx)]
  ring

/-- At a corner where two of the points of region and strands agree there are no tetrahedra. -/
theorem cornerSymbol_eq_zero {Y : SL(2, ℂ)} {p a b : OnePoint ℂ} (h : (p = a ∨ p = b) ∨ a = b) :
    cornerSymbol Y p a b = 0 := by
  have key : ∀ c, PreBloch.tupleSymbol ![p, b, a, c] = 0 := fun c =>
    PreBloch.tupleSymbol_of_not_injective fun h1 => by
      rcases h with (rfl | rfl) | rfl
      · exact absurd (h1 (a₁ := 0) (a₂ := 2) rfl) (by decide)
      · exact absurd (h1 (a₁ := 0) (a₂ := 1) rfl) (by decide)
      · exact absurd (h1 (a₁ := 1) (a₂ := 2) rfl) (by decide)
  rw [cornerSymbol, key, key, sub_zero]

/-- At a corner whose region has the trivial matrix there are no tetrahedra. -/
theorem cornerSymbol_one (p a b : OnePoint ℂ) : cornerSymbol 1 p a b = 0 := by
  have h1 : PreBloch.tupleSymbol ![p, b, a, b] = 0 :=
    PreBloch.tupleSymbol_of_not_injective fun h1 =>
      absurd (h1 (a₁ := 1) (a₂ := 3) rfl) (by decide)
  have h2 : PreBloch.tupleSymbol ![p, b, a, a] = 0 :=
    PreBloch.tupleSymbol_of_not_injective fun h1 =>
      absurd (h1 (a₁ := 2) (a₂ := 3) rfl) (by decide)
  have h3 : ∀ y, moebiusAtInfinity 1 y = y := fun y => by simp [moebiusAtInfinity]
  rw [cornerSymbol, inv_one, h3, h3, h1, h2, sub_zero]

end KashaevVolumeConjecture.DiagramOctahedra

end
