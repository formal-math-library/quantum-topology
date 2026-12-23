import Canon.TangleGeneral.Higher.Proofs.Birth.OrthoCoordinates
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthForms
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.BirthDataForms

/-!
# Paths of rows, dual framings and products of births

The rows of a birth have a dual framing: the section orthogonal to their kernel, on which the
slopes pair positively with them.  These dual framings move straight in a convex set, and along
such a line the rows move from given ones to those of a reference matrix on the framing, so that
they always invert it.  A product split along a framing and the kernel of its rows makes these
orthogonal, so in its orthonormal coordinates the slopes pair positively with the rows and the
model of a birth has its formula in product, framing and rows alone.

## Main definitions

* `TangleGeneral.Higher.dualRows E L`: the rows of `E` on a framing.
* `TangleGeneral.Higher.dualFramingPath`, `rowsPath`: the paths of framings and rows.
* `TangleGeneral.Higher.splitProduct L B q`: the product split along framing and kernel.

## Main results

* `TangleGeneral.Higher.rowsPath_mul`, `rowsPath_zero`, `rowsPath_one`: the path of rows.
* `TangleGeneral.Higher.posDef_splitProduct`: the split products are inner products.
* `TangleGeneral.Higher.pairsPositively_orthoBasis`: **the pairings in orthonormal coordinates.**
* `TangleGeneral.Higher.orthoRead_birthModelForm`: **the model in product, framing and rows.**
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The rows of a matrix on a framing. -/
def dualRows (E : Matrix (Fin j) (Fin d) ℝ) (L : Matrix (Fin d) (Fin j) ℝ) :
    Matrix (Fin j) (Fin d) ℝ :=
  (E * L)⁻¹ * E

/-- The straight path of framings. -/
def dualFramingPath (L₀ L₁ : Matrix (Fin d) (Fin j) ℝ) (s : ℝ) : Matrix (Fin d) (Fin j) ℝ :=
  (1 - s) • L₀ + s • L₁

/-- **The path of rows** from given ones to those of `E`, inverting the framings on the way. -/
def rowsPath (E B₀ : Matrix (Fin j) (Fin d) ℝ) (L₀ L₁ : Matrix (Fin d) (Fin j) ℝ) (s : ℝ) :
    Matrix (Fin j) (Fin d) ℝ :=
  dualRows E (dualFramingPath L₀ L₁ s) +
    (1 - s) • (B₀ * (1 - dualFramingPath L₀ L₁ s * dualRows E (dualFramingPath L₀ L₁ s)))

/-- **A product split** along a framing and the kernel of its rows. -/
def splitProduct (L : Matrix (Fin d) (Fin j) ℝ) (B : Matrix (Fin j) (Fin d) ℝ)
    (q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (L * B)ᵀ * q * (L * B) + (1 - L * B)ᵀ * q * (1 - L * B)

section Framings

variable {R E B₀ : Matrix (Fin j) (Fin d) ℝ} {L L₀ L₁ : Matrix (Fin d) (Fin j) ℝ}

/-- Where the rows pair positively on a framing they are independent there. -/
theorem isUnit_det_mul_framing (h : ∀ z, z ≠ 0 → 0 < R *ᵥ (L *ᵥ z) ⬝ᵥ z) :
    IsUnit (R * L).det :=
  (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun x y he ↦ by
    by_contra hne
    refine (h _ (sub_ne_zero.2 hne)).ne' ?_
    rw [mulVec_mulVec, mulVec_sub, he, sub_self, zero_dotProduct])

/-- **The framings on which a slope pairs positively form a convex set.** -/
theorem dualFramingPath_pos (h₀ : ∀ z, z ≠ 0 → 0 < R *ᵥ (L₀ *ᵥ z) ⬝ᵥ z)
    (h₁ : ∀ z, z ≠ 0 → 0 < R *ᵥ (L₁ *ᵥ z) ⬝ᵥ z) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Fin j → ℝ)
    (hz : z ≠ 0) : 0 < R *ᵥ (dualFramingPath L₀ L₁ s *ᵥ z) ⬝ᵥ z := by
  simp only [dualFramingPath, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct,
    smul_dotProduct]
  exact (convex_Ioi (0 : ℝ)) (h₀ z hz) (h₁ z hz) (sub_nonneg.2 hs.2) hs.1 (by ring)

/-- The path of framings starts at the first. -/
theorem dualFramingPath_zero (L₀ L₁ : Matrix (Fin d) (Fin j) ℝ) : dualFramingPath L₀ L₁ 0 = L₀ := by
  simp [dualFramingPath]

/-- It ends at the second. -/
theorem dualFramingPath_one (L₀ L₁ : Matrix (Fin d) (Fin j) ℝ) : dualFramingPath L₀ L₁ 1 = L₁ := by
  simp [dualFramingPath]

/-- The rows of a matrix on a framing invert it. -/
theorem dualRows_mul (h : IsUnit (E * L).det) : dualRows E L * L = 1 := by
  rw [dualRows, Matrix.mul_assoc, nonsing_inv_mul _ h]

variable {s : ℝ} (h : IsUnit (E * dualFramingPath L₀ L₁ s).det)
include h

/-- **On the way the rows invert the framings.** -/
theorem rowsPath_mul : rowsPath E B₀ L₀ L₁ s * dualFramingPath L₀ L₁ s = 1 := by
  rw [rowsPath, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc B₀, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, dualRows_mul h, Matrix.mul_one, sub_self, Matrix.mul_zero,
    smul_zero, add_zero]

omit h

/-- They start at the given rows. -/
theorem rowsPath_zero (h₀ : B₀ * L₀ = 1) : rowsPath E B₀ L₀ L₁ 0 = B₀ := by
  rw [rowsPath, dualFramingPath_zero, sub_zero, one_smul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, h₀, Matrix.one_mul, add_sub_cancel]

/-- They end at the rows of `E`. -/
theorem rowsPath_one (E B₀ : Matrix (Fin j) (Fin d) ℝ) (L₀ L₁ : Matrix (Fin d) (Fin j) ℝ) :
    rowsPath E B₀ L₀ L₁ 1 = dualRows E L₁ := by
  simp [rowsPath, dualFramingPath_one]

end Framings

section Product

variable {L : Matrix (Fin d) (Fin j) ℝ} {B : Matrix (Fin j) (Fin d) ℝ}
  {q : Matrix (Fin d) (Fin d) ℝ}

/-- The values of a split product. -/
theorem dotProduct_splitProduct (L : Matrix (Fin d) (Fin j) ℝ) (B : Matrix (Fin j) (Fin d) ℝ)
    (q : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    x ⬝ᵥ splitProduct L B q *ᵥ y =
      ((L * B) *ᵥ x) ⬝ᵥ q *ᵥ ((L * B) *ᵥ y) +
        (x - (L * B) *ᵥ x) ⬝ᵥ q *ᵥ (y - (L * B) *ᵥ y) := by
  have e : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      x ⬝ᵥ (Mᵀ * q * M) *ᵥ y = (M *ᵥ x) ⬝ᵥ q *ᵥ (M *ᵥ y) := fun M ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Mᵀ, vecMul_transpose]
  rw [splitProduct, add_mulVec, dotProduct_add, e, e, sub_mulVec, sub_mulVec, one_mulVec,
    one_mulVec]

/-- **Split products are inner products.** -/
theorem posDef_splitProduct (hq : q.PosDef) : (splitProduct L B q).PosDef := by
  have hs : qᵀ = q := by simpa [conjTranspose_eq_transpose_of_trivial] using hq.1.eq
  have hq0 : ∀ y, 0 ≤ y ⬝ᵥ q *ᵥ y := fun y ↦ by
    simpa using hq.posSemidef.dotProduct_mulVec_nonneg y
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun {x} hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, splitProduct]
    simp only [transpose_add, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  · simp only [star_trivial, dotProduct_splitProduct]
    rcases eq_or_ne ((L * B) *ᵥ x) 0 with h0 | h0
    · rw [h0, sub_zero, mulVec_zero, dotProduct_zero, zero_add]
      simpa using hq.dotProduct_mulVec_pos hx
    · exact add_pos_of_pos_of_nonneg (by simpa using hq.dotProduct_mulVec_pos h0) (hq0 _)

/-- A product which separates a framing from the kernel of its rows is split along them. -/
theorem splitProduct_eq_self (hBL : B * L = 1) (hq : qᵀ = q)
    (h : ∀ c w, B *ᵥ w = 0 → (L *ᵥ c) ⬝ᵥ q *ᵥ w = 0) : splitProduct L B q = q := by
  refine Matrix.ext_iff_mulVec.2 fun y ↦ dotProduct_eq _ _ fun x ↦ ?_
  have hker : ∀ v, B *ᵥ (v - (L * B) *ᵥ v) = 0 := fun v ↦ by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hBL, Matrix.one_mul, sub_self]
  have e₁ := h (B *ᵥ x) _ (hker y)
  have e₂ : (x - (L * B) *ᵥ x) ⬝ᵥ q *ᵥ (L *ᵥ (B *ᵥ y)) = 0 := by
    rw [dotProduct_comm, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hq,
      dotProduct_comm]
    exact h (B *ᵥ y) _ (hker x)
  rw [mulVec_mulVec] at e₁
  rw [mulVec_mulVec y L B] at e₂
  rw [dotProduct_comm, dotProduct_splitProduct, dotProduct_comm (q *ᵥ y) x]
  conv_rhs => rw [← add_sub_cancel ((L * B) *ᵥ x) x, ← add_sub_cancel ((L * B) *ᵥ y) y]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e₁, e₂]
  ring

variable (hq : q.PosDef) (hBL : B * L = 1)
include hq hBL

/-- The framing in orthonormal coordinates of the split product: the rows invert it there and it
is orthogonal to their kernel. -/
theorem orthoBasis_framing :
    let Q := orthoBasis (splitProduct L B q)
    let N := Qᵀ * splitProduct L B q * L
    B * Q * N = 1 ∧ Nᵀ * (1 - N * (B * Q)) = 0 ∧ Q * N = L := by
  intro Q N
  have hG := posDef_splitProduct (L := L) (B := B) hq
  set G := splitProduct L B q with hGdef
  have hs : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
  have hQ : Q * (Qᵀ * G) = 1 := mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul hG)
  have hQN : Q * N = L := by
    show Q * (Qᵀ * G * L) = L
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  refine ⟨by rw [Matrix.mul_assoc, hQN, hBL], ?_, hQN⟩
  refine Matrix.ext_iff_mulVec.2 fun w ↦ dotProduct_eq _ _ fun c ↦ ?_
  have hker : B *ᵥ (Q *ᵥ ((1 - N * (B * Q)) *ᵥ w)) = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_assoc B Q N, hQN, hBL, Matrix.one_mul, sub_self, zero_mulVec]
  have hNt : Nᵀ = Lᵀ * G * Q := by
    show (Qᵀ * G * L)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  rw [zero_mulVec, zero_dotProduct, ← mulVec_mulVec, hNt, dotProduct_comm, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec c Lᵀ, vecMul_transpose, hGdef, dotProduct_splitProduct]
  have hP : ∀ v, (L * B) *ᵥ v = L *ᵥ (B *ᵥ v) := fun v ↦ (mulVec_mulVec _ _ _).symm
  rw [hP, hP, hker, mulVec_mulVec c B L, hBL, one_mulVec, mulVec_zero, mulVec_zero, dotProduct_zero,
    sub_self, zero_dotProduct, add_zero]

end Product

section Span

variable {B : Matrix (Fin j) (Fin d) ℝ} {N : Matrix (Fin d) (Fin j) ℝ} (hBN : B * N = 1)
  (horth : Nᵀ * (1 - N * B) = 0)
include hBN horth

/-- A section orthogonal to the kernel of rows is that of their span. -/
theorem span_of_section :
    IsUnit (B * Bᵀ).det ∧ Bᵀ * (B * Bᵀ)⁻¹ = N ∧ rowProjection B = N * B := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at horth
  have hN : Bᵀ * (Nᵀ * N) = N := by
    have := congrArg transpose horth
    simp only [transpose_mul, transpose_transpose] at this
    exact (Matrix.mul_assoc _ _ _).symm.trans this.symm
  have h1 : B * Bᵀ * (Nᵀ * N) = 1 := by rw [Matrix.mul_assoc, hN, hBN]
  have hu : IsUnit (B * Bᵀ).det :=
    (isUnit_iff_isUnit_det _).1 ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩
  refine ⟨hu, ?_, ?_⟩
  · rw [inv_eq_right_inv h1, hN]
  · rw [rowProjection, inv_eq_right_inv h1, hN]

end Span

section Model

variable {L : Matrix (Fin d) (Fin j) ℝ} {B : Matrix (Fin j) (Fin d) ℝ}
  {q : Matrix (Fin d) (Fin d) ℝ} (hq : q.PosDef) (hBL : B * L = 1)
include hq hBL

/-- The rows in orthonormal coordinates of the split product are independent, their span is that
of the framing and their dual vectors are those of the framing. -/
theorem orthoBasis_span :
    let Q := orthoBasis (splitProduct L B q)
    IsUnit (B * Q * (B * Q)ᵀ).det ∧ (∀ c, ∃ z, Q *ᵥ ((B * Q)ᵀ *ᵥ c) = L *ᵥ z) ∧
      ∀ b, Q *ᵥ dualRow (B * Q) b = L *ᵥ Pi.single b 1 := by
  intro Q
  obtain ⟨hBN, horth, hQN⟩ := orthoBasis_framing hq hBL
  obtain ⟨hu, hN, -⟩ := span_of_section hBN horth
  refine ⟨hu, fun c ↦ ⟨(B * Q * (B * Q)ᵀ) *ᵥ c, ?_⟩, fun b ↦ ?_⟩
  · conv_rhs => rw [← hQN]
    rw [← hN, ← mulVec_mulVec, mulVec_mulVec _ _ (B * Q * (B * Q)ᵀ), Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one]
  · rw [dualRow, mulVec_mulVec _ (B * Q)ᵀ, hN, mulVec_mulVec, hQN]

/-- **In orthonormal coordinates of the split product** a slope pairs positively with the rows
where it does on the framing. -/
theorem pairsPositively_orthoBasis {R : Matrix (Fin j) (Fin d) ℝ}
    (hR : ∀ z, z ≠ 0 → 0 < R *ᵥ (L *ᵥ z) ⬝ᵥ z) :
    PairsPositively (R * orthoBasis (splitProduct L B q))
      (B * orthoBasis (splitProduct L B q)) := by
  obtain ⟨hBN, horth, hQN⟩ := orthoBasis_framing hq hBL
  set Q := orthoBasis (splitProduct L B q)
  obtain ⟨hu, hN, -⟩ := span_of_section hBN horth
  intro c hc
  have hz : (B * Q * (B * Q)ᵀ) *ᵥ c ≠ 0 := fun e ↦ hc <| by
    have := congrArg ((B * Q * (B * Q)ᵀ)⁻¹ *ᵥ ·) e
    simp only [mulVec_mulVec, mulVec_zero] at this
    rwa [nonsing_inv_mul _ hu, one_mulVec] at this
  convert hR _ hz using 2
  rw [mulVec_mulVec, mulVec_mulVec]
  refine congrArg (fun M ↦ M *ᵥ c) ?_
  set M := B * Q * (B * Q)ᵀ
  conv_rhs => rw [← hQN, ← hN]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul _ hu, Matrix.mul_one]

/-- **The model of a birth in product, framing and rows**: the square of the distance from the
framing along the kernel less the scale times the squares of the rows but the last. -/
theorem orthoRead_birthModelForm (ε : ℝ) (b : Fin j) (y : Fin d → ℝ) :
    let G := splitProduct L B q
    orthoRead G y ⬝ᵥ birthModelForm ε (B * orthoBasis G) (dualRow (B * orthoBasis G) b) *ᵥ
        orthoRead G y =
      (y - (L * B) *ᵥ y) ⬝ᵥ q *ᵥ (y - (L * B) *ᵥ y) -
        ε * (B *ᵥ y ⬝ᵥ B *ᵥ y - (B *ᵥ y) b * (B *ᵥ y) b) := by
  intro G
  obtain ⟨hBN, horth, hQN⟩ := orthoBasis_framing hq hBL
  obtain ⟨hu, -, hP⟩ := span_of_section hBN horth
  have hG := posDef_splitProduct (L := L) (B := B) hq
  set Q := orthoBasis G
  set x := orthoRead G y
  have hQx : Q *ᵥ x = y := orthoLift_orthoRead hG y
  have hBx : (B * Q) *ᵥ x = B *ᵥ y := by rw [← mulVec_mulVec, hQx]
  have hrest : x - rowProjection (B * Q) *ᵥ x = orthoRead G (y - (L * B) *ᵥ y) := by
    rw [hP, ← mulVec_mulVec, hBx, map_sub]
    refine congrArg (x - ·) ?_
    show _ = (Qᵀ * G) *ᵥ ((L * B) *ᵥ y)
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (Qᵀ * G)]
  have hker : (L * B) *ᵥ (y - (L * B) *ᵥ y) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc L B, ← Matrix.mul_assoc B L, hBL,
      Matrix.one_mul, sub_self]
  rw [dotProduct_birthModelForm, dotProduct_slopeModel hu, hrest, orthoRead_dotProduct hG,
    dotProduct_splitProduct, hker, mulVec_zero, dotProduct_zero, sub_zero, hBx,
    mulVec_dualRow hu]
  simp only [single_dotProduct, Pi.single_eq_same]
  ring

end Model

end TangleGeneral.Higher

end
