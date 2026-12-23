import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Forms

/-!
# Morse forms of the slope classes

A slope pairs rows `R` of the horizontal coordinates with the rows `B` of a framing, and asks the
pairing to be positive where the form is not.  For fixed rows these forms are convex.  If an
aligned form is allowed for each of finitely many slopes, the pairings are positive on the span
of `B`, and then the model with an explicit scale is allowed for all of them, so the straight
segment to it stays in all classes.  Allowed forms are positive on the kernel of `R`.

## Main definitions

* `TangleGeneral.Higher.PairsPositively R B`: the pairing is positive on the span.
* `TangleGeneral.Higher.IsSlopeForm R B H`: the forms allowed by a slope.
* `TangleGeneral.Higher.slopeScale R B`, `slopeModel ε B`: the scale and the model.

## Main results

* `TangleGeneral.Higher.convex_setOf_isSlopeForm`
* `TangleGeneral.Higher.isAlignedForm_slopeModel`, `isSlopeForm_slopeModel`
* `TangleGeneral.Higher.IsAlignedForm.lineMap_slopeModel`: the segment to the model.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The pairing of the products with two lists of rows is positive on the span of the second. -/
def PairsPositively (R B : Matrix (Fin j) (Fin d) ℝ) : Prop :=
  ∀ c, c ≠ 0 → 0 < (R * Bᵀ) *ᵥ c ⬝ᵥ (B * Bᵀ) *ᵥ c

/-- The forms allowed by a slope: the pairing is positive where they are not. -/
def IsSlopeForm (R B : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ u, u ≠ 0 → u ⬝ᵥ H *ᵥ u ≤ 0 → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u

/-- **The allowed forms are convex.** -/
theorem convex_setOf_isSlopeForm (R B : Matrix (Fin j) (Fin d) ℝ) :
    Convex ℝ {H | IsSlopeForm R B H} := by
  intro H hH K hK a b ha hb hab u hu hle
  by_contra hp
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
  exact ((convex_Ioi (0 : ℝ)) (not_le.1 fun h ↦ hp (hH u hu h))
    (not_le.1 fun h ↦ hp (hK u hu h)) ha hb hab :
      (0 : ℝ) < a * (u ⬝ᵥ H *ᵥ u) + b * (u ⬝ᵥ K *ᵥ u)).not_ge hle

variable {R B : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- An allowed form is positive on the kernel of the rows. -/
theorem IsSlopeForm.pos_rows (h : IsSlopeForm R B H) {u : Fin d → ℝ} (hR : R *ᵥ u = 0)
    (hu : u ≠ 0) : 0 < u ⬝ᵥ H *ᵥ u := by
  by_contra hle
  simpa [hR] using h u hu (not_lt.1 hle)

/-- An allowed aligned form makes the pairing positive on the span of independent rows. -/
theorem IsAlignedForm.pairsPositively (hH : IsAlignedForm R B H) (h : IsSlopeForm R B H)
    (hB : IsUnit (B * Bᵀ).det) : PairsPositively R B := fun c hc ↦ by
  have hne : Bᵀ *ᵥ c ≠ 0 := fun h0 ↦ hc (mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 hB) (by rw [← mulVec_mulVec, h0, mulVec_zero, mulVec_zero]))
  simpa only [mulVec_mulVec] using h _ hne (hH.neg c hne).le

/-- A positive pairing makes the rows invertible on the span. -/
theorem PairsPositively.isUnit_det (h : PairsPositively R B) : IsUnit (R * Bᵀ).det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  by_contra hne
  have := h (c - c') (sub_ne_zero.2 hne)
  rw [mulVec_sub, he, sub_self, zero_dotProduct] at this
  exact lt_irrefl _ this

/-- A square is bounded by a positive form and the trace of its inverse. -/
theorem dotProduct_self_le_trace_inv {S : Matrix (Fin j) (Fin j) ℝ} (hS : Sᵀ = S)
    (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x) (b : Fin j → ℝ) :
    b ⬝ᵥ b ≤ S⁻¹.trace * (b ⬝ᵥ S *ᵥ b) := by
  have hu : IsUnit S.det := isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1
    fun x y e ↦ by_contra fun hne ↦ (hpos (x - y) (sub_ne_zero.2 hne)).ne' (by
      rw [mulVec_sub, e, sub_self, dotProduct_zero]))
  have key : ∀ a, b a * b a ≤ S⁻¹ a a * (b ⬝ᵥ S *ᵥ b) := fun a ↦ by
    set x := S⁻¹ *ᵥ Pi.single a 1 with hx
    have hSx : S *ᵥ x = Pi.single a 1 := by
      rw [hx, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hxx : x ⬝ᵥ S *ᵥ x = S⁻¹ a a := by
      rw [hSx, dotProduct_single, mul_one, hx, mulVec_single_one, Matrix.col_apply]
    have hbx : b ⬝ᵥ S *ᵥ x = b a := by rw [hSx, dotProduct_single, mul_one]
    have hxb : x ⬝ᵥ S *ᵥ b = b a := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm, hbx]
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have := congrFun hSx a
      simp [h0] at this
    have hd : 0 < S⁻¹ a a := hxx ▸ hpos x hx0
    set t := -(b a) / S⁻¹ a a with ht
    have h0 : 0 ≤ (b + t • x) ⬝ᵥ S *ᵥ (b + t • x) := by
      rcases eq_or_ne (b + t • x) 0 with e | e
      · simp [e]
      · exact (hpos _ e).le
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hxx, hbx, hxb] at h0
    have hte : t * S⁻¹ a a = -(b a) := by rw [ht, div_mul_cancel₀ _ hd.ne']
    nlinarith [mul_le_mul_of_nonneg_left h0 hd.le]
  calc b ⬝ᵥ b = ∑ a, b a * b a := rfl
    _ ≤ ∑ a, S⁻¹ a a * (b ⬝ᵥ S *ᵥ b) := Finset.sum_le_sum fun a _ ↦ key a
    _ = S⁻¹.trace * (b ⬝ᵥ S *ᵥ b) := by rw [Matrix.trace, Finset.sum_mul]; rfl

/-- The pairing on the span as a symmetric matrix in the products with the rows. -/
def symmPairing (R B : Matrix (Fin j) (Fin d) ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  R * Bᵀ * (B * Bᵀ)⁻¹ + (R * Bᵀ * (B * Bᵀ)⁻¹)ᵀ

/-- **The symmetric pairing is invertible** where the pairing is positive. -/
theorem PairsPositively.isUnit_det_symmPairing (h : PairsPositively R B) :
    IsUnit (symmPairing R B).det := by
  have hB := isUnit_det_mul_transpose h.isUnit_det
  set M := R * Bᵀ * (B * Bᵀ)⁻¹ with hM
  have hMpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x := fun x hx ↦ by
    obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB) x
    have hne : c ≠ 0 := fun h0 ↦ hx (by rw [← hc, h0, mulVec_zero])
    have := h c hne
    rwa [dotProduct_comm, ← hc, hM, mulVec_mulVec, Matrix.mul_assoc (R * Bᵀ),
      nonsing_inv_mul _ hB, Matrix.mul_one]
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun x y e ↦
    by_contra fun hne ↦ ?_)
  have h0 := hMpos _ (sub_ne_zero.2 hne)
  have he : (x - y) ⬝ᵥ symmPairing R B *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, e, sub_self, dotProduct_zero]
  have et : (x - y) ⬝ᵥ Mᵀ *ᵥ (x - y) = (x - y) ⬝ᵥ M *ᵥ (x - y) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [symmPairing, ← hM, add_mulVec, dotProduct_add, et] at he
  linarith

/-- The bound of the products with the rows against the part off the span. -/
def slopeBound (R B : Matrix (Fin j) (Fin d) ℝ) : ℝ :=
  4 * (symmPairing R B)⁻¹.trace ^ 2 * ∑ a, ∑ b, R a b ^ 2

/-- The bound is not negative. -/
theorem slopeBound_nonneg : 0 ≤ slopeBound R B :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The scale of the model for finitely many slopes. -/
def slopeScale {ι : Type*} [Fintype ι] (R : ι → Matrix (Fin j) (Fin d) ℝ)
    (B : Matrix (Fin j) (Fin d) ℝ) : ℝ :=
  (1 + ∑ i, slopeBound (R i) B)⁻¹

/-- The scale is positive. -/
theorem slopeScale_pos {ι : Type*} [Fintype ι] (R : ι → Matrix (Fin j) (Fin d) ℝ)
    (B : Matrix (Fin j) (Fin d) ℝ) : 0 < slopeScale R B :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ slopeBound_nonneg))

/-- The model at a scale: the square of the distance from the span of the rows less the scale
times the squares of the rows. -/
def slopeModel (ε : ℝ) (B : Matrix (Fin j) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - rowProjection B - ε • (Bᵀ * B)

/-- Where the pairing is not positive the products with the rows are small. -/
theorem mulVec_sq_le (h : PairsPositively R B) {u : Fin d → ℝ}
    (hu : R *ᵥ u ⬝ᵥ B *ᵥ u ≤ 0) :
    B *ᵥ u ⬝ᵥ B *ᵥ u ≤ slopeBound R B *
      ((u - rowProjection B *ᵥ u) ⬝ᵥ (u - rowProjection B *ᵥ u)) := by
  have hB := isUnit_det_mul_transpose h.isUnit_det
  set M := R * Bᵀ * (B * Bᵀ)⁻¹ with hM
  set b := B *ᵥ u with hb
  set p := u - rowProjection B *ᵥ u with hp
  set r := R *ᵥ p with hr
  have hRu : R *ᵥ u = M *ᵥ b + r := by
    rw [hr, hp, mulVec_sub, hb, hM, rowProjection]
    simp only [mulVec_mulVec, Matrix.mul_assoc, add_sub_cancel]
  have hMpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x := fun x hx ↦ by
    have hu' := (isUnit_iff_isUnit_det _).2 hB
    obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 hu' x
    have hne : c ≠ 0 := fun h0 ↦ hx (by rw [← hc, h0, mulVec_zero])
    have := h c hne
    rwa [dotProduct_comm, ← hc, hM, mulVec_mulVec, Matrix.mul_assoc (R * Bᵀ),
      nonsing_inv_mul _ hB, Matrix.mul_one]
  have hsymm : ∀ x, x ⬝ᵥ symmPairing R B *ᵥ x = 2 * (x ⬝ᵥ M *ᵥ x) := fun x ↦ by
    have e : x ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [symmPairing, ← hM, add_mulVec, dotProduct_add, e, two_mul]
  have hsq : b ⬝ᵥ M *ᵥ b + b ⬝ᵥ r ≤ 0 := by
    rw [hRu, dotProduct_comm, dotProduct_add] at hu
    exact hu
  have hτ := dotProduct_self_le_trace_inv (S := symmPairing R B)
    (by simp [symmPairing, add_comm]) (fun x hx ↦ by
      rw [hsymm]; exact mul_pos two_pos (hMpos x hx)) b
  rw [hsymm] at hτ
  have hcs : (b ⬝ᵥ r) ^ 2 ≤ (b ⬝ᵥ b) * (r ⬝ᵥ r) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b r
  have hrle := dotProduct_mulVec_self_le R p
  rw [← hr] at hrle
  rcases eq_or_ne b 0 with hb0 | hb0
  · rw [hb0, zero_dotProduct]
    exact mul_nonneg slopeBound_nonneg (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _)
  set T := (symmPairing R B)⁻¹.trace
  have hbb : 0 < b ⬝ᵥ b := dotProduct_self_pos hb0
  have hMb := hMpos b hb0
  have hT : 0 < T := by nlinarith
  have h₁ : b ⬝ᵥ b ≤ 2 * T * -(b ⬝ᵥ r) := by nlinarith
  have h₂ : (b ⬝ᵥ b) * (b ⬝ᵥ b) ≤ (2 * T * -(b ⬝ᵥ r)) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ hbb.le h₁ 2
  have h₃ : (b ⬝ᵥ b) * (b ⬝ᵥ b) ≤ (b ⬝ᵥ b) * (4 * T ^ 2 * (r ⬝ᵥ r)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg T)]
  refine (le_of_mul_le_mul_left h₃ hbb).trans ?_
  exact (mul_le_mul_of_nonneg_left hrle (by positivity)).trans_eq (mul_assoc _ _ _).symm

/-- The values of the model. -/
theorem dotProduct_slopeModel (hB : IsUnit (B * Bᵀ).det) (ε : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ slopeModel ε B *ᵥ u = (u - rowProjection B *ᵥ u) ⬝ᵥ (u - rowProjection B *ᵥ u) -
      ε * (B *ᵥ u ⬝ᵥ B *ᵥ u) := by
  have e : rowProjection B *ᵥ u ⬝ᵥ rowProjection B *ᵥ u = u ⬝ᵥ rowProjection B *ᵥ u := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_rowProjection,
      mulVec_mulVec, rowProjection_mul_self hB, dotProduct_comm]
  have hsq : u ⬝ᵥ Bᵀ *ᵥ (B *ᵥ u) = B *ᵥ u ⬝ᵥ B *ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  simp only [slopeModel, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hsq, sub_dotProduct, e,
    dotProduct_comm (rowProjection B *ᵥ u) u]
  ring

variable {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin j) (Fin d) ℝ} {ε : ℝ}

/-- **The model is allowed by every slope.** -/
theorem isSlopeForm_slopeModel (h : ∀ i, PairsPositively (R i) B) (i : ι)
    (hε : 0 < ε) (hε' : ε ≤ slopeScale R B) : IsSlopeForm (R i) B (slopeModel ε B) := by
  have hB := isUnit_det_mul_transpose (h i).isUnit_det
  intro u hu hle
  by_contra hp
  rw [dotProduct_slopeModel hB] at hle
  have hb := mulVec_sq_le (h i) (not_lt.1 hp)
  have hsum : slopeBound (R i) B ≤ ∑ l, slopeBound (R l) B :=
    Finset.single_le_sum (fun l _ ↦ slopeBound_nonneg) (Finset.mem_univ i)
  set p := u - rowProjection B *ᵥ u with hpdef
  have hp0 : p ≠ 0 := fun e ↦ hp <| by
    set c := (B * Bᵀ)⁻¹ *ᵥ (B *ᵥ u) with hc
    have hu' : u = Bᵀ *ᵥ c := by
      rw [hc, mulVec_mulVec, mulVec_mulVec, ← rowProjection]
      exact sub_eq_zero.1 e
    have hpos := h i c fun h0 ↦ hu (by rw [hu', h0, mulVec_zero])
    simp only [← mulVec_mulVec, ← hu'] at hpos
    exact hpos
  have hpp := dotProduct_self_pos hp0
  have hs : ε * slopeBound (R i) B < 1 := by
    refine (mul_le_mul_of_nonneg_right hε' slopeBound_nonneg).trans_lt ?_
    rw [slopeScale, inv_mul_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ ↦ slopeBound_nonneg)), mul_one]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hε.le, mul_lt_mul_of_pos_right hs hpp]

/-- **The model is aligned for every slope.** -/
theorem isAlignedForm_slopeModel (h : ∀ i, PairsPositively (R i) B) (i : ι)
    (hε : 0 < ε) (hε' : ε ≤ slopeScale R B) : IsAlignedForm (R i) B (slopeModel ε B) := by
  have hB := isUnit_det_mul_transpose (h i).isUnit_det
  have hker : ∀ w, B *ᵥ w = 0 → rowProjection B *ᵥ w = 0 := fun w hw ↦ by
    rw [rowProjection, ← mulVec_mulVec, hw, mulVec_zero]
  refine ⟨?_, fun c w hw ↦ ?_, fun c hc ↦ ?_, fun w hw hw' ↦ ?_,
    fun u hu hu' ↦ (isSlopeForm_slopeModel h i hε hε').pos_rows hu hu'⟩
  · simp [slopeModel, transpose_rowProjection, transpose_mul]
  · simp [slopeModel, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hker w hw, hw, dotProduct_comm,
      dotProduct_mulVec w, ← mulVec_transpose]
  · rw [dotProduct_slopeModel hB, rowProjection, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one, sub_self, zero_dotProduct, zero_sub,
      neg_lt_zero]
    refine mul_pos hε (dotProduct_self_pos fun h0 ↦ hc ?_)
    rw [mulVec_mulVec] at h0
    rw [show c = 0 from mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
      (by rw [h0, mulVec_zero]), mulVec_zero]
  · rw [dotProduct_slopeModel hB, hker w hw, sub_zero, hw, zero_dotProduct, mul_zero, sub_zero]
    exact dotProduct_self_pos hw'

/-- **The segment to the model stays in every class.** -/
theorem IsAlignedForm.lineMap_slopeModel (hH : ∀ i, IsAlignedForm (R i) B H)
    (hH' : ∀ i, IsSlopeForm (R i) B H) (h : ∀ i, PairsPositively (R i) B)
    (hε : 0 < ε) (hε' : ε ≤ slopeScale R B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : ι) :
    IsAlignedForm (R i) B ((1 - t) • H + t • slopeModel ε B) ∧
      IsSlopeForm (R i) B ((1 - t) • H + t • slopeModel ε B) :=
  ⟨convex_setOf_isAlignedForm _ _ (hH i) (isAlignedForm_slopeModel h i hε hε')
      (sub_nonneg.2 ht.2) ht.1 (by ring),
    convex_setOf_isSlopeForm _ _ (hH' i) (isSlopeForm_slopeModel h i hε hε')
      (sub_nonneg.2 ht.2) ht.1 (by ring)⟩

end TangleGeneral.Higher
