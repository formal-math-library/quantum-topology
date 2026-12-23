import Canon.Published.Subfactor.BasisMatrix
import Canon.Subfactor.PimsnerPopa.Sanity

/-!
# Tests for the matrices of left multiplication in a Pimsner–Popa basis

The matrix of `T` sends the coordinates of a column over `M` to those of its image under `T`, and it
determines `T`. For factors of type II₁ the trace is multiplied by the index. For the von Neumann
algebras of a group and of a subgroup of finite index, with the basis of coset representatives, the
translations become monomial matrices; in an example of index two the translation by a reflection
exchanges the two coordinates. A basis with linearly dependent members shows that the image of `1`
need not be `1`.
-/

namespace Published.Subfactor.BasisMatrixSanity

open _root_.Subfactor

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι κ : Type*} [Fintype ι]
  [Fintype κ] {b : ι → H →L[ℂ] H}

/-- The matrix describes left multiplication: it sends the coordinates of a column `v` over `M` to
the coordinates of the column `T v`. -/
theorem sum_basisMatrix_mul_coordinate (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (T : Matrix κ κ M.toStarSubalgebra) (v : κ → M.toStarSubalgebra) (p : κ × ι) :
    ∑ q, (basisMatrix hE hb κ T p q : H →L[ℂ] H) * E (star (b q.2) * v q.1) =
      E (star (b p.2) * (T.mulVec v p.1 : M.toStarSubalgebra)) := by
  have hmem : ∀ i, star (b p.2) * (T p.1 i : H →L[ℂ] H) ∈ M := fun i =>
    mul_mem (star_mem (hb.mem _)) (T p.1 i).2
  rw [Fintype.sum_prod_type]
  have h : ∀ i, ∑ j, (basisMatrix hE hb κ T p (i, j) : H →L[ℂ] H) * E (star (b j) * v i) =
      E (star (b p.2) * (T p.1 i : H →L[ℂ] H) * v i) := fun i =>
    sum_expectation_mul_expectation hE hb (hmem i) (v i).2
  rw [Finset.sum_congr rfl fun i _ => h i, ← hE.map_sum _ fun i _ => mul_mem (hmem i) (v i).2]
  simp only [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    Finset.mul_sum, mul_assoc]

/-- A matrix over `M` is determined by its matrix over `N`. -/
theorem basisMatrix_injective (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) :
    Function.Injective (basisMatrix hE hb κ) := by
  intro S T h
  refine Matrix.ext fun i i' => Subtype.ext ?_
  have key : ∀ (T : Matrix κ κ M.toStarSubalgebra) (j : ι), star (b j) * (T i i' : H →L[ℂ] H) =
      ∑ l, (basisMatrix hE hb κ T (i, j) (i', l) : H →L[ℂ] H) * star (b l) := fun T j =>
    (hb.expansion_right hE (mul_mem (star_mem (hb.mem j)) (T i i').2)).symm
  rw [← hb.expansion (S i i').2, ← hb.expansion (T i i').2]
  exact Finset.sum_congr rfl fun j _ => by rw [key S j, key T j, h]

/-- Over `M` itself, with the basis `1`, the entries of the matrix are unchanged. -/
theorem basisMatrix_one (hb : IsQuasiBasis M id fun _ : Unit => (1 : H →L[ℂ] H))
    (hE : IsExpectation M M id) (T : Matrix κ κ M.toStarSubalgebra) :
    basisMatrix hE hb κ T = T.submatrix Prod.fst Prod.fst := by
  refine Matrix.ext fun p q => Subtype.ext ?_
  change star 1 * (T p.1 q.1 : H →L[ℂ] H) * 1 = (T p.1 q.1 : H →L[ℂ] H)
  rw [star_one, one_mul, mul_one]

/-- The homomorphism is not unital in general: `M` has a basis of two elements over itself, both
equal to `(1 + i) / 2`, and in it the image of `1` is the projection with all entries `1 / 2`. -/
theorem exists_basisMatrix_map_one_ne_one [Nontrivial H] (M : VonNeumannAlgebra H) :
    ∃ (hE : IsExpectation M M id)
      (hb : IsQuasiBasis M id fun _ : Fin 2 => ((1 + Complex.I) / 2 : ℂ) • (1 : H →L[ℂ] H)),
      (∀ p q, (basisMatrix hE hb Unit 1 p q : H →L[ℂ] H) = (2⁻¹ : ℂ) • 1) ∧
        basisMatrix hE hb Unit 1 ≠ 1 := by
  have hc : star ((1 + Complex.I) / 2 : ℂ) * ((1 + Complex.I) / 2) = 2⁻¹ := by
    apply Complex.ext <;> simp <;> norm_num
  have hb : IsQuasiBasis M id fun _ : Fin 2 => ((1 + Complex.I) / 2 : ℂ) • (1 : H →L[ℂ] H) := by
    refine ⟨fun _ => M.smul_mem _ (one_mem M), fun x _ => ?_⟩
    simp only [id_eq, star_smul, star_one, smul_mul_assoc, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_smul]
    rw [mul_comm, hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hE : IsExpectation M M id := ConditionalExpectationSanity.isExpectation_id M
  have h : ∀ p q, (basisMatrix hE hb Unit 1 p q : H →L[ℂ] H) = (2⁻¹ : ℂ) • 1 := by
    intro p q
    change star (((1 + Complex.I) / 2 : ℂ) • (1 : H →L[ℂ] H)) * 1 *
      (((1 + Complex.I) / 2 : ℂ) • (1 : H →L[ℂ] H)) = _
    rw [star_smul, star_one, mul_one, smul_mul_smul_comm, mul_one, hc]
  refine ⟨hE, hb, h, fun h1 => ?_⟩
  have h2 := h ((), 0) ((), 1)
  rw [h1, Matrix.one_apply_ne (by simp)] at h2
  have h3 : (2⁻¹ : ℂ) • (1 : H →L[ℂ] H) = 0 := h2.symm
  simp at h3

end General

section Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}

/-- **The trace is multiplied by the index.** For a Pimsner–Popa basis of a factor `M` of type II₁
over a subfactor `N` of finite index, the sum of the traces of the diagonal entries of the matrix
over `N` is `[M : N]` times that of the matrix over `M`. -/
theorem sum_trace_basisMatrix {n : ℕ} {b : Fin n → H →L[ℂ] H} {κ : Type*} [Fintype κ]
    (hb : IsPimsnerPopaBasis N M τ E b) (T : Matrix κ κ M.toStarSubalgebra) :
    ∑ p, τ (basisMatrix hb.isExpectation hb.isQuasiBasis κ T p p) =
      (VonNeumannAlgebra.jonesIndex N M).toReal * ∑ i, τ (T i i) := by
  have hτ := hb.isTrace
  have hE := hb.isExpectation
  have hq := hb.isQuasiBasis
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : (T i i : H →L[ℂ] H) ∈ M := (T i i).2
  have h : ∀ j, τ (basisMatrix hE hq κ T (i, j) (i, j)) =
      τ (T i i * (b j * star (b j))) := fun j => by
    change τ (E (star (b j) * T i i * b j)) = _
    rw [hb.isConditionalExpectation.map_eq
      (mul_mem (mul_mem (star_mem (hq.mem j)) hT) (hq.mem j)), mul_assoc,
      hτ.mul_comm (star_mem (hq.mem j)) (mul_mem hT (hq.mem j)), mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h j, ← hτ.map_sum _ _ fun j _ =>
    mul_mem hT (mul_mem (hq.mem j) (star_mem (hq.mem j))), ← Finset.mul_sum,
    (PimsnerPopaSanity.sum_mul_star_eq_jonesIndex hb).2, mul_smul_comm, mul_one,
    hτ.map_smul _ hT]

end Subfactor

section Group

open GroupVonNeumann

variable {G : Type*} [Group G]

/-- **Monomial matrices.** Let `G` be the disjoint union of the left cosets `(r j) Λ`. In the basis
of the translations by the `r j`, left multiplication by the translation by `g` is the matrix over
`L(Λ)` whose entry in row `j` and column `l` is the translation by `(r j)⁻¹ g (r l)` if this is an
element of `Λ`, and `0` otherwise. -/
theorem basisMatrix_leftRegular (Λ : Subgroup G) {n : ℕ} (r : Fin n → G)
    (hE : IsExpectation (groupVN Λ) (groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace))
    (hb : IsQuasiBasis (groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace) fun j => leftRegular G (r j))
    (g : G) (j l : Fin n) :
    ((r j)⁻¹ * g * r l ∈ Λ → (basisMatrix hE hb Unit
        (fun _ _ => ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g)⟩)
          ((), j) ((), l) : GroupL2 G →L[ℂ] GroupL2 G) = leftRegular G ((r j)⁻¹ * g * r l)) ∧
      ((r j)⁻¹ * g * r l ∉ Λ → basisMatrix hE hb Unit
        (fun _ _ => ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g)⟩)
          ((), j) ((), l) = 0) := by
  have h : (basisMatrix hE hb Unit
      (fun _ _ => ⟨leftRegular G g, leftRegular_mem_groupVN (Subgroup.mem_top g)⟩)
        ((), j) ((), l) : GroupL2 G →L[ℂ] GroupL2 G) =
      VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
        (leftRegular G ((r j)⁻¹ * g * r l)) := by
    change VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (star (leftRegular G (r j)) * leftRegular G g * leftRegular G (r l)) = _
    rw [star_leftRegular, leftRegular_mul, leftRegular_mul]
  exact ⟨fun hm => h.trans (hE.map_of_mem (leftRegular_mem_groupVN hm)),
    fun hm => Subtype.ext (h.trans (traceExpectation_leftRegular_of_notMem Λ hm))⟩

/-- **A subfactor of index two.** In the affine group of the rational line let `s` be `x ↦ -x`, and
take the Pimsner–Popa basis formed by `1` and the translation by `s` over the orientation-preserving
maps. Left multiplication by the translation by `s` exchanges the two coordinates. -/
theorem basisMatrix_posAffine :
    let s : ℚ ≃ᵃ[ℚ] ℚ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)
    let hb := PimsnerPopaSanity.isPimsnerPopaBasis_posAffine.2.2.2
    basisMatrix hb.isExpectation hb.isQuasiBasis Unit
        (fun _ _ => ⟨leftRegular _ s, leftRegular_mem_groupVN (Subgroup.mem_top s)⟩) =
      Matrix.of fun p q => if p.2 = q.2 then 0 else 1 := by
  intro s hb
  have hs : s * s = 1 := by
    change AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ) *
      AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ) = 1
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hsn : s ∉ posAffine := homothety_neg_one_notMem_posAffine
  have hE := hb.isExpectation
  refine Matrix.ext fun p q => Subtype.ext ?_
  obtain ⟨⟨⟩, j⟩ := p
  obtain ⟨⟨⟩, l⟩ := q
  change VonNeumannAlgebra.traceExpectation (groupVN posAffine) groupTrace
    (star (![1, leftRegular _ s] j) * leftRegular _ s * ![1, leftRegular _ s] l) =
      ((if j = l then 0 else 1 : (groupVN posAffine).toStarSubalgebra) : _ →L[ℂ] _)
  have hss : star (leftRegular _ s) * leftRegular _ s = 1 := by
    rw [star_leftRegular, ← leftRegular_mul, inv_mul_cancel, leftRegular_one]
  have hss' : leftRegular _ s * leftRegular _ s = 1 := by
    rw [← leftRegular_mul, hs, leftRegular_one]
  fin_cases j <;> fin_cases l
  · simpa using traceExpectation_leftRegular_of_notMem posAffine hsn
  · simpa [hss'] using hE.map_one
  · simpa [hss] using hE.map_one
  · simpa [hss] using traceExpectation_leftRegular_of_notMem posAffine hsn

end Group

end Published.Subfactor.BasisMatrixSanity
