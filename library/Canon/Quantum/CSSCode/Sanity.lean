import Canon.Quantum.CSSCode
import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Quantum.Stabilizer.Sanity
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tests for CSS codes and their Hamiltonians

The states with zero energy for every term form a space of dimension `2 ^ k`, which ties the
dimension to the quantum code. A code on five qubits with a check of weight `1` has dimension `2`
and distance `2`: stabilizers do not count, and exchanging the two row spaces would give `1`. The
bit-flip code has distance `1`, which only the second of the two kernels detects. The terms are
commuting projections, and the energy of a bit string for `Z` checks alone is its syndrome weight.
The checks generate a stabilizer group, and the distance is the stabilizer distance of this group.
-/

namespace Quantum.CSSCodeTest

open CSSCode

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- Rows of the two matrices meet in an even number of qubits. -/
theorem row_dotProduct_row (a : Fin mX) (b : Fin mZ) : C.HX a ⬝ᵥ C.HZ b = 0 :=
  congrFun (congrFun C.orthogonal a) b

/-- The term of an `X` check kills exactly the vectors that the check fixes. -/
theorem term_inl_eq_zero_iff (a : Fin mX) (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    C.term (.inl a) ψ = 0 ↔ pauliXString (C.HX a) ψ = ψ := by
  simp [term, sub_eq_zero, eq_comm (a := ψ)]

/-- The term of a `Z` check kills exactly the vectors that the check fixes. -/
theorem term_inr_eq_zero_iff (b : Fin mZ) (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    C.term (.inr b) ψ = 0 ↔ pauliZString (C.HZ b) ψ = ψ := by
  simp [term, sub_eq_zero, eq_comm (a := ψ)]

/-- The vectors with zero energy for every term encode `dimension` qubits. -/
theorem finrank_zeroEnergy :
    Module.finrank ℂ (⨅ t, LinearMap.ker (C.term t).toLinearMap :
      Submodule ℂ (EuclideanSpace ℂ (Fin n → ZMod 2))) = 2 ^ C.dimension := by
  rw [dimension, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    finrank_eq_two_pow_of_mem_iff_forall_string_eq_self (fun a => C.HX a) (fun b => C.HZ b)
      (row_dotProduct_row C) _ fun ψ => ?_, Fintype.card_fin]
  · rfl
  · simp [Submodule.mem_iInf, term_inl_eq_zero_iff, term_inr_eq_zero_iff]

/-- Some nonzero vector has zero energy. -/
theorem exists_hamiltonian_eq_zero :
    ∃ ψ : EuclideanSpace ℂ (Fin n → ZMod 2), ψ ≠ 0 ∧ C.hamiltonian ψ = 0 := by
  obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_forall_string_eq_self (fun a => C.HX a) (fun b => C.HZ b)
    (row_dotProduct_row C)
  refine ⟨ψ, h0, ?_⟩
  rw [hamiltonian, sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases t with a | b
  · exact (term_inl_eq_zero_iff C a ψ).2 (hX a)
  · exact (term_inr_eq_zero_iff C b ψ).2 (hZ b)

/-- Every term is an orthogonal projection. -/
theorem isStarProjection_term (t : Fin mX ⊕ Fin mZ) : IsStarProjection (C.term t) := by
  have key : ∀ P : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2),
      P * P = 1 → star P = P → IsStarProjection ((2⁻¹ : ℂ) • (1 - P)) := by
    intro P hP hs
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.ext fun ψ => ?_
      have h : P (P ψ) = ψ := DFunLike.congr_fun hP ψ
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (ψ - P ψ) - P ((2⁻¹ : ℂ) • (ψ - P ψ))) =
        (2⁻¹ : ℂ) • (ψ - P ψ)
      rw [map_smul, map_sub, h]
      module
    · simp only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hs ⊢
      rw [← ContinuousLinearMap.star_eq_adjoint] at hs ⊢
      simp [hs]
  rcases t with a | b
  · exact key _ (pauliXString_mul_self _) (star_pauliXString _)
  · exact key _ (pauliZString_mul_self _) (star_pauliZString _)

/-- Any two terms commute. -/
theorem commute_term (s t : Fin mX ⊕ Fin mZ) : Commute (C.term s) (C.term t) := by
  have key : ∀ P Q : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2),
      Commute P Q → Commute ((2⁻¹ : ℂ) • (1 - P)) ((2⁻¹ : ℂ) • (1 - Q)) := fun P Q h =>
    ContinuousLinearMap.ext fun ψ => by
      have hψ : P (Q ψ) = Q (P ψ) := DFunLike.congr_fun h.eq ψ
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (ψ - Q ψ) - P ((2⁻¹ : ℂ) • (ψ - Q ψ))) =
        (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (ψ - P ψ) - Q ((2⁻¹ : ℂ) • (ψ - P ψ)))
      simp only [map_smul, map_sub, hψ]
      module
  rcases s with a | a <;> rcases t with b | b
  · exact key _ _ (commute_pauliXString _ _)
  · exact key _ _ (commute_pauliXString_pauliZString (row_dotProduct_row C a b))
  · exact key _ _ (commute_pauliXString_pauliZString (row_dotProduct_row C b a)).symm
  · exact key _ _ (commute_pauliZString _ _)

/-- With `Z` checks alone the energy of a bit string is the weight of its syndrome. -/
theorem hamiltonian_single (C : CSSCode n 0 mZ) (y : Fin n → ZMod 2) :
    C.hamiltonian (EuclideanSpace.single y 1) =
      (hammingNorm (C.HZ.mulVec y) : ℂ) • EuclideanSpace.single y 1 := by
  have h1 : ∀ b : Fin mZ, C.term (.inr b) (EuclideanSpace.single y 1) =
      (if C.HZ.mulVec y b ≠ 0 then (1 : ℂ) else 0) • EuclideanSpace.single y 1 := by
    intro b
    change (2⁻¹ : ℂ) • (EuclideanSpace.single y (1 : ℂ) -
        pauliZString (C.HZ b) (EuclideanSpace.single y 1)) =
      (if C.HZ b ⬝ᵥ y ≠ 0 then (1 : ℂ) else 0) • _
    rw [pauliZString_apply_single]
    by_cases h : C.HZ b ⬝ᵥ y = 0
    · simp [h]
    · rw [if_neg h, if_pos h]
      module
  rw [hamiltonian, sum_apply, Fintype.sum_sum_type]
  simp only [h1, Finset.univ_eq_empty, Finset.sum_empty, zero_add, ← Finset.sum_smul]
  simp [hammingNorm, Finset.sum_ite]

/-- Five qubits: the checks `X X X X I`, `I I I I X` and `Z Z Z Z I`. -/
def fiveCode : CSSCode 5 2 1 where
  HX := !![1, 1, 1, 1, 0; 0, 0, 0, 0, 1]
  HZ := !![1, 1, 1, 1, 0]
  orthogonal := by decide

/-- The bit-flip code: the checks `Z Z I` and `I Z Z`. -/
def flipCode : CSSCode 3 0 2 where
  HX := Matrix.of ![]
  HZ := !![1, 1, 0; 0, 1, 1]
  orthogonal := by decide

/-- A code on one qubit that encodes nothing. -/
def trivialCode : CSSCode 1 1 0 where
  HX := !![1]
  HZ := Matrix.of ![]
  orthogonal := by decide

/-- The rows of the first matrix of the five-qubit code are independent. -/
theorem rank_fiveCode_HX : fiveCode.HX.rank = 2 := by
  have h : LinearIndependent (ZMod 2) fiveCode.HX.row :=
    Fintype.linearIndependent_iff.2 (by decide)
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h]
  rfl

/-- The row of the second matrix of the five-qubit code is nonzero. -/
theorem rank_fiveCode_HZ : fiveCode.HZ.rank = 1 := by
  have h : LinearIndependent (ZMod 2) fiveCode.HZ.row :=
    Fintype.linearIndependent_iff.2 (by decide)
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h]
  rfl

/-- The five-qubit code encodes two qubits. -/
theorem dimension_fiveCode : fiveCode.dimension = 2 := by
  rw [dimension, rank_fiveCode_HX, rank_fiveCode_HZ]

/-- It has distance two, although one of its stabilizers has weight one. -/
theorem distance_fiveCode : fiveCode.distance = 2 := by
  refine le_antisymm ?_ ?_
  · have hnot : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∉
        Submodule.span (ZMod 2) (Set.range fiveCode.HX.row) := by
      intro h
      have hsub : Submodule.span (ZMod 2) (Set.range fiveCode.HX.row) ≤
          LinearMap.ker (Matrix.of ![![1, 0, 1, 0, 0]] :
            Matrix (Fin 1) (Fin 5) (ZMod 2)).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp only [SetLike.mem_coe, LinearMap.mem_ker] <;> decide
      exact absurd (LinearMap.mem_ker.1 (hsub h)) (by decide)
    refine le_trans (iInf₂_le (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) (Or.inl ⟨by decide, hnot⟩)) ?_
    exact_mod_cast (by decide : hammingNorm (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) ≤ 2)
  · refine le_iInf₂ fun v hv => ?_
    have hfin : ∀ v : Fin 5 → ZMod 2, hammingNorm v < 2 →
        (fiveCode.HZ.mulVec v = 0 → v = 0 ∨ v = ![0, 0, 0, 0, 1]) ∧
        (fiveCode.HX.mulVec v = 0 → v = 0) := by decide
    by_contra hlt
    have hw : hammingNorm v < 2 := by
      rw [not_le] at hlt
      exact_mod_cast hlt
    rcases hv with ⟨hk, hs⟩ | ⟨hk, hs⟩
    · rcases (hfin v hw).1 hk with rfl | rfl
      · exact hs (zero_mem _)
      · exact hs (Submodule.subset_span ⟨1, rfl⟩)
    · exact hs ((hfin v hw).2 hk ▸ zero_mem _)

/-- The distance of the bit-flip code is one: a single `σᶻ` is a logical operator. -/
theorem distance_flipCode : flipCode.distance = 1 := by
  refine le_antisymm ?_ ?_
  · have hnot : (![1, 0, 0] : Fin 3 → ZMod 2) ∉
        Submodule.span (ZMod 2) (Set.range flipCode.HZ.row) := by
      intro h
      have hsub : Submodule.span (ZMod 2) (Set.range flipCode.HZ.row) ≤
          LinearMap.ker (Matrix.of ![![1, 1, 1]] :
            Matrix (Fin 1) (Fin 3) (ZMod 2)).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp only [SetLike.mem_coe, LinearMap.mem_ker] <;> decide
      exact absurd (LinearMap.mem_ker.1 (hsub h)) (by decide)
    refine le_trans (iInf₂_le (![1, 0, 0] : Fin 3 → ZMod 2) (Or.inr ⟨by decide, hnot⟩)) ?_
    exact_mod_cast (by decide : hammingNorm (![1, 0, 0] : Fin 3 → ZMod 2) ≤ 1)
  · refine le_iInf₂ fun v hv => ?_
    have h0 : v ≠ 0 := by
      rintro rfl
      rcases hv with ⟨-, hs⟩ | ⟨-, hs⟩ <;> exact hs (zero_mem _)
    exact_mod_cast hammingNorm_pos_iff.2 h0

/-- A code that encodes nothing has infinite distance. -/
theorem distance_trivialCode : trivialCode.distance = ⊤ := by
  refine iInf₂_eq_top.2 fun v hv => absurd hv ?_
  rintro (⟨-, hs⟩ | ⟨hk, hs⟩)
  · have hfin : ∀ v : Fin 1 → ZMod 2, v = 0 ∨ v = ![1] := by decide
    rcases hfin v with rfl | rfl
    · exact hs (zero_mem _)
    · exact hs (Submodule.subset_span ⟨0, rfl⟩)
  · have hfin : ∀ v : Fin 1 → ZMod 2, trivialCode.HX.mulVec v = 0 → v = 0 := by decide
    exact hs (hfin v hk ▸ zero_mem _)

/-- The five-qubit code is `4`-sparse. -/
theorem isSparse_fiveCode : fiveCode.IsSparse 4 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- It is not `3`-sparse, its rows having weight four. -/
theorem not_isSparse_fiveCode : ¬ fiveCode.IsSparse 3 :=
  fun h => absurd (h.rowX 0) (by decide)

/-- The bound on the rows of the first matrix matters. -/
theorem not_isSparse_rowX :
    ¬ (⟨!![1, 1], Matrix.of ![], by decide⟩ : CSSCode 2 1 0).IsSparse 1 :=
  fun h => absurd (h.rowX 0) (by decide)

/-- The bound on the rows of the second matrix matters. -/
theorem not_isSparse_rowZ :
    ¬ (⟨Matrix.of ![], !![1, 1], by decide⟩ : CSSCode 2 0 1).IsSparse 1 :=
  fun h => absurd (h.rowZ 0) (by decide)

/-- The bound on the columns of the first matrix matters. -/
theorem not_isSparse_colX :
    ¬ (⟨!![1; 1], Matrix.of ![], by decide⟩ : CSSCode 1 2 0).IsSparse 1 :=
  fun h => absurd (h.colX 0) (by decide)

/-- The bound on the columns of the second matrix matters. -/
theorem not_isSparse_colZ :
    ¬ (⟨Matrix.of ![], !![1; 1], by decide⟩ : CSSCode 1 0 2).IsSparse 1 :=
  fun h => absurd (h.colZ 0) (by decide)

/-- Checks that anticommute do not form a code. -/
theorem not_orthogonal :
    ¬ ∃ C : CSSCode 1 1 1, C.HX = !![1] ∧ C.HZ = !![1] := by
  rintro ⟨C, hX, hZ⟩
  have h := C.orthogonal
  rw [hX, hZ] at h
  exact absurd h (by decide)

/-- The patterns of the products of the checks. -/
def checkSpace : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  (Submodule.span (ZMod 2) (Set.range C.HX.row)).prod
    (Submodule.span (ZMod 2) (Set.range C.HZ.row))

/-- A product of `Z` checks meets a product of `X` checks in an even number of qubits. -/
theorem checkSpace_isotropic : ∀ v ∈ checkSpace C, ∀ w ∈ checkSpace C, v.2 ⬝ᵥ w.1 = 0 := by
  intro v hv w hw
  obtain ⟨-, hz⟩ := hv
  obtain ⟨hx, -⟩ := hw
  generalize v.2 = z at hz ⊢
  generalize w.1 = x at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact (dotProduct_comm _ _).trans (row_dotProduct_row C a b)
    | zero => simp
    | add y y' _ _ h h' => simp [add_dotProduct, h, h']
    | smul c y _ h => simp [smul_dotProduct, h]
  | zero => simp
  | add y y' _ _ h h' => simp [dotProduct_add, h, h']
  | smul c y _ h => simp [dotProduct_smul, h]

open StabilizerTest in
/-- The group generated by the checks. -/
noncomputable def checkGroup : Subgroup (unitary (QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n))) :=
  plainGroup (checkSpace C) (checkSpace_isotropic C)

open StabilizerTest in
/-- The checks are a stabilizer group. -/
theorem isStabilizerGroup_checkGroup : IsStabilizerGroup (checkGroup C) :=
  isStabilizerGroup_plainGroup _ _

open StabilizerTest in
/-- An operator `X(x) Z(z)` is a nontrivial logical operator of the checks exactly when both
patterns pair evenly with the checks and they are not both products of checks. -/
theorem isNontrivialLogical_checkGroup_iff (a : ℕ) (x z : Fin n → ZMod 2) :
    IsNontrivialLogical (checkGroup C) (pauliOp a x z) ↔
      (C.HZ.mulVec x = 0 ∧ C.HX.mulVec z = 0) ∧
        ¬ (x ∈ Submodule.span (ZMod 2) (Set.range C.HX.row) ∧
          z ∈ Submodule.span (ZMod 2) (Set.range C.HZ.row)) := by
  constructor
  · rintro ⟨-, hc, hn⟩
    refine ⟨⟨funext fun b => ?_, funext fun a' => ?_⟩, fun h => hn ?_⟩
    · have := hc _ ⟨(0, C.HZ b), ⟨zero_mem _, Submodule.subset_span ⟨b, rfl⟩⟩, rfl⟩
      rw [commute_pauliOp_iff] at this
      simpa [Matrix.mulVec] using this
    · have := hc _ ⟨(C.HX a', 0), ⟨Submodule.subset_span ⟨a', rfl⟩, zero_mem _⟩, rfl⟩
      rw [commute_pauliOp_iff] at this
      simpa [Matrix.mulVec, dotProduct_comm] using this
    · refine ⟨a, pauliOp 0 x z, ⟨(x, z), h, rfl⟩, ?_⟩
      simp [coe_pauliOp]
  · rintro ⟨⟨hx, hz⟩, hn⟩
    refine ⟨pauliOp_mem _ _ _, ?_, ?_⟩
    · rintro _ ⟨⟨x', z'⟩, ⟨hx', hz'⟩, rfl⟩
      replace hx' : x' ∈ Submodule.span (ZMod 2) (Set.range C.HX.row) := hx'
      replace hz' : z' ∈ Submodule.span (ZMod 2) (Set.range C.HZ.row) := hz'
      rw [commute_pauliOp_iff]
      have h1 : z ⬝ᵥ x' = 0 := by
        induction hx' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a', rfl⟩ := hy
          exact (dotProduct_comm _ _).trans (congrFun hz a')
        | zero => simp
        | add y y' _ _ h h' => simp [dotProduct_add, h, h']
        | smul c y _ h => simp [dotProduct_smul, h]
      have h2 : z' ⬝ᵥ x = 0 := by
        induction hz' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          exact congrFun hx b
        | zero => simp
        | add y y' _ _ h h' => simp [add_dotProduct, h, h']
        | smul c y _ h => simp [smul_dotProduct, h]
      rw [h1, h2, add_zero]
    · rintro ⟨a', _, ⟨⟨x', z'⟩, hv, rfl⟩, h⟩
      have hP : pauliOp a x z = pauliOp a' x' z' := by
        ext1
        rw [h, coe_pauliOp, coe_pauliOp, smul_smul, pow_zero, mul_one]
      rw [pauliOp_eq_iff] at hP
      obtain ⟨-, rfl, rfl⟩ := hP
      exact hn hv

open StabilizerTest in
/-- The distance is the stabilizer distance of the group of the checks. -/
theorem stabilizerDistance_checkGroup : stabilizerDistance (checkGroup C) = C.distance := by
  refine le_antisymm (le_iInf₂ fun v hv => ?_) (le_iInf₂ fun P hP => ?_)
  · rcases hv with ⟨hv, hn⟩ | ⟨hv, hn⟩
    · refine (iInf₂_le (pauliOp 0 v 0) ((isNontrivialLogical_checkGroup_iff C _ _ _).2
        ⟨⟨hv, Matrix.mulVec_zero _⟩, fun h => hn h.1⟩)).trans (le_of_eq ?_)
      simp [weight_pauliOp, hammingNorm]
    · refine (iInf₂_le (pauliOp 0 0 v) ((isNontrivialLogical_checkGroup_iff C _ _ _).2
        ⟨⟨Matrix.mulVec_zero _, hv⟩, fun h => hn h.2⟩)).trans (le_of_eq ?_)
      simp [weight_pauliOp, hammingNorm]
  · obtain ⟨a, x, z, rfl⟩ := (mem_pauliGroup_iff _).mp hP.1
    obtain ⟨⟨hx, hz⟩, hn⟩ := (isNontrivialLogical_checkGroup_iff C _ _ _).1 hP
    rw [weight_pauliOp]
    by_cases h : x ∈ Submodule.span (ZMod 2) (Set.range C.HX.row)
    · refine (iInf₂_le z (Or.inr ⟨hz, fun h' => hn ⟨h, h'⟩⟩)).trans ?_
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => Or.inr hj)
    · refine (iInf₂_le x (Or.inl ⟨hx, h⟩)).trans ?_
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => Or.inl hj)

end Quantum.CSSCodeTest
