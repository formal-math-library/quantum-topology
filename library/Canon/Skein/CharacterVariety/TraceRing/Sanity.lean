import Canon.Lemmas.CharacterVariety.GLOneRepresentations
import Canon.Skein.CharacterVariety.TraceRing
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]

/-- `A_{i₀}` has degree `1` relative to `i₀`.
Catalogue: qt-con-degree-grading-on-pn-i-and-mn-pn-i-relative-to-a-chosen-inde. -/
theorem genericMatrix_mem_matrixIndexGrading_one {n : ℕ} {I : Type*} [DecidableEq I] (i₀ : I) :
    TraceAlgebra.genericMatrix R I n i₀ ∈ matrixIndexGrading R n i₀ 1 := fun j k => by
  change IsWeightedHomogeneous (fun x : I × Fin n × Fin n => if x.1 = i₀ then 1 else 0)
    (X (i₀, j, k)) 1
  simpa [TraceAlgebra.genericMatrix] using
    isWeightedHomogeneous_X R (fun x : I × Fin n × Fin n => if x.1 = i₀ then 1 else 0) (i₀, j, k)

/-- `A_i` has degree `0` relative to `i₀ ≠ i`.
Catalogue: qt-con-degree-grading-on-pn-i-and-mn-pn-i-relative-to-a-chosen-inde. -/
theorem genericMatrix_mem_matrixIndexGrading_zero {n : ℕ} {I : Type*} [DecidableEq I] {i i₀ : I}
    (h : i ≠ i₀) : TraceAlgebra.genericMatrix R I n i ∈ matrixIndexGrading R n i₀ 0 := fun j k => by
  change IsWeightedHomogeneous (fun x : I × Fin n × Fin n => if x.1 = i₀ then 1 else 0)
    (X (i, j, k)) 0
  simpa [TraceAlgebra.genericMatrix, h] using
    isWeightedHomogeneous_X R (fun x : I × Fin n × Fin n => if x.1 = i₀ then 1 else 0) (i, j, k)

/-- Non-instance: `A_{i₀}` is not of degree `0` relative to `i₀` (`n = 1`, `R = ℤ`).
Catalogue: qt-con-degree-grading-on-pn-i-and-mn-pn-i-relative-to-a-chosen-inde. -/
theorem genericMatrix_not_mem_matrixIndexGrading_zero :
    TraceAlgebra.genericMatrix ℤ Unit 1 () ∉ matrixIndexGrading ℤ 1 () 0 := fun h => by
  have h0 : IsWeightedHomogeneous (fun x : Unit × Fin 1 × Fin 1 => if x.1 = () then 1 else 0)
    (X ((), 0, 0) : MvPolynomial (Unit × Fin 1 × Fin 1) ℤ) 0 := h 0 0
  have h1 := isWeightedHomogeneous_X ℤ
    (fun x : Unit × Fin 1 × Fin 1 => if x.1 = () then 1 else 0) ((), 0, 0)
  have := h1.inj_right (X_ne_zero _) h0
  simp at this

/-- `S(4) = diag(2, 1/2)`.
Catalogue: qt-not-diagonal-matrix-s-x. -/
theorem shearDiagonal_four :
    (shearDiagonal 4 (by norm_num) : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1 / 2] := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearDiagonal, h]

/-- `S(1) = 1`, the degenerate value.
Catalogue: qt-not-diagonal-matrix-s-x. -/
theorem shearDiagonal_one : shearDiagonal 1 one_pos = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearDiagonal]

variable (R) (G : Type*) [Group G]

/-- `[h] + [h⁻¹]` commutes with every `[g]` in `H_R(G)`.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.of_commute_add_inv (g h : G) :
    Commute (BrumfielHilden.of R G g) (BrumfielHilden.of R G h + BrumfielHilden.of R G h⁻¹) := by
  have key := RingQuot.mkAlgHom_rel R (s := brumfielHildenRel R G) ⟨g, h, rfl, rfl⟩
  simp only [map_mul, map_add] at key
  exact key

/-- The involution sends `[g]` to `[g⁻¹]`.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.involution_of (g : G) :
    BrumfielHilden.involution R G (BrumfielHilden.of R G g) =
      MulOpposite.op (BrumfielHilden.of R G g⁻¹) := by
  change BrumfielHilden.involution R G (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R G g)) = _
  rw [BrumfielHilden.involution, RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]
  rfl

/-- Test (trivial group): `R → H_R(1)` is injective (it is an isomorphism).
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.algebraMap_injective_unit :
    Function.Injective (algebraMap R (BrumfielHilden R Unit)) := fun a b hab => by
  let ε : BrumfielHilden R Unit →ₐ[R] R := RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R R Unit 1, by
    rintro _ _ ⟨g, h, rfl, rfl⟩; rw [mul_comm]⟩
  simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using congrArg ε hab

/-- `R → H_R(1)` is surjective: every `[g]`, `g ∈ 1`, is `1`.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.algebraMap_surjective_unit :
    Function.Surjective (algebraMap R (BrumfielHilden R Unit)) := by
  intro b
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (brumfielHildenRel R Unit) b
  induction a using MonoidAlgebra.induction_on with
  | of g => exact ⟨1, by rw [Subsingleton.elim g 1, map_one, map_one, map_one]⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx; obtain ⟨s, hs⟩ := hy; exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
  | smul r x hx =>
    obtain ⟨s, hs⟩ := hx; exact ⟨r * s, by rw [map_smul, ← hs, Algebra.smul_def, map_mul]⟩

/-- Test (trivial group): `R → H_R(1)` is an isomorphism, `H(1) ≅ R`.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.algebraMap_bijective_unit :
    Function.Bijective (algebraMap R (BrumfielHilden R Unit)) :=
  ⟨algebraMap_injective_unit R, algebraMap_surjective_unit R⟩

/-- Test (trivial group): `H⁺(1) = H(1)`, so `H⁺(1) ≅ R`.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.plusSubmodule_unit : BrumfielHilden.plusSubmodule R Unit = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨r, rfl⟩ := algebraMap_surjective_unit R x
  change ((involution R Unit) (algebraMap R _ r)).unop = algebraMap R _ r
  rw [AlgHom.commutes]
  rfl

/-- In `SL₂`, `A + A⁻¹ = tr(A) · 1` commutes with every matrix.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem sl2_add_inv_commute (A : SL(2, ℤ)) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Commute B ((A : Matrix (Fin 2) (Fin 2) ℤ) + ↑(A⁻¹)) := by
  have h : (A : Matrix (Fin 2) (Fin 2) ℤ) + ↑(A⁻¹) =
      trace (A : Matrix (Fin 2) (Fin 2) ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [trace_fin_two]
    all_goals ring_nf
  rw [h]; exact (Commute.one_right B).smul_right _

/-- Upper unipotent `[[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def traceRingUpperUnipotent : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

/-- Lower unipotent `[[1, 0], [1, 1]] ∈ SL₂(ℤ)`. -/
def traceRingLowerUnipotent : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩

/-- Non-instance: `H_ℤ(SL₂(ℤ))` is not commutative (it maps onto `M₂(ℤ)`), so `I` is not the
commutator ideal.
Catalogue: qt-def-brumfiel-hilden-algebra. -/
theorem BrumfielHilden.not_commute_of : ¬ Commute (BrumfielHilden.of ℤ SL(2, ℤ) traceRingUpperUnipotent)
    (BrumfielHilden.of ℤ SL(2, ℤ) traceRingLowerUnipotent) := fun hc => by
  let φ : BrumfielHilden ℤ SL(2, ℤ) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    RingQuot.liftAlgHom ℤ ⟨MonoidAlgebra.lift ℤ _ _ SpecialLinearGroup.coeMonoidHom, by
      rintro _ _ ⟨g, h, rfl, rfl⟩
      simp only [map_mul, map_add, MonoidAlgebra.lift_of, SpecialLinearGroup.coeMonoidHom_apply]
      exact (sl2_add_inv_commute h _).eq⟩
  have hφ : ∀ g, φ (BrumfielHilden.of ℤ SL(2, ℤ) g) = g := fun g => by
    change φ (RingQuot.mkAlgHom ℤ _ (MonoidAlgebra.of ℤ _ g)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]; rfl
  have h1 := congrArg φ hc.eq
  rw [map_mul, map_mul, hφ, hφ] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp [traceRingUpperUnipotent, traceRingLowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The generators `[g] + [g⁻¹]` lie in `T H_R(G)`.
Catalogue: qt-def-t-h-r-g-trace-subalgebra. -/
theorem BrumfielHilden.add_inv_mem_traceSubalgebra (g : G) :
    BrumfielHilden.of R G g + BrumfielHilden.of R G g⁻¹ ∈ BrumfielHilden.traceSubalgebra R G :=
  Algebra.subset_adjoin ⟨g, rfl⟩

/-- The generators of `T H_R(G)` commute pairwise (the easiest instance of commutativity).
Catalogue: qt-def-t-h-r-g-trace-subalgebra. -/
theorem BrumfielHilden.traceGenerators_commute (g h : G) :
    Commute (BrumfielHilden.of R G g + BrumfielHilden.of R G g⁻¹)
      (BrumfielHilden.of R G h + BrumfielHilden.of R G h⁻¹) :=
  (of_commute_add_inv R G g h).add_left (of_commute_add_inv R G g⁻¹ h)

/-- `[h] + [h⁻¹]` is central in `H_R(G)`. -/
theorem BrumfielHilden.add_inv_mem_center (h : G) :
    BrumfielHilden.of R G h + BrumfielHilden.of R G h⁻¹ ∈
      Subalgebra.center R (BrumfielHilden R G) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (brumfielHildenRel R G) b
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (of_commute_add_inv R G g h).eq
  | add x y hx hy => rw [map_add, add_mul, hx, hy, mul_add]
  | smul r x hx => rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]

/-- `T H_R(G)` is central in `H_R(G)`; in particular it is commutative.
Catalogue: qt-def-t-h-r-g-trace-subalgebra. -/
theorem BrumfielHilden.traceSubalgebra_le_center :
    BrumfielHilden.traceSubalgebra R G ≤ Subalgebra.center R (BrumfielHilden R G) :=
  Algebra.adjoin_le (by rintro _ ⟨g, rfl⟩; exact add_inv_mem_center R G g)

/-- Non-instance: `T H_ℤ(SL₂(ℤ)) ≠ H_ℤ(SL₂(ℤ))` (it is central, `H_ℤ(SL₂(ℤ))` is not commutative).
Catalogue: qt-def-t-h-r-g-trace-subalgebra. -/
theorem BrumfielHilden.traceSubalgebra_ne_top : BrumfielHilden.traceSubalgebra ℤ SL(2, ℤ) ≠ ⊤ :=
  fun h => not_commute_of (Subalgebra.mem_center_iff.1 (traceSubalgebra_le_center ℤ SL(2, ℤ)
    (h ▸ Algebra.mem_top : of ℤ SL(2, ℤ) traceRingUpperUnipotent ∈ traceSubalgebra ℤ SL(2, ℤ))) _).symm

/-- Degenerate case: for the trivial group, `T H_R(1) = H_R(1)`.
Catalogue: qt-def-t-h-r-g-trace-subalgebra. -/
theorem BrumfielHilden.traceSubalgebra_unit : BrumfielHilden.traceSubalgebra R Unit = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (brumfielHildenRel R Unit) b
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [Subsingleton.elim g 1, map_one, map_one]; exact one_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r

/-- Degenerate (trivial character, `<W> ↦ -2`): `J` vanishes at the trivial representation.
Catalogue: qt-con-sikora-s-skein-theoretic-presentation-of-the-sl2-character-r. -/
theorem sikoraIdeal_le_ker_trivial :
    sikoraIdeal R G ≤
      RingHom.ker (aeval fun _ => (-2 : R) : MvPolynomial (ConjClasses G) R →ₐ[R] R) := by
  rw [sikoraIdeal, Ideal.span_le]
  rintro p (rfl | ⟨a, b, rfl⟩) <;> norm_num [RingHom.mem_ker]

/-- `-tr` on conjugacy classes of `SL₂(ℤ)`. -/
def negTraceClass : ConjClasses SL(2, ℤ) → ℤ :=
  Quotient.lift (fun A : SL(2, ℤ) => -trace (A : Matrix (Fin 2) (Fin 2) ℤ)) fun A B h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    simp only [SpecialLinearGroup.coe_mul, neg_inj]
    rw [Matrix.trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- `J` vanishes at the character `<W> ↦ -tr W` of the representation `SL₂(ℤ) ⊆ SL₂(ℂ)`.
Catalogue: qt-con-sikora-s-skein-theoretic-presentation-of-the-sl2-character-r. -/
theorem sikoraIdeal_le_ker_negTrace : sikoraIdeal ℤ SL(2, ℤ) ≤
    RingHom.ker (aeval negTraceClass : MvPolynomial (ConjClasses SL(2, ℤ)) ℤ →ₐ[ℤ] ℤ) := by
  rw [sikoraIdeal, Ideal.span_le]
  rintro p (rfl | ⟨a, b, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_add, map_ofNat, aeval_X]
    change -trace ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) + 2 = 0
    simp
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_add, map_mul, aeval_X]
    change -trace ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) +
      -trace ((a⁻¹ * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) +
      -trace (a : Matrix (Fin 2) (Fin 2) ℤ) * -trace (b : Matrix (Fin 2) (Fin 2) ℤ) = 0
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two]
    simp [trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring

end Skein

namespace TraceAlgebra

variable {R I : Type*} [CommRing R] {n : ℕ}

/-- `lift` on a generator. -/
theorem lift_ι' {B : Type*} [Ring B] [Algebra R B] (b : I → B)
    (t : Cycle I → Subalgebra.center R B) (i : I) :
    lift b t (FreeAlgebra.ι (TraceAlgebra R I) i) = b i :=
  letI := algebraOfCenter t
  FreeAlgebra.lift_ι_apply _ _

/-- `lift` on a trace symbol. -/
theorem lift_algebraMap_tr' {B : Type*} [Ring B] [Algebra R B] (b : I → B)
    (t : Cycle I → Subalgebra.center R B) (w : List I) :
    lift b t (algebraMap _ _ (tr w : TraceAlgebra R I)) = t w :=
  letI := algebraOfCenter t
  ((FreeAlgebra.lift _ b).commutes (tr w)).trans (congrArg Subtype.val (aeval_X t _))

/-- The substitution sends `X_i` to `M_i`.
Catalogue: qt-con-substitution-homomorphism-from-the-trace-ring-t-xi-into-matr. -/
theorem substitution_ι (M : I → Matrix (Fin n) (Fin n) R) (i : I) :
    substitution M (FreeAlgebra.ι (TraceAlgebra R I) i) = M i :=
  lift_ι' _ _ i

/-- The substitution sends `Tr(w)` to the scalar matrix `Tr(M_{w₁} ⋯ M_{w_k})`.
Catalogue: qt-con-substitution-homomorphism-from-the-trace-ring-t-xi-into-matr. -/
theorem substitution_tr (M : I → Matrix (Fin n) (Fin n) R) (w : List I) :
    substitution M (algebraMap _ _ (tr w : TraceAlgebra R I)) =
      Matrix.scalar (Fin n) ((w.map M).prod).trace := by
  rw [substitution, lift_algebraMap_tr']; rfl

/-- Degenerate case: `Tr(1) ↦ n`.
Catalogue: qt-con-substitution-homomorphism-from-the-trace-ring-t-xi-into-matr. -/
theorem substitution_tr_nil (M : I → Matrix (Fin n) (Fin n) R) :
    substitution M (algebraMap _ _ (tr [] : TraceAlgebra R I)) =
      (n : Matrix (Fin n) (Fin n) R) := by
  rw [substitution_tr, List.map_nil, List.prod_nil, Matrix.trace_one, Fintype.card_fin,
    Matrix.scalar_apply, Matrix.diagonal_natCast]

end TraceAlgebra

namespace Matrix

variable {R : Type*}

/-- Over a commutative ring `ı` is the adjugate.
Catalogue: qt-def-adjugate-involution-on-2x2-matrices. -/
theorem adjugateInvolution_eq_adjugate [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    adjugateInvolution A = adjugate A := by
  rw [adjugate_fin_two]; rfl

/-- For `X ∈ SL₂(R)`, `X · ı(X) = 1`, i.e. `ı(X) = X⁻¹`.
Catalogue: qt-def-adjugate-involution-on-2x2-matrices. -/
theorem mul_adjugateInvolution_SL [CommRing R] (A : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) * adjugateInvolution (A : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [adjugateInvolution_eq_adjugate, mul_adjugate, SpecialLinearGroup.det_coe, one_smul]

/-- `ı` is an involution over any ring.
Catalogue: qt-def-adjugate-involution-on-2x2-matrices. -/
theorem adjugateInvolution_involutive [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    adjugateInvolution (adjugateInvolution A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugateInvolution]

/-- `J` swaps the middle coordinates: `J (a, b, c, d)ᵗ = (a, c, b, d)ᵗ`.
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem bullockJ_mulVec [CommRing R] (a b c d : R) :
    bullockJ *ᵥ ![a, b, c, d] = ![a, c, b, d] := by
  ext i; fin_cases i <;> simp [bullockJ, mulVec, dotProduct, Fin.sum_univ_four]

/-- `|J| = -1` (Bullock, proof of Lemma 7).
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem det_bullockJ [CommRing R] : (bullockJ : Matrix (Fin 4) (Fin 4) R).det = -1 := by
  simp [bullockJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- Over `ℤ`, `|J| = -1`, not `1`: `J` is a transposition, not the reversal `(14)(23)`.
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem det_bullockJ_int : (bullockJ : Matrix (Fin 4) (Fin 4) ℤ).det = -1 := by
  simp [bullockJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- `M(A) J M(B)ᵗ` has entries `tr(Aᵢ Bⱼ)` (Bullock, proof of Lemma 6).
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem entryRowMatrix_bullockJ [CommRing R] (A B : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    (entryRowMatrix A * bullockJ * (entryRowMatrix B)ᵀ : Matrix (Fin 4) (Fin 4) R) i j =
      trace (A i * B j) := by
  simp [entryRowMatrix, bullockJ, Matrix.mul_apply, Fin.sum_univ_four, trace_fin_two]
  ring

/-- `tr(Aᵢ Bⱼ) - tr(Aᵢ) tr(Bⱼ)` is the `(i, j)` entry of `-M(A) J J* M(B)ᵗ` (Bullock, Lemma 6).
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem entryRowMatrix_bullockJ_bullockJStar [CommRing R] (A B : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    trace (A i * B j) - trace (A i) * trace (B j) =
      -(entryRowMatrix A * bullockJ * bullockJStar * (entryRowMatrix B)ᵀ :
        Matrix (Fin 4) (Fin 4) R) i j := by
  simp [entryRowMatrix, bullockJ, bullockJStar, Matrix.mul_apply, Fin.sum_univ_four,
    trace_fin_two]
  ring

/-- The second row entry of `M(A)` is `βᵢ`, the third `γᵢ`.
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem entryRowMatrix_apply_one_two (A : Fin 4 → Matrix (Fin 2) (Fin 2) R) (i : Fin 4) :
    entryRowMatrix A i 1 = A i 0 1 ∧ entryRowMatrix A i 2 = A i 1 0 := ⟨rfl, rfl⟩

/-- `M(A) J* M(Bᵗ)ᵗ` has entries `tr(Aᵢ ı(Bⱼ))` (so `2 det Aᵢ` on the diagonal for `B = A`).
Catalogue: qt-not-the-matrices-m-ai-j-j-and-the-c-ij-determinant-notation. -/
theorem entryRowMatrix_bullockJStar [CommRing R] (A : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    (entryRowMatrix A * bullockJStar * (entryRowMatrix fun l => (A l)ᵀ)ᵀ :
      Matrix (Fin 4) (Fin 4) R) i j =
      trace (A i * adjugateInvolution (A j)) := by
  simp [entryRowMatrix, bullockJStar, adjugateInvolution, Matrix.mul_apply, Fin.sum_univ_four,
    trace_fin_two, Fin.sum_univ_two]
  ring

end Matrix

namespace AlgebraicGeometry.Scheme

/-- Agreement: every point of a reduced scheme is reduced.
Catalogue: qt-def-reduced-point. -/
theorem isReducedAt_of_isReduced (X : Scheme) [IsReduced X] (x : X) : X.IsReducedAt x :=
  show _root_.IsReduced (X.presheaf.stalk x) from inferInstance

/-- Non-instance: no point of `Spec ℤ/4` is reduced (`2` is a non-zero nilpotent of the stalk).
Catalogue: qt-def-reduced-point. -/
theorem not_isReducedAt_zmod_four (x : PrimeSpectrum (ZMod 4)) :
    ¬ (Spec (CommRingCat.of (ZMod 4))).IsReducedAt x := fun h => by
  have : _root_.IsReduced ((Spec (CommRingCat.of (ZMod 4))).presheaf.stalk x) := h
  have hl : _root_.IsReduced (Localization.AtPrime x.asIdeal) :=
    isReduced_of_injective (Spec.stalkIso (CommRingCat.of (ZMod 4)) x).inv.hom
      (Spec.stalkIso (CommRingCat.of (ZMod 4)) x).symm.commRingCatIsoToRingEquiv.injective
  have hsq : (2 : ZMod 4) ^ 2 = 0 := by decide
  have h2 : (2 : ZMod 4) ∈ x.asIdeal :=
    x.isPrime.mem_of_pow_mem 2 (by rw [hsq]; exact zero_mem _)
  have h0 := hl.eq_zero (algebraMap (ZMod 4) (Localization.AtPrime x.asIdeal) 2)
    ⟨2, by rw [← map_pow, hsq, map_zero]⟩
  obtain ⟨⟨m, hm⟩, hm2⟩ := (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl _ _).1 h0
  have hcases : ∀ m : ZMod 4, m * 2 = 0 → m = 0 ∨ m = 2 := by decide
  rcases hcases m hm2 with rfl | rfl
  · exact hm (zero_mem _)
  · exact hm h2

/-- The generic point `(0)` of `Spec ℤ` has a reduced stalk (`ℚ`) and is not closed, so it
is not a reduced (closed) point.
Catalogue: qt-def-reduced-point. -/
theorem isReducedAt_and_not_isReducedClosedPoint_int :
    (Spec (CommRingCat.of ℤ)).IsReducedAt (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∧
      ¬ (Spec (CommRingCat.of ℤ)).IsReducedClosedPoint
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) := by
  refine ⟨isReducedAt_of_isReduced _ _, fun h => Int.not_isField ?_⟩
  exact Ring.isField_iff_maximal_bot.2 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)).1 h.1)

/-- The point of `Spec ℚ` is a reduced point (closed, with stalk `ℚ`).
Catalogue: qt-def-reduced-point. -/
theorem isReducedClosedPoint_rat (x : PrimeSpectrum ℚ) :
    (Spec (CommRingCat.of ℚ)).IsReducedClosedPoint x := by
  refine ⟨(PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2 ?_, isReducedAt_of_isReduced _ _⟩
  rw [Ideal.eq_bot_of_prime x.asIdeal]
  exact Ideal.bot_isMaximal

/-- The closed point `(p)` of `Spec ℤ`, `p` prime, is a reduced point (stalk `ℤ_(p)`), on a scheme
that also has a non-closed point, the generic point `(0)`.
Catalogue: qt-def-reduced-point. -/
theorem isReducedClosedPoint_int_prime (p : ℕ) [Fact p.Prime] :
    (Spec (CommRingCat.of ℤ)).IsReducedClosedPoint ⟨Ideal.span {(p : ℤ)}, by
      have hp : p.Prime := Fact.out
      refine (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2
        ⟨Int.natCast_ne_zero.2 hp.ne_zero, fun h => hp.ne_one ?_, fun a b h => ?_⟩
      · simpa using Int.isUnit_iff_natAbs_eq.1 h
      · rw [Int.natCast_dvd, Int.natAbs_mul] at h
        exact (hp.dvd_mul.1 h).imp Int.natCast_dvd.2 Int.natCast_dvd.2⟩ := by
  refine ⟨(PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ?_, isReducedAt_of_isReduced _ _⟩
  refine Ideal.IsPrime.isMaximal (PrimeSpectrum.isPrime _) ?_
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero

/-- Non-instance: the (closed) point of `Spec ℤ/4` is not a reduced point.
Catalogue: qt-def-reduced-point. -/
theorem not_isReducedClosedPoint_zmod_four (x : PrimeSpectrum (ZMod 4)) :
    ¬ (Spec (CommRingCat.of (ZMod 4))).IsReducedClosedPoint x := fun h =>
  not_isReducedAt_zmod_four x h.2

end AlgebraicGeometry.Scheme

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

omit [IsAlgClosed k] in
/-- Membership in `R(Γ, G)^G` is invariance under every `g ∈ G`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem mem_invariants_iff (f : RepresentationAlgebra Γ G) :
    f ∈ RepresentationAlgebra.invariants Γ G ↔ ∀ g : G, RepresentationAlgebra.conj Γ G g f = f := by
  simp only [RepresentationAlgebra.invariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply]

omit [IsAlgClosed k] in
/-- `conj g` acts on the universal matrix by `x^γ ↦ g x^γ g⁻¹`. -/
theorem conj_universalMatrix (g : G) (γ : Γ) :
    (RepresentationAlgebra.universalMatrix (G := G) γ).map (RepresentationAlgebra.conj Γ G g) =
      ((g : GL n k) : Matrix n n k).map (algebraMap k _) * RepresentationAlgebra.universalMatrix γ *
        (((g : GL n k)⁻¹ : GL n k) : Matrix n n k).map (algebraMap k _) := by
  ext i j
  simp only [Matrix.map_apply, RepresentationAlgebra.universalMatrix, of_apply,
    RepresentationAlgebra.conj, RepresentationAlgebra.lift]
  exact (aeval_X _ (γ, i, j)).trans rfl

omit [IsAlgClosed k] in
/-- `conj g` fixes the scalar matrices with entries in `k`. -/
theorem conj_map_algebraMap (g : G) (A : Matrix n n k) :
    (A.map (algebraMap k (RepresentationAlgebra Γ G))).map (RepresentationAlgebra.conj Γ G g) =
      A.map (algebraMap k _) := by
  ext i j
  exact (RepresentationAlgebra.conj Γ G g).commutes (A i j)

omit [IsAlgClosed k] in
/-- The trace function `tr x^γ` is conjugation invariant, so it lies in `R(Γ, G)^G`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem trace_universalMatrix_mem_invariants (γ : Γ) :
    (RepresentationAlgebra.universalMatrix (G := G) γ).trace ∈
      RepresentationAlgebra.invariants Γ G := by
  refine (mem_invariants_iff Γ G _).2 fun g => ?_
  rw [AddMonoidHom.map_trace, conj_universalMatrix, Matrix.trace_mul_cycle, ← Matrix.map_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]

omit [IsAlgClosed k] in
/-- `R(1, G) = k`: every element is a scalar. -/
theorem algebraMap_surjective_unit :
    Function.Surjective (algebraMap k (RepresentationAlgebra Unit G)) := by
  have key : Ideal.Quotient.mkₐ k (repRelations Unit G) = (Algebra.ofId k _).comp
      (aeval fun x : Unit × n × n => (1 : Matrix n n k) x.2.1 x.2.2) := by
    refine MvPolynomial.algHom_ext fun ⟨u, i, j⟩ => ?_
    rw [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩))
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, (DFunLike.congr_fun key p).symm⟩

omit [IsAlgClosed k] in
/-- Degenerate case: for the trivial group every element of `R(1, G) = k` is invariant.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem invariants_unit : RepresentationAlgebra.invariants Unit G = ⊤ :=
  eq_top_iff.2 fun y _ => by
    obtain ⟨c, rfl⟩ := algebraMap_surjective_unit G y
    exact (mem_invariants_iff Unit G _).2 fun g => AlgHom.commutes _ c

omit [IsAlgClosed k] in
/-- Action law: `conj (g h) = conj h ∘ conj g` (pull-back of functions reverses the order).
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_mul (g h : G) : RepresentationAlgebra.conj Γ G (g * h) =
    (RepresentationAlgebra.conj Γ G h).comp (RepresentationAlgebra.conj Γ G g) := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
  change (RepresentationAlgebra.universalMatrix γ).map (RepresentationAlgebra.conj Γ G (g * h)) i j
    = ((RepresentationAlgebra.universalMatrix γ).map (RepresentationAlgebra.conj Γ G g)).map
      (RepresentationAlgebra.conj Γ G h) i j
  rw [conj_universalMatrix Γ G (g * h), conj_universalMatrix Γ G g, ← AlgHom.mapMatrix_apply,
    map_mul, map_mul]
  simp only [AlgHom.mapMatrix_apply, conj_map_algebraMap, conj_universalMatrix]
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.map_mul,
    Matrix.map_mul]
  simp only [Matrix.mul_assoc]

omit [IsAlgClosed k] in
/-- `conj 1` is the identity.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_one : RepresentationAlgebra.conj Γ G 1 = AlgHom.id k _ := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
  change (RepresentationAlgebra.universalMatrix γ).map (RepresentationAlgebra.conj Γ G 1) i j =
    RepresentationAlgebra.universalMatrix (G := G) γ i j
  rw [conj_universalMatrix, OneMemClass.coe_one, inv_one, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

omit [IsAlgClosed k] in
/-- Dictionary (right action): `conj g⁻¹ ∘ conj g = id`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_inv_comp_conj (g : G) :
    (RepresentationAlgebra.conj Γ G g⁻¹).comp (RepresentationAlgebra.conj Γ G g) =
      AlgHom.id k _ := by
  rw [← conj_mul, mul_inv_cancel, conj_one]

omit [IsAlgClosed k] in
/-- Dictionary: `f` is fixed by `conj g⁻¹` iff by `conj g`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem conj_inv_apply_eq_iff (g : G) (f : RepresentationAlgebra Γ G) :
    RepresentationAlgebra.conj Γ G g⁻¹ f = f ↔ RepresentationAlgebra.conj Γ G g f = f := by
  have h1 := DFunLike.congr_fun (conj_inv_comp_conj Γ G g) f
  have h2 := DFunLike.congr_fun (conj_inv_comp_conj Γ G g⁻¹) f
  rw [inv_inv] at h2
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
  constructor
  · intro h; rw [h] at h2; exact h2
  · intro h; rw [h] at h1; exact h1

omit [IsAlgClosed k] in
/-- `R(Γ, G)^G` does not depend on the handedness: it is also the ring fixed by every `conj g⁻¹`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem mem_invariants_iff_inv (f : RepresentationAlgebra Γ G) :
    f ∈ RepresentationAlgebra.invariants Γ G ↔
      ∀ g : G, RepresentationAlgebra.conj Γ G g⁻¹ f = f := by
  rw [mem_invariants_iff]
  exact forall_congr' fun g => (conj_inv_apply_eq_iff Γ G g f).symm

omit [IsAlgClosed k] in
/-- Non-instance: `x^γ_{01}` (`Γ = ℤ`, `γ = 1`, `G = GL₂`) is not in `R(Γ, G)^G`. At the point
`γ ↦ [[1, 1], [0, 1]]` it takes the value `1`, its conjugate by `[[0, 1], [1, 0]]` the value `0`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem universalMatrix_zero_one_not_mem_invariants :
    (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
      (Multiplicative.ofAdd (1 : ℤ))) 0 1 ∉
      RepresentationAlgebra.invariants (Multiplicative ℤ) ⊤ := fun h => by
  let u : GL (Fin 2) k := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩
  let s : GL (Fin 2) k := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two],
    by simp [one_fin_two]⟩
  let ρ : Multiplicative ℤ →* points (⊤ : Subgroup (GL (Fin 2) k)) k :=
    (toPoints ⊤).comp (zpowersHom _ ⟨u, Subgroup.mem_top u⟩)
  let φ := RepresentationAlgebra.lift ρ
  have hU : (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
      (Multiplicative.ofAdd (1 : ℤ))).map φ = !![1, 1; 0, 1] := by
    ext i j
    simp only [Matrix.map_apply, RepresentationAlgebra.universalMatrix, of_apply, φ,
      RepresentationAlgebra.lift]
    refine (aeval_X _ _).trans ?_
    simp only [ρ, u, toPoints, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    fin_cases i <;> fin_cases j <;> rfl
  have hk : ∀ A : Matrix (Fin 2) (Fin 2) k,
      (A.map (algebraMap k (RepresentationAlgebra (Multiplicative ℤ)
        (⊤ : Subgroup (GL (Fin 2) k))))).map φ = A := fun A => by
    ext i j; exact φ.commutes (A i j)
  have h1 := congrArg φ (((mem_invariants_iff _ _ _).1 h) ⟨s, Subgroup.mem_top s⟩)
  have h2 := congrFun (congrFun (congrArg (AlgHom.mapMatrix φ)
    (conj_universalMatrix (Multiplicative ℤ) ⊤ ⟨s, Subgroup.mem_top s⟩
      (Multiplicative.ofAdd (1 : ℤ)))) 0) 1
  simp only [map_mul, AlgHom.mapMatrix_apply, hk, hU, Matrix.map_apply] at h2
  rw [h2] at h1
  have h3 : φ (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
      (Multiplicative.ofAdd (1 : ℤ)) 0 1) = 1 := by
    simpa using congrFun (congrFun hU 0) 1
  rw [h3] at h1
  simp [s, Matrix.mul_apply, Fin.sum_univ_two] at h1

omit [IsAlgClosed k] in
/-- Every `ρ` is reduced when `R(Γ, G)` is reduced.
Catalogue: qt-def-reduced-representation. -/
theorem isReducedRep_of_isReduced [_root_.IsReduced (RepresentationAlgebra Γ G)] (ρ : Γ →* G) :
    IsReducedRep ρ := by
  have : ∀ (p : Ideal (RepresentationAlgebra Γ G)) [p.IsPrime],
      _root_.IsReduced (CommRingCat.of (Localization.AtPrime p)) := fun p _ => by
    dsimp; infer_instance
  unfold IsReducedRep AlgebraicGeometry.Scheme.IsReducedAt
  exact isReduced_of_injective (AlgebraicGeometry.Spec.stalkIso _ _).hom.hom
    (AlgebraicGeometry.Spec.stalkIso _ _).commRingCatIsoToRingEquiv.injective

omit [IsAlgClosed k] in
/-- The point `ker(R(Γ, G) → k)` of `ρ` is closed: the kernel of a map onto `k` is maximal.
Catalogue: qt-def-reduced-representation. -/
theorem isClosed_repPoint (ρ : Γ →* G) :
    IsClosed ({(⟨RingHom.ker (RepresentationAlgebra.lift ((toPoints G).comp ρ)),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum (RepresentationAlgebra Γ G))} :
        Set (PrimeSpectrum (RepresentationAlgebra Γ G))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, AlgHom.commutes _ c⟩)

omit [IsAlgClosed k] in
/-- `ρ` is reduced iff its point of `Spec R(Γ, G)` is a reduced closed point.
Catalogue: qt-def-reduced-representation. -/
theorem isReducedRep_iff_isReducedClosedPoint (ρ : Γ →* G) :
    IsReducedRep ρ ↔ AlgebraicGeometry.Scheme.IsReducedClosedPoint
      (AlgebraicGeometry.Spec (CommRingCat.of (RepresentationAlgebra Γ G)))
      (⟨RingHom.ker (RepresentationAlgebra.lift ((toPoints G).comp ρ)),
        RingHom.ker_isPrime _⟩ : PrimeSpectrum (RepresentationAlgebra Γ G)) :=
  ⟨fun h => ⟨isClosed_repPoint Γ G ρ, h⟩, And.right⟩

/-- Degenerate case: every representation of the trivial group is reduced
(`R(1, G) = k`).
Catalogue: qt-def-reduced-representation. -/
theorem isReducedRep_unit (ρ : Unit →* G) : IsReducedRep ρ := by
  have key : Ideal.Quotient.mkₐ k (repRelations Unit G) = (Algebra.ofId k _).comp
      (aeval fun x : Unit × n × n => (1 : Matrix n n k) x.2.1 x.2.2) := by
    refine MvPolynomial.algHom_ext fun ⟨u, i, j⟩ => ?_
    rw [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩))
  have : _root_.IsReduced (RepresentationAlgebra Unit G) := ⟨fun y hy => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp : Ideal.Quotient.mk _ p = algebraMap k (RepresentationAlgebra Unit G)
        (aeval (fun x : Unit × n × n => (1 : Matrix n n k) x.2.1 x.2.2) p) :=
      DFunLike.congr_fun key p
    rw [hp] at hy ⊢
    rcases subsingleton_or_nontrivial (RepresentationAlgebra Unit G) with hs | hs
    · exact Subsingleton.elim _ _
    · obtain ⟨m, hm⟩ := hy
      rw [← map_pow, map_eq_zero_iff _ (algebraMap k _).injective] at hm
      rw [IsReduced.eq_zero _ ⟨m, hm⟩, map_zero]⟩
  exact isReducedRep_of_isReduced Unit G ρ

end Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

/-- The classifying map of `g·ρ` is that of `ρ` after `conj g`: `lift (g·ρ) = lift ρ ∘ conj g`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem lift_toPoints_comp_repConj (g : G) (ρ : Γ →* G) :
    RepresentationAlgebra.lift ((toPoints G).comp (repConj g ρ)) =
      (RepresentationAlgebra.lift ((toPoints G).comp ρ)).comp
        (RepresentationAlgebra.conj Γ G g) := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
  have hU : (RepresentationAlgebra.universalMatrix (G := G) γ).map
      (RepresentationAlgebra.lift ((toPoints G).comp ρ)) = ((ρ γ : GL n k) : Matrix n n k) := by
    ext a b
    exact (aeval_X _ (γ, a, b)).trans rfl
  have hk : ∀ B : Matrix n n k, (B.map (algebraMap k (RepresentationAlgebra Γ G))).map
      (RepresentationAlgebra.lift ((toPoints G).comp ρ)) = B := fun B => by
    ext a b
    exact (RepresentationAlgebra.lift _).commutes (B a b)
  have h := congrFun (congrFun (congrArg (AlgHom.mapMatrix
    (RepresentationAlgebra.lift ((toPoints G).comp ρ))) (conj_universalMatrix Γ G g γ)) i) j
  simp only [map_mul, AlgHom.mapMatrix_apply, hk, hU, Matrix.map_apply] at h
  refine Eq.trans ?_ h.symm
  exact (aeval_X _ (γ, i, j)).trans
    (by simp only [toPoints, repConj_apply, MonoidHom.comp_apply]; rfl)

/-- The comparison map `R(Γ, G)^G → k[X_G(Γ)]`, `f ↦ (ρ ↦ f(ρ))`: an invariant element, evaluated
at the points of the representations `ρ : Γ → G`, is a conjugation-invariant function in the
coordinate ring of the algebraic set `Hom(Γ, G)`. -/
def invariantsToCharacterRing :
    RepresentationAlgebra.invariants Γ G →ₐ[k] characterRing Γ G :=
  ((AlgHom.pi fun ρ : Γ →* G =>
      RepresentationAlgebra.lift ((toPoints G).comp ρ)).comp
    (RepresentationAlgebra.invariants Γ G).val).codRestrict _ fun f => by
    refine ⟨?_, fun g ρ => ?_⟩
    · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f : RepresentationAlgebra Γ G)
      have hE : (AlgHom.pi fun ρ : Γ →* G =>
          RepresentationAlgebra.lift ((toPoints G).comp ρ)).comp
            (Ideal.Quotient.mkₐ k (repRelations Γ G)) =
          aeval fun x : Γ × n × n => repCoord (G := G) x.1 x.2.1 x.2.2 :=
        MvPolynomial.algHom_ext fun x => by
          rw [aeval_X]
          funext ρ
          exact (aeval_X _ x).trans rfl
      change (AlgHom.pi fun ρ : Γ →* G =>
        RepresentationAlgebra.lift ((toPoints G).comp ρ)) (f : RepresentationAlgebra Γ G) ∈
          Algebra.adjoin k _
      rw [← MvPolynomial.aeval_range, ← hE, ← hp]
      exact ⟨p, rfl⟩
    · change RepresentationAlgebra.lift ((toPoints G).comp (repConj g ρ))
        (f : RepresentationAlgebra Γ G) = RepresentationAlgebra.lift ((toPoints G).comp ρ) f
      rw [lift_toPoints_comp_repConj, AlgHom.comp_apply, (mem_invariants_iff Γ G _).1 f.2 g]

/-- `invariantsToCharacterRing` evaluates: the function of `f` takes at `ρ` the value of `f` at the
point of `ρ`, `f ↦ (ρ ↦ f(ρ))`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem invariantsToCharacterRing_apply (f : RepresentationAlgebra.invariants Γ G)
    (ρ : Γ →* G) :
    (invariantsToCharacterRing Γ G f : (Γ →* G) → k) ρ =
      RepresentationAlgebra.lift ((toPoints G).comp ρ) (f : RepresentationAlgebra Γ G) :=
  rfl

/-- The trace function `tr x^γ ∈ R(Γ, G)^G` goes to the character `ρ ↦ tr ρ(γ)`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem invariantsToCharacterRing_trace (γ : Γ) (ρ : Γ →* G) :
    (invariantsToCharacterRing Γ G ⟨(RepresentationAlgebra.universalMatrix (G := G) γ).trace,
      trace_universalMatrix_mem_invariants Γ G γ⟩ : (Γ →* G) → k) ρ =
        ((ρ γ : GL n k) : Matrix n n k).trace := by
  change RepresentationAlgebra.lift ((toPoints G).comp ρ)
    (RepresentationAlgebra.universalMatrix (G := G) γ).trace = _
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact Finset.sum_congr rfl fun i _ => (aeval_X _ (γ, i, i)).trans rfl

/-- Check (c), one inclusion, for every `G`: the nilradical of `R(Γ, G)^G` lies in the kernel of
`invariantsToCharacterRing` (its values are functions to the field `k`). The other inclusion,
which the source also states, is not proved here.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem nilradical_le_ker_invariantsToCharacterRing :
    nilradical (RepresentationAlgebra.invariants Γ G) ≤
      RingHom.ker (invariantsToCharacterRing Γ G) := fun f hf => by
  obtain ⟨m, hm⟩ := mem_nilradical.1 hf
  refine (RingHom.mem_ker).2 (Subtype.ext (funext fun ρ => ?_))
  have h := congrArg (fun y : characterRing Γ G => (y : (Γ →* G) → k) ρ)
    (congrArg (invariantsToCharacterRing Γ G) hm)
  simp only [map_pow, map_zero, SubmonoidClass.coe_pow, Pi.pow_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at h ⊢
  exact IsReduced.eq_zero _ ⟨m, h⟩

/-- Check (b), finite `G` in characteristic zero: `invariantsToCharacterRing` is onto (the
source's (14) for a finite group), by the average `|G|⁻¹ ∑_g conj g` of a preimage in `R(Γ, G)`.
Catalogue: qt-def-character-scheme-git-quotient-scheme-of-a-representation-sch. -/
theorem invariantsToCharacterRing_surjective_of_finite [CharZero k] [Fintype G] :
    Function.Surjective (invariantsToCharacterRing Γ G) := by
  rintro ⟨φ, hφc, hφi⟩
  have hE : (AlgHom.pi (R := k) fun ρ : Γ →* G =>
      RepresentationAlgebra.lift ((toPoints G).comp ρ)).comp
      (Ideal.Quotient.mkₐ k (repRelations Γ G)) =
        aeval fun x : Γ × n × n => repCoord (G := G) x.1 x.2.1 x.2.2 :=
    MvPolynomial.algHom_ext fun x => by
      rw [aeval_X]
      funext ρ
      exact (aeval_X _ x).trans rfl
  obtain ⟨p, hp⟩ : φ ∈ (aeval (R := k) fun x : Γ × n × n =>
      repCoord (G := G) x.1 x.2.1 x.2.2).range := by
    rw [MvPolynomial.aeval_range]
    exact hφc
  have hf0 : ∀ ρ : Γ →* G, RepresentationAlgebra.lift ((toPoints G).comp ρ)
      (Ideal.Quotient.mk (repRelations Γ G) p) = φ ρ := fun ρ => by
    rw [← hp, ← hE]
    rfl
  let f : RepresentationAlgebra Γ G := (Fintype.card G : k)⁻¹ •
    ∑ g : G, RepresentationAlgebra.conj Γ G g (Ideal.Quotient.mk (repRelations Γ G) p)
  have hf : f ∈ RepresentationAlgebra.invariants Γ G := by
    refine (mem_invariants_iff Γ G f).2 fun h => ?_
    simp only [f, map_smul, map_sum]
    refine congrArg _ ?_
    rw [← Equiv.sum_comp (Equiv.mulRight h)
      (fun g => RepresentationAlgebra.conj Γ G g (Ideal.Quotient.mk (repRelations Γ G) p))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change _ = RepresentationAlgebra.conj Γ G (g * h) _
    rw [conj_mul]
    rfl
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun ρ => ?_)⟩
  change RepresentationAlgebra.lift ((toPoints G).comp ρ) f = φ ρ
  have hg : ∀ g : G, RepresentationAlgebra.lift ((toPoints G).comp ρ)
      (RepresentationAlgebra.conj Γ G g (Ideal.Quotient.mk (repRelations Γ G) p)) = φ ρ :=
    fun g => by rw [← AlgHom.comp_apply, ← lift_toPoints_comp_repConj, hf0, hφi]
  simp only [f, map_smul, map_sum, hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

end Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

open AlgebraicGeometry CategoryTheory

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

/-- The quotient map `Hom(Γ, G) → X_G(Γ)` of schemes, induced by the inclusion
`R(Γ, G)^G ⊆ R(Γ, G)`. -/
def characterSchemeQuotientMap : representationScheme Γ G ⟶ characterScheme Γ G :=
  Spec.map (CommRingCat.ofHom (RepresentationAlgebra.invariants Γ G).val.toRingHom)

/-- The closed point of `Hom(Γ, G) = Spec R(Γ, G)` given by a representation `ρ : Γ → G`: the
kernel of its classifying map `R(Γ, G) → k`. -/
def repClosedPoint (ρ : Γ →* G) : representationScheme Γ G :=
  (⟨RingHom.ker (RepresentationAlgebra.lift ((toPoints G).comp ρ)), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (RepresentationAlgebra Γ G))

/-- `X_G(Γ)` is an affine scheme. -/
theorem isAffine_characterScheme : IsAffine (characterScheme Γ G) := by
  unfold characterScheme
  infer_instance

/-- The ring of global functions of `X_G(Γ)` is the invariant ring `R(Γ, G)^G`. -/
theorem nonempty_ringEquiv_characterScheme_global :
    Nonempty (Γ(characterScheme Γ G, ⊤) ≃+* RepresentationAlgebra.invariants Γ G) :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of (RepresentationAlgebra.invariants Γ G))).commRingCatIsoToRingEquiv⟩

/-- The quotient map is constant on orbits: it is unchanged by the conjugation action of every
`g ∈ G` on `Hom(Γ, G)`. -/
theorem conj_comp_characterSchemeQuotientMap (g : G) :
    Spec.map (CommRingCat.ofHom (RepresentationAlgebra.conj Γ G g).toRingHom) ≫
      characterSchemeQuotientMap Γ G = characterSchemeQuotientMap Γ G := by
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext f
  exact (mem_invariants_iff Γ G _).1 f.2 g

/-- `X_G(Γ)` is the categorical quotient of `Hom(Γ, G)` by conjugation among affine schemes: a
morphism from `Hom(Γ, G)` to an affine scheme that is unchanged by the conjugation action of every
`g ∈ G` factors through the quotient map, in exactly one way. -/
theorem existsUnique_characterSchemeQuotientMap_comp (B : CommRingCat)
    (f : representationScheme Γ G ⟶ Spec B)
    (hf : ∀ g : G, Spec.map (CommRingCat.ofHom (RepresentationAlgebra.conj Γ G g).toRingHom) ≫ f =
      f) :
    ∃! f' : characterScheme Γ G ⟶ Spec B, characterSchemeQuotientMap Γ G ≫ f' = f := by
  obtain ⟨φ, rfl⟩ : ∃ φ : B ⟶ CommRingCat.of (RepresentationAlgebra Γ G), Spec.map φ = f :=
    ⟨Spec.preimage f, Spec.map_preimage f⟩
  have hφ : ∀ b, φ.hom b ∈ RepresentationAlgebra.invariants Γ G := fun b =>
    (mem_invariants_iff Γ G _).2 fun g => by
      have h := Spec.map_injective ((Spec.map_comp _ _).trans (hf g))
      exact congrArg (fun ψ : B ⟶ CommRingCat.of (RepresentationAlgebra Γ G) => ψ.hom b) h
  let ψ : B ⟶ CommRingCat.of (RepresentationAlgebra.invariants Γ G) :=
    CommRingCat.ofHom (φ.hom.codRestrict (RepresentationAlgebra.invariants Γ G) hφ)
  refine ⟨Spec.map ψ, (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_), fun f'' h => ?_⟩
  · ext b
    rfl
  · obtain ⟨ψ', rfl⟩ : ∃ ψ' : B ⟶ CommRingCat.of (RepresentationAlgebra.invariants Γ G),
        Spec.map ψ' = f'' := ⟨Spec.preimage f'', Spec.map_preimage f''⟩
    have h' := Spec.map_injective ((Spec.map_comp _ _).trans h)
    refine congrArg Spec.map ?_
    ext b
    exact congrArg (fun χ : B ⟶ CommRingCat.of (RepresentationAlgebra Γ G) => χ.hom b) h'

/-- Conjugate representations have the same image in `X_G(Γ)`. -/
theorem characterSchemeQuotientMap_repConj (g : G) (ρ : Γ →* G) :
    characterSchemeQuotientMap Γ G (repClosedPoint Γ G (repConj g ρ)) =
      characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ) := by
  refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
  change RepresentationAlgebra.lift ((toPoints G).comp (repConj g ρ))
      (f : RepresentationAlgebra Γ G) = 0 ↔
    RepresentationAlgebra.lift ((toPoints G).comp ρ) (f : RepresentationAlgebra Γ G) = 0
  rw [lift_toPoints_comp_repConj, AlgHom.comp_apply, (mem_invariants_iff Γ G _).1 f.2 g]

/-- Representations whose characters differ at some `γ ∈ Γ` have different images in `X_G(Γ)`:
the invariant function `tr x^γ` separates them. -/
theorem characterSchemeQuotientMap_ne_of_trace_ne (ρ₁ ρ₂ : Γ →* G) (γ : Γ)
    (h : ((ρ₁ γ : GL n k) : Matrix n n k).trace ≠ ((ρ₂ γ : GL n k) : Matrix n n k).trace) :
    characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ₁) ≠
      characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ₂) := fun he => by
  let t : RepresentationAlgebra.invariants Γ G :=
    ⟨(RepresentationAlgebra.universalMatrix (G := G) γ).trace,
      trace_universalMatrix_mem_invariants Γ G γ⟩
  have ht : ∀ ρ : Γ →* G, RepresentationAlgebra.lift ((toPoints G).comp ρ)
      (t : RepresentationAlgebra Γ G) = ((ρ γ : GL n k) : Matrix n n k).trace :=
    fun ρ => invariantsToCharacterRing_trace Γ G γ ρ
  have hmem : ∀ ρ : Γ →* G, t - algebraMap k _ (((ρ₁ γ : GL n k) : Matrix n n k).trace) ∈
      (characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ)).asIdeal ↔
      ((ρ γ : GL n k) : Matrix n n k).trace = ((ρ₁ γ : GL n k) : Matrix n n k).trace := fun ρ => by
    change RepresentationAlgebra.lift ((toPoints G).comp ρ)
      ((t : RepresentationAlgebra Γ G) - algebraMap k _ _) = 0 ↔ _
    rw [map_sub, ht, AlgHom.commutes, sub_eq_zero]
    rfl
  exact h (((hmem ρ₂).1 (he ▸ (hmem ρ₁).2 rfl)).symm)

/-- Degenerate case: for the trivial group, `X_G(1)` is `Spec k`, a point: its ring of global
functions is `k`. -/
theorem nonempty_ringEquiv_characterScheme_unit :
    Nonempty (Γ(characterScheme Unit G, ⊤) ≃+* k) := by
  have : Nontrivial (RepresentationAlgebra Unit G) :=
    (RepresentationAlgebra.lift (1 : Unit →* points G k)).toRingHom.domain_nontrivial
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_global Unit G
  refine ⟨e.trans (RingEquiv.trans ?_ (RingEquiv.ofBijective (algebraMap k
    (RepresentationAlgebra Unit G)) ⟨(algebraMap k _).injective,
      algebraMap_surjective_unit G⟩).symm)⟩
  rw [invariants_unit]
  exact Subalgebra.topEquiv.toRingEquiv

/-- The quotient map of `Hom(ℤ, GL₂) = GL₂` is not an isomorphism: `X_{GL₂}(ℤ)` is a proper
quotient of the representation scheme (the entry `x₀₁` is not an invariant function). -/
theorem not_isIso_characterSchemeQuotientMap_int :
    ¬ IsIso (characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))) := by
  intro h
  have h0 : IsIso (Scheme.Spec.map (CommRingCat.ofHom (RepresentationAlgebra.invariants
      (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))).val.toRingHom).op) := h
  have h1 : IsIso (CommRingCat.ofHom (RepresentationAlgebra.invariants (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 2) k))).val.toRingHom).op :=
    isIso_of_reflects_iso _ Scheme.Spec
  have h2 : IsIso (CommRingCat.ofHom (RepresentationAlgebra.invariants (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 2) k))).val.toRingHom) := isIso_of_op _
  obtain ⟨f, hf⟩ := (ConcreteCategory.bijective_of_isIso _ : Function.Bijective
    (CommRingCat.ofHom (RepresentationAlgebra.invariants (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 2) k))).val.toRingHom)).2
    ((RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
      (Multiplicative.ofAdd (1 : ℤ))) 0 1)
  refine universalMatrix_zero_one_not_mem_invariants (k := k) ?_
  rw [← hf]
  exact f.2

/-- `X_{GL₂}(ℤ)` is not a point: the trivial representation and `1 ↦ [[1, 1], [1, 0]]` have
traces `2 ≠ 1`, hence different images. -/
theorem characterSchemeQuotientMap_int_ne :
    characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ 1) ≠
      characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ (zpowersHom _ ⟨⟨!![1, 1; 1, 0], !![0, 1; 1, -1],
          by simp [one_fin_two], by simp [one_fin_two]⟩, Subgroup.mem_top _⟩)) := by
  refine characterSchemeQuotientMap_ne_of_trace_ne _ _ _ _ (Multiplicative.ofAdd (1 : ℤ)) ?_
  simp only [MonoidHom.one_apply, OneMemClass.coe_one, Units.val_one, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero]
  intro h
  exact one_ne_zero (α := k) (by linear_combination h)

/-- Over a field with two elements `GL₁` has the single point `1`, the polynomial `x₀₀ - 1`
vanishes on it, and `R(Γ, GL₁(𝔽₂))` consists of scalars: every `x^γ₀₀` is `1`. -/
theorem algebraMap_surjective_glOne_of_card_two [Fintype k] (hk : Fintype.card k = 2) :
    Function.Surjective (algebraMap k (RepresentationAlgebra Γ (⊤ : Subgroup (GL (Fin 1) k)))) := by
  have hu : ∀ x : k, IsUnit x → x = 1 := fun x hx => by
    classical
    have hcard : Fintype.card kˣ = 1 := by rw [Fintype.card_units, hk]
    have := Fintype.card_le_one_iff_subsingleton.1 hcard.le
    exact congrArg Units.val (Subsingleton.elim hx.unit 1)
  have hq : (X ((0 : Fin 1), (0 : Fin 1)) - 1 : MvPolynomial (Fin 1 × Fin 1) k) ∈
      vanishingIdeal k {x : Fin 1 × Fin 1 → k |
        ∃ g ∈ (⊤ : Subgroup (GL (Fin 1) k)), x = fun ij => (g : Matrix _ _ k) ij.1 ij.2} := by
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨g, -, rfl⟩
    have hdet : IsUnit ((g : Matrix (Fin 1) (Fin 1) k) 0 0) := by
      have := Matrix.isUnits_det_units g
      rwa [Matrix.det_unique] at this
    simp only [map_sub, aeval_X, map_one, hu _ hdet, sub_self]
  have hone : ∀ γ : Γ, Ideal.Quotient.mk (repRelations Γ (⊤ : Subgroup (GL (Fin 1) k)))
      (X (γ, 0, 0)) = 1 := fun γ => by
    have h := (RepresentationAlgebra.universalRep (G := (⊤ : Subgroup (GL (Fin 1) k))) γ).2 _ hq
    simp only [map_sub, aeval_X, map_one, sub_eq_zero] at h
    exact h
  have key : Ideal.Quotient.mkₐ k (repRelations Γ (⊤ : Subgroup (GL (Fin 1) k))) =
      (Algebra.ofId k _).comp (aeval fun _ : Γ × Fin 1 × Fin 1 => (1 : k)) := by
    refine MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_
    rw [AlgHom.comp_apply, aeval_X, map_one, Ideal.Quotient.mkₐ_eq_mk, Subsingleton.elim i 0,
      Subsingleton.elim j 0]
    exact hone γ
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, (DFunLike.congr_fun key p).symm⟩

/-- Outside the sources' setting the quotient is by the abstract group of points: over a field
with two elements `GL₁` has one point, and the character scheme of `ℤ` in it is a point
(its ring of global functions is `k`), not the torus. -/
theorem nonempty_ringEquiv_characterScheme_int_glOne_of_card_two [Fintype k]
    (hk : Fintype.card k = 2) :
    Nonempty (Γ(characterScheme (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)), ⊤) ≃+* k) := by
  have : Nontrivial (RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))) :=
    (RepresentationAlgebra.lift (1 : Multiplicative ℤ →* points _ k)).toRingHom.domain_nontrivial
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_global (Multiplicative ℤ)
    (⊤ : Subgroup (GL (Fin 1) k))
  have htop : RepresentationAlgebra.invariants (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 1) k)) = ⊤ :=
    eq_top_iff.2 fun y _ => by
      obtain ⟨c, rfl⟩ := algebraMap_surjective_glOne_of_card_two (Multiplicative ℤ) hk y
      exact (mem_invariants_iff _ _ _).2 fun g => AlgHom.commutes _ c
  refine ⟨e.trans (RingEquiv.trans ?_ (RingEquiv.ofBijective (algebraMap k
    (RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))))
      ⟨(algebraMap k _).injective, algebraMap_surjective_glOne_of_card_two _ hk⟩).symm)⟩
  rw [htop]
  exact Subalgebra.topEquiv.toRingEquiv

/-- Over a field with a unit `a ≠ 1` (any field but `𝔽₂`) the character scheme of `ℤ` in `GL₁`
is not a point: the trivial representation and `1 ↦ a` have different images. -/
theorem characterSchemeQuotientMap_int_glOne_ne (a : kˣ) (ha : (a : k) ≠ 1) :
    characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))
        (repClosedPoint _ _ 1) ≠
      characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))
        (repClosedPoint _ _ (zpowersHom _ ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) a,
          Subgroup.mem_top _⟩)) := by
  refine characterSchemeQuotientMap_ne_of_trace_ne _ _ _ _ (Multiplicative.ofAdd (1 : ℤ)) ?_
  simp only [MonoidHom.one_apply, OneMemClass.coe_one, Units.val_one, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, Matrix.trace_fin_one, Matrix.one_apply_eq, coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  exact fun h => ha h.symm

end Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

open AlgebraicGeometry CategoryTheory

section RecoversSource

universe u

variable {n k Γ : Type u} [Fintype n] [DecidableEq n] [Field k] [Group Γ] (G : Subgroup (GL n k))

/-- The scheme does not depend on the model of the universal algebra. Let `R'` with
`ρ' : Γ → G(R')` be any universal representation algebra of `Γ` into `G`: every homomorphism
`ρ : Γ → G(A)` is `G(f) ∘ ρ'` for exactly one algebra map `f : R' → A`. Let `c g`, for `g ∈ G`, be
an algebra endomorphism of `R'` that corresponds to `γ ↦ g ρ'(γ) g⁻¹`. Then the ring of functions
of `X_G(Γ)` is the ring of the elements of `R'` that every `c g` fixes. -/
theorem nonempty_ringEquiv_characterScheme_of_universal
    (R' : Type u) [CommRing R'] [Algebra k R'] (ρ' : Γ →* points G R')
    (huniv : ∀ (A : Type u) [CommRing A] [Algebra k A] (ρ : Γ →* points G A),
      ∃! f : R' →ₐ[k] A, ∀ γ, ((ρ γ : GL n A) : Matrix n n A) =
        ((ρ' γ : GL n R') : Matrix n n R').map f)
    (c : G → R' →ₐ[k] R')
    (hc : ∀ (g : G) (γ : Γ), ((ρ' γ : GL n R') : Matrix n n R').map (c g) =
      ((g : GL n k) : Matrix n n k).map (algebraMap k R') * ((ρ' γ : GL n R') : Matrix n n R') *
        (((g : GL n k)⁻¹ : GL n k) : Matrix n n k).map (algebraMap k R')) :
    Nonempty (Γ(characterScheme Γ G, ⊤) ≃+*
      (⨅ g : G, AlgHom.equalizer (c g) (AlgHom.id k R') : Subalgebra k R')) := by
  obtain ⟨e₀⟩ := nonempty_ringEquiv_characterScheme_global Γ G
  -- the two comparison maps
  obtain ⟨f₁, hf₁, -⟩ := huniv (RepresentationAlgebra Γ G) RepresentationAlgebra.universalRep
  let f₂ : RepresentationAlgebra Γ G →ₐ[k] R' := RepresentationAlgebra.lift ρ'
  have hf₂ : ∀ γ, (RepresentationAlgebra.universalMatrix (G := G) γ).map f₂ =
      ((ρ' γ : GL n R') : Matrix n n R') := fun γ => by
    ext i j
    exact RepresentationAlgebra.lift_universalMatrix ρ' γ i j
  have hf₁' : ∀ γ, ((ρ' γ : GL n R') : Matrix n n R').map f₁ =
      RepresentationAlgebra.universalMatrix (G := G) γ := fun γ => (hf₁ γ).symm
  have h21 : f₂.comp f₁ = AlgHom.id k R' := by
    obtain ⟨f, -, huniq⟩ := huniv R' ρ'
    rw [huniq (f₂.comp f₁) fun γ => ?_, huniq (AlgHom.id k R') fun γ => ?_]
    · ext i j
      simp only [Matrix.map_apply, AlgHom.id_apply]
    · have := hf₂ γ
      rw [← hf₁' γ, Matrix.map_map] at this
      exact this.symm
  have h12 : f₁.comp f₂ = AlgHom.id k _ :=
    RepresentationAlgebra.algHom_ext fun γ i j => by
      have h1 := congrFun (congrFun (hf₂ γ) i) j
      have h2 := congrFun (congrFun (hf₁' γ) i) j
      simp only [Matrix.map_apply] at h1 h2
      rw [AlgHom.comp_apply, h1, h2, AlgHom.id_apply]
  let e : RepresentationAlgebra Γ G ≃ₐ[k] R' := AlgEquiv.ofAlgHom f₂ f₁ h21 h12
  -- the comparison intertwines the two actions
  have hint : ∀ g : G, f₂.comp (RepresentationAlgebra.conj Γ G g) = (c g).comp f₂ := fun g =>
    RepresentationAlgebra.algHom_ext fun γ i j => by
      have hk : ∀ B : Matrix n n k, (B.map (algebraMap k (RepresentationAlgebra Γ G))).map f₂ =
          B.map (algebraMap k R') := fun B => by
        ext a b
        exact f₂.commutes (B a b)
      have h := congrFun (congrFun (congrArg (AlgHom.mapMatrix f₂)
        (conj_universalMatrix Γ G g γ)) i) j
      simp only [map_mul, AlgHom.mapMatrix_apply, hk, hf₂] at h
      have h' := congrFun (congrFun (hc g γ) i) j
      have h'' := congrFun (congrFun (hf₂ γ) i) j
      simp only [Matrix.map_apply] at h h' h''
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h'', h', ← h]
  have hmap : (RepresentationAlgebra.invariants Γ G).map (e : RepresentationAlgebra Γ G →ₐ[k] R') =
      ⨅ g : G, AlgHom.equalizer (c g) (AlgHom.id k R') := by
    ext y
    simp only [Subalgebra.mem_map, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ g
      have := DFunLike.congr_fun (hint g) x
      simp only [AlgHom.comp_apply] at this
      rw [(mem_invariants_iff Γ G x).1 hx g] at this
      exact this.symm
    · intro hy
      refine ⟨f₁ y, (mem_invariants_iff Γ G _).2 fun g => ?_, DFunLike.congr_fun h21 y⟩
      apply e.injective
      have := DFunLike.congr_fun (hint g) (f₁ y)
      simp only [AlgHom.comp_apply] at this
      have h3 : f₂ (f₁ y) = y := DFunLike.congr_fun h21 y
      change f₂ _ = f₂ _
      rw [this, h3, hy g]
  exact ⟨e₀.trans (((RepresentationAlgebra.invariants Γ G).equivMapOfInjective
    (e : RepresentationAlgebra Γ G →ₐ[k] R') e.injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ hmap).toRingEquiv)⟩

end RecoversSource

section GLOneValue

variable {k : Type*} [Field k]

/-- In `GL₁` conjugation does nothing: every element of `R(Γ, GL₁)` is invariant. -/
theorem invariants_glOne (Γ : Type*) [Group Γ] (G : Subgroup (GL (Fin 1) k)) :
    RepresentationAlgebra.invariants Γ G = ⊤ :=
  eq_top_iff.2 fun f _ => (mem_invariants_iff Γ G f).2 fun g => by
    have h : RepresentationAlgebra.conj Γ G g = AlgHom.id k _ :=
      RepresentationAlgebra.algHom_ext fun γ i j => by
        have h := congrFun (congrFun (conj_universalMatrix Γ G g γ) i) j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have hg : (((g : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0) *
            ((((g : GL (Fin 1) k)⁻¹ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0) = 1 := by
          have := congrFun (congrFun (Units.mul_inv (g : GL (Fin 1) k)) 0) 0
          rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at this
        simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one] at h
        rw [h, AlgHom.id_apply, mul_right_comm, ← map_mul, hg, map_one, one_mul]
    rw [h, AlgHom.id_apply]

/-- Over an infinite field the character scheme of a commutative group `Γ` in `GL₁` is the
spectrum of the group algebra `k[Γ]`. -/
theorem nonempty_ringEquiv_characterScheme_glOne [Infinite k] (Γ : Type*) [CommGroup Γ] :
    Nonempty (Γ(characterScheme Γ (⊤ : Subgroup (GL (Fin 1) k)), ⊤) ≃+* MonoidAlgebra k Γ) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_global Γ (⊤ : Subgroup (GL (Fin 1) k))
  refine ⟨e.trans (RingEquiv.trans ?_ (glOneEquivGroupAlgebra k Γ).toRingEquiv)⟩
  rw [invariants_glOne]
  exact Subalgebra.topEquiv.toRingEquiv

/-- Over an infinite field the character scheme of `ℤ` in `GL₁` is the torus: its ring of
functions is the ring of Laurent polynomials `k[T, T⁻¹]`. Compare the field with two elements,
over which it is a point. -/
theorem nonempty_ringEquiv_characterScheme_int_glOne [Infinite k] :
    Nonempty (Γ(characterScheme (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)), ⊤) ≃+*
      LaurentPolynomial k) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_glOne (k := k) (Multiplicative ℤ)
  exact ⟨e.trans (AddMonoidAlgebra.toMultiplicative k ℤ).symm⟩

end GLOneValue

section Cyclic

/-- If `x * y = 1` then `y = det y • adj x`. -/
theorem eq_det_smul_adjugate_of_mul_eq_one {A : Type*} [CommRing A] {n : Type*} [Fintype n]
    [DecidableEq n] {x y : Matrix n n A} (hxy : x * y = 1) : y = y.det • x.adjugate := by
  have hdet : x.det * y.det = 1 := by rw [← Matrix.det_mul, hxy, Matrix.det_one]
  have h1 : x.adjugate = x.det • y := by
    calc x.adjugate = x.adjugate * (x * y) := by rw [hxy, Matrix.mul_one]
      _ = x.det • y := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, smul_smul, mul_comm, hdet, one_smul]

/-- Polynomials in the entries of an invertible matrix `x` and in `det x⁻¹`: the elements
`p(x) · (det y)^N`, where `x * y = 1`, are closed under sums and products and contain the entries
of all powers of `x` and of `y`. -/
theorem exists_aeval_mul_det_pow_closure {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {n : Type*} [Fintype n] [DecidableEq n] {x y : Matrix n n A} (hxy : x * y = 1) :
    (∀ r s : A, (∃ (b : MvPolynomial (n × n) k) (N : ℕ),
          r = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N) →
        (∃ (b : MvPolynomial (n × n) k) (N : ℕ),
          s = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N) →
        (∃ (b : MvPolynomial (n × n) k) (N : ℕ),
          r + s = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N) ∧
        ∃ (b : MvPolynomial (n × n) k) (N : ℕ),
          r * s = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N) ∧
    ∀ (m : ℕ) (i j : n),
      (∃ (b : MvPolynomial (n × n) k) (N : ℕ),
        (x ^ m) i j = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N) ∧
      ∃ (b : MvPolynomial (n × n) k) (N : ℕ),
        (y ^ m) i j = aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N := by
  have hdet : x.det * y.det = 1 := by rw [← Matrix.det_mul, hxy, Matrix.det_one]
  have hθX : (aeval (R := k) (fun ij : n × n => x ij.1 ij.2)).mapMatrix (mvPolynomialX n n k) = x :=
    mvPolynomialX_mapMatrix_aeval k x
  have hθdet : aeval (R := k) (fun ij : n × n => x ij.1 ij.2) (mvPolynomialX n n k).det =
      x.det := by
    rw [AlgHom.map_det, hθX]
  refine ⟨?_, fun m i j => ⟨⟨((mvPolynomialX n n k) ^ m) i j, 0, ?_⟩,
    ⟨((mvPolynomialX n n k).adjugate ^ m) i j, m, ?_⟩⟩⟩
  · rintro _ _ ⟨b, N, rfl⟩ ⟨b', N', rfl⟩
    refine ⟨⟨b * (mvPolynomialX n n k).det ^ N' + b' * (mvPolynomialX n n k).det ^ N, N + N', ?_⟩,
      ⟨b * b', N + N', by rw [map_mul, pow_add]; ring⟩⟩
    have h1 : x.det ^ N' * y.det ^ N' = 1 := by rw [← mul_pow, hdet, one_pow]
    have h2 : x.det ^ N * y.det ^ N = 1 := by rw [← mul_pow, hdet, one_pow]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hθdet, pow_add]
    linear_combination (-(aeval (fun ij : n × n => x ij.1 ij.2) b * y.det ^ N)) * h1 -
      (aeval (fun ij : n × n => x ij.1 ij.2) b' * y.det ^ N') * h2
  · rw [pow_zero, mul_one]
    conv_lhs => rw [← hθX, ← map_pow]
    rfl
  · conv_lhs => rw [eq_det_smul_adjugate_of_mul_eq_one hxy, smul_pow, Matrix.smul_apply,
      smul_eq_mul, mul_comm, ← hθX, ← AlgHom.map_adjugate, ← map_pow]
    rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] (G : Subgroup (GL n k))

/-- Every element of `R(ℤ, G)` is a polynomial in the entries of the universal matrix `x` of the
generator, times a power of `det x⁻¹`. -/
theorem exists_eq_aeval_mul_det_pow (r : RepresentationAlgebra (Multiplicative ℤ) G) :
    ∃ (b : MvPolynomial (n × n) k) (N : ℕ),
      r = aeval (fun ij : n × n => RepresentationAlgebra.universalMatrix (G := G)
            (Multiplicative.ofAdd (1 : ℤ)) ij.1 ij.2) b *
          (RepresentationAlgebra.universalMatrix (G := G)
            (Multiplicative.ofAdd (-1 : ℤ))).det ^ N := by
  have hxy : RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (1 : ℤ)) *
      RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (-1 : ℤ)) = 1 := by
    rw [← RepresentationAlgebra.universalMatrix_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
      RepresentationAlgebra.universalMatrix_one]
  obtain ⟨hclos, hgen⟩ := exists_aeval_mul_det_pow_closure (k := k) hxy
  have hpow : ∀ j : ℕ,
      RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (j : ℤ)) =
        RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (1 : ℤ)) ^ j ∧
      RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (-(j : ℤ))) =
        RepresentationAlgebra.universalMatrix (G := G) (Multiplicative.ofAdd (-1 : ℤ)) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, ofAdd_zero, RepresentationAlgebra.universalMatrix_one,
        pow_zero, and_self]
    | succ j ih =>
      constructor
      · rw [Nat.cast_succ, ofAdd_add, RepresentationAlgebra.universalMatrix_mul, ih.1, pow_succ]
      · rw [Nat.cast_succ, neg_add, ofAdd_add, RepresentationAlgebra.universalMatrix_mul, ih.2,
          pow_succ]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by rw [pow_zero, mul_one, aeval_C]; rfl⟩
  | add p q hp hq => rw [map_add]; exact (hclos _ _ hp hq).1
  | mul_X p i hp =>
    rw [map_mul]
    refine (hclos _ _ hp ?_).2
    obtain ⟨γ, a, b⟩ := i
    have hγ : γ = Multiplicative.ofAdd (Multiplicative.toAdd γ) := rfl
    obtain ⟨j', h | h⟩ := Int.eq_nat_or_neg (Multiplicative.toAdd γ)
    · have := (hgen j' a b).1
      rw [← (hpow j').1, ← h, ← hγ] at this
      exact this
    · have := (hgen j' a b).2
      rw [← (hpow j').2, ← h, ← hγ] at this
      exact this

end Cyclic

section GLTwo

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- The determinant `det x^γ` is conjugation invariant. -/
theorem det_universalMatrix_mem_invariants (Γ : Type*) [Group Γ] (G : Subgroup (GL n k)) (γ : Γ) :
    (RepresentationAlgebra.universalMatrix (G := G) γ).det ∈
      RepresentationAlgebra.invariants Γ G := by
  refine (mem_invariants_iff Γ G _).2 fun g => ?_
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, conj_universalMatrix, Matrix.det_mul_right_comm,
    ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

/-- The classifying map of a representation carries the universal matrices to its matrices. -/
theorem universalMatrix_map_lift {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)} {A : Type*}
    [CommRing A] [Algebra k A] (ρ : Γ →* points G A) (γ : Γ) :
    (RepresentationAlgebra.universalMatrix (G := G) γ).map (RepresentationAlgebra.lift ρ) =
      ((ρ γ : GL n A) : Matrix n n A) := by
  ext i j
  exact RepresentationAlgebra.lift_universalMatrix ρ γ i j

/-- An invariant element takes the same value at conjugate representations. -/
theorem lift_repConj_of_mem_invariants {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)}
    {f : RepresentationAlgebra Γ G} (hf : f ∈ RepresentationAlgebra.invariants Γ G) (g : G)
    (ρ : Γ →* G) :
    RepresentationAlgebra.lift ((toPoints G).comp (repConj g ρ)) f =
      RepresentationAlgebra.lift ((toPoints G).comp ρ) f := by
  rw [lift_toPoints_comp_repConj, AlgHom.comp_apply, (mem_invariants_iff Γ G _).1 hf g]

/-- The value at the representation `1 ↦ M` of a polynomial in the entries of the universal
matrix of the generator. -/
theorem lift_zpowersHom_aeval (M : GL n k) (b : MvPolynomial (n × n) k) :
    RepresentationAlgebra.lift ((toPoints (⊤ : Subgroup (GL n k))).comp
        (zpowersHom _ ⟨M, Subgroup.mem_top M⟩))
      (aeval (fun ij : n × n => RepresentationAlgebra.universalMatrix
        (G := (⊤ : Subgroup (GL n k))) (Multiplicative.ofAdd (1 : ℤ)) ij.1 ij.2) b) =
      aeval (fun ij : n × n => (M : Matrix n n k) ij.1 ij.2) b := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ij
  rw [RepresentationAlgebra.lift_universalMatrix]
  simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rfl

/-- A `2 × 2` invertible matrix with non-zero lower left entry is conjugate to the companion
matrix of its characteristic polynomial. -/
theorem exists_conj_companion (M : GL (Fin 2) k) (h : (M : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    ∃ Q C : GL (Fin 2) k, (C : Matrix (Fin 2) (Fin 2) k) =
        !![0, -(M : Matrix (Fin 2) (Fin 2) k).det; 1, (M : Matrix (Fin 2) (Fin 2) k).trace] ∧
      M = Q * C * Q⁻¹ := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := (Matrix.isUnits_det_units M).ne_zero
  let C : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![0, -(M : Matrix (Fin 2) (Fin 2) k).det; 1, (M : Matrix (Fin 2) (Fin 2) k).trace]
    (by rw [Matrix.det_fin_two_of]; simpa using hdet)
  let Q : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, (M : Matrix (Fin 2) (Fin 2) k) 0 0; 0, (M : Matrix (Fin 2) (Fin 2) k) 1 0]
    (by rw [Matrix.det_fin_two_of]; simpa using h)
  refine ⟨Q, C, rfl, eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
  change (M : Matrix (Fin 2) (Fin 2) k) *
      !![1, (M : Matrix (Fin 2) (Fin 2) k) 0 0; 0, (M : Matrix (Fin 2) (Fin 2) k) 1 0] =
    !![1, (M : Matrix (Fin 2) (Fin 2) k) 0 0; 0, (M : Matrix (Fin 2) (Fin 2) k) 1 0] *
      !![0, -(M : Matrix (Fin 2) (Fin 2) k).det; 1, (M : Matrix (Fin 2) (Fin 2) k).trace]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- The value at a matrix of the polynomial got by substituting the companion matrix of the
generic matrix. -/
theorem aeval_aeval_companion (M : GL (Fin 2) k) (C : Matrix (Fin 2) (Fin 2) k)
    (hC : C = !![0, -(M : Matrix (Fin 2) (Fin 2) k).det; 1, (M : Matrix (Fin 2) (Fin 2) k).trace])
    (b : MvPolynomial (Fin 2 × Fin 2) k) :
    aeval (fun ij : Fin 2 × Fin 2 => (M : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2)
        (aeval (fun ij : Fin 2 × Fin 2 =>
          (!![0, -(mvPolynomialX (Fin 2) (Fin 2) k).det; 1,
            (mvPolynomialX (Fin 2) (Fin 2) k).trace] :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k)) ij.1 ij.2) b) =
      aeval (fun ij : Fin 2 × Fin 2 => C ij.1 ij.2) b := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ij
  obtain ⟨i, j⟩ := ij
  have hdet : aeval (fun ij : Fin 2 × Fin 2 => (M : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2)
      (mvPolynomialX (Fin 2) (Fin 2) k).det = (M : Matrix (Fin 2) (Fin 2) k).det := by
    rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval]
  have htr : aeval (fun ij : Fin 2 × Fin 2 => (M : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2)
      (mvPolynomialX (Fin 2) (Fin 2) k).trace = (M : Matrix (Fin 2) (Fin 2) k).trace := by
    simp only [Matrix.trace_fin_two, map_add, mvPolynomialX_apply, aeval_X]
  subst hC
  fin_cases i <;> fin_cases j
  · exact map_zero _
  · exact (map_neg _ _).trans (congrArg Neg.neg hdet)
  · exact map_one _
  · exact htr

/-- The invariant functions on `Hom(ℤ, GL₂) = GL₂` over an infinite field are the polynomials in
the trace, the determinant and the inverse of the determinant. -/
theorem invariants_int_glTwo [Infinite k] :
    RepresentationAlgebra.invariants (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)) =
      Algebra.adjoin k
        {(RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
            (Multiplicative.ofAdd (1 : ℤ))).trace,
          (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
            (Multiplicative.ofAdd (1 : ℤ))).det,
          (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
            (Multiplicative.ofAdd (-1 : ℤ))).det} := by
  set x := RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
    (Multiplicative.ofAdd (1 : ℤ)) with hx
  set y := RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
    (Multiplicative.ofAdd (-1 : ℤ)) with hy
  have hxy : x * y = 1 := by
    rw [hx, hy, ← RepresentationAlgebra.universalMatrix_mul, ← ofAdd_add, add_neg_cancel,
      ofAdd_zero, RepresentationAlgebra.universalMatrix_one]
  have hdet : x.det * y.det = 1 := by rw [← Matrix.det_mul, hxy, Matrix.det_one]
  have hθdet : aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
      (mvPolynomialX (Fin 2) (Fin 2) k).det = x.det := by
    rw [AlgHom.map_det, mvPolynomialX_mapMatrix_aeval]
  have hθtr : aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
      (mvPolynomialX (Fin 2) (Fin 2) k).trace = x.trace := by
    simp only [Matrix.trace_fin_two, map_add, mvPolynomialX_apply, aeval_X]
  refine le_antisymm (fun f hf => ?_) (Algebra.adjoin_le ?_)
  · obtain ⟨b, N, rfl⟩ := exists_eq_aeval_mul_det_pow (⊤ : Subgroup (GL (Fin 2) k)) f
    rw [← hx, ← hy] at hf ⊢
    -- the polynomial part is invariant too
    have hθb : aeval (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2) b ∈
        RepresentationAlgebra.invariants (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)) := by
      have h1 : aeval (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2) b =
          aeval (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2) b * y.det ^ N * x.det ^ N := by
        rw [mul_assoc, ← mul_pow, mul_comm y.det, hdet, one_pow, mul_one]
      rw [h1]
      exact mul_mem hf (pow_mem (det_universalMatrix_mem_invariants _ _ _) N)
    -- it is a polynomial in the trace and the determinant
    have hκ : aeval (fun ij : Fin 2 × Fin 2 =>
        (!![0, -(mvPolynomialX (Fin 2) (Fin 2) k).det; 1, (mvPolynomialX (Fin 2) (Fin 2) k).trace] :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k)) ij.1 ij.2) b = b := by
      have h0 : (aeval (fun ij : Fin 2 × Fin 2 =>
          (!![0, -(mvPolynomialX (Fin 2) (Fin 2) k).det; 1,
            (mvPolynomialX (Fin 2) (Fin 2) k).trace] :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k)) ij.1 ij.2) b - b) *
          X ((1 : Fin 2), (0 : Fin 2)) = 0 := by
        refine MvPolynomial.eq_of_eval_eq_on_gl fun g => ?_
        rw [map_zero, map_mul, eval_X]
        by_cases h : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
        · rw [h, mul_zero]
        · obtain ⟨Q, C, hC, hM⟩ := exists_conj_companion g h
          have hρ : zpowersHom (⊤ : Subgroup (GL (Fin 2) k)) ⟨g, Subgroup.mem_top g⟩ =
              repConj ⟨Q, Subgroup.mem_top Q⟩ (zpowersHom _ ⟨C, Subgroup.mem_top C⟩) :=
            MonoidHom.ext_mint (by
              rw [repConj_apply]
              simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one]
              exact Subtype.ext hM)
          have h1 := lift_zpowersHom_aeval g b
          have h2 := lift_zpowersHom_aeval C b
          rw [hρ, lift_repConj_of_mem_invariants hθb, h2] at h1
          rw [map_sub, ← aeval_eq_eval, aeval_aeval_companion g C hC, h1, sub_self, zero_mul]
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (X_ne_zero _))
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) N)
    rw [← hκ, ← AlgHom.comp_apply, comp_aeval]
    have hmem : aeval (fun ij : Fin 2 × Fin 2 => aeval (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
        ((!![0, -(mvPolynomialX (Fin 2) (Fin 2) k).det; 1,
          (mvPolynomialX (Fin 2) (Fin 2) k).trace] :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k)) ij.1 ij.2)) b ∈
        (aeval (R := k) (fun ij : Fin 2 × Fin 2 =>
          aeval (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
            ((!![0, -(mvPolynomialX (Fin 2) (Fin 2) k).det; 1,
              (mvPolynomialX (Fin 2) (Fin 2) k).trace] :
              Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k)) ij.1 ij.2))).range :=
      ⟨b, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at hmem
    refine Algebra.adjoin_le ?_ hmem
    rintro _ ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · show aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2) 0 ∈ _
      rw [map_zero]
      exact zero_mem _
    · show aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
        (-(mvPolynomialX (Fin 2) (Fin 2) k).det) ∈ _
      rw [map_neg, hθdet]
      exact neg_mem (Algebra.subset_adjoin (by simp))
    · show aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2) 1 ∈ _
      rw [map_one]
      exact one_mem _
    · show aeval (R := k) (fun ij : Fin 2 × Fin 2 => x ij.1 ij.2)
        (mvPolynomialX (Fin 2) (Fin 2) k).trace ∈ _
      rw [hθtr]
      exact Algebra.subset_adjoin (by simp)
  · rintro _ (rfl | rfl | rfl)
    · exact trace_universalMatrix_mem_invariants _ _ _
    · exact det_universalMatrix_mem_invariants _ _ _
    · exact det_universalMatrix_mem_invariants _ _ _

/-- The value of the trace function at a representation. -/
theorem lift_trace_universalMatrix {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)} {A : Type*}
    [CommRing A] [Algebra k A] (ρ : Γ →* points G A) (γ : Γ) :
    RepresentationAlgebra.lift ρ (RepresentationAlgebra.universalMatrix (G := G) γ).trace =
      ((ρ γ : GL n A) : Matrix n n A).trace := by
  simp only [Matrix.trace, Matrix.diag, map_sum, RepresentationAlgebra.lift_universalMatrix]

/-- The value of the determinant function at a representation. -/
theorem lift_det_universalMatrix {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)} {A : Type*}
    [CommRing A] [Algebra k A] (ρ : Γ →* points G A) (γ : Γ) :
    RepresentationAlgebra.lift ρ (RepresentationAlgebra.universalMatrix (G := G) γ).det =
      ((ρ γ : GL n A) : Matrix n n A).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, universalMatrix_map_lift]

/-- Two representations at which some invariant function takes different values have different
images in `X_G(Γ)`. -/
theorem characterSchemeQuotientMap_ne_of_lift_ne {Γ : Type*} [Group Γ] {G : Subgroup (GL n k)}
    {f : RepresentationAlgebra Γ G} (hf : f ∈ RepresentationAlgebra.invariants Γ G)
    (ρ₁ ρ₂ : Γ →* G)
    (h : RepresentationAlgebra.lift ((toPoints G).comp ρ₁) f ≠
      RepresentationAlgebra.lift ((toPoints G).comp ρ₂) f) :
    characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ₁) ≠
      characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ₂) := fun he => by
  let t : RepresentationAlgebra.invariants Γ G := ⟨f, hf⟩
  have hmem : ∀ ρ : Γ →* G,
      t - algebraMap k _ (RepresentationAlgebra.lift ((toPoints G).comp ρ₁) f) ∈
        (characterSchemeQuotientMap Γ G (repClosedPoint Γ G ρ)).asIdeal ↔
      RepresentationAlgebra.lift ((toPoints G).comp ρ) f =
        RepresentationAlgebra.lift ((toPoints G).comp ρ₁) f := fun ρ => by
    change RepresentationAlgebra.lift ((toPoints G).comp ρ)
      ((t : RepresentationAlgebra Γ G) - algebraMap k _ _) = 0 ↔ _
    rw [map_sub, AlgHom.commutes, sub_eq_zero]
    rfl
  exact h (((hmem ρ₂).1 (he ▸ (hmem ρ₁).2 rfl)).symm)

/-- The upper unipotent matrix `[[1, 1], [0, 1]]` of `GL₂(k)`. -/
def upperUnipotent (k : Type*) [Field k] : GL (Fin 2) k :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- The points of `X_{GL₂}(ℤ)` over an infinite field: two representations `ℤ → GL₂(k)` have the
same image in the character scheme exactly when the images of the generator have the same trace
and the same determinant. -/
theorem characterSchemeQuotientMap_int_glTwo_eq_iff [Infinite k]
    (ρ₁ ρ₂ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) k))) :
    characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ ρ₁) =
      characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ ρ₂) ↔
    ((ρ₁ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
        ((ρ₂ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace ∧
      ((ρ₁ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det =
        ((ρ₂ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det := by
  have hval : ∀ (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) k))) (γ : Multiplicative ℤ),
      (((toPoints (⊤ : Subgroup (GL (Fin 2) k))).comp ρ γ : points _ k) : GL (Fin 2) k) =
        (ρ γ : GL (Fin 2) k) := fun ρ γ => rfl
  constructor
  · intro he
    by_contra hne
    rcases not_and_or.1 hne with h | h
    · refine characterSchemeQuotientMap_ne_of_lift_ne
        (trace_universalMatrix_mem_invariants _ _ (Multiplicative.ofAdd (1 : ℤ))) ρ₁ ρ₂ ?_ he
      rwa [lift_trace_universalMatrix, lift_trace_universalMatrix, hval, hval]
    · refine characterSchemeQuotientMap_ne_of_lift_ne
        (det_universalMatrix_mem_invariants _ _ (Multiplicative.ofAdd (1 : ℤ))) ρ₁ ρ₂ ?_ he
      rwa [lift_det_universalMatrix, lift_det_universalMatrix, hval, hval]
  · rintro ⟨htr, hdet⟩
    have hinv : ((ρ₁ (Multiplicative.ofAdd (-1 : ℤ)) : GL (Fin 2) k) :
          Matrix (Fin 2) (Fin 2) k).det =
        ((ρ₂ (Multiplicative.ofAdd (-1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det := by
      have key : ∀ ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) k)),
          ((ρ (Multiplicative.ofAdd (-1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det *
            ((ρ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det =
              1 := fun ρ => by
        rw [← Matrix.det_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, ← ofAdd_add,
          neg_add_cancel, ofAdd_zero, map_one, OneMemClass.coe_one, Units.val_one, Matrix.det_one]
      have h1 := key ρ₁
      have h2 := key ρ₂
      rw [hdet] at h1
      have hne : ((ρ₂ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) :
          Matrix (Fin 2) (Fin 2) k).det ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h2
        exact zero_ne_one h2
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    have heq : ∀ f ∈ RepresentationAlgebra.invariants (Multiplicative ℤ)
        (⊤ : Subgroup (GL (Fin 2) k)),
        RepresentationAlgebra.lift ((toPoints _).comp ρ₁) f =
          RepresentationAlgebra.lift ((toPoints _).comp ρ₂) f := by
      intro f hf
      rw [invariants_int_glTwo] at hf
      induction hf using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | rfl | rfl
        · rw [lift_trace_universalMatrix, lift_trace_universalMatrix, hval, hval, htr]
        · rw [lift_det_universalMatrix, lift_det_universalMatrix, hval, hval, hdet]
        · rw [lift_det_universalMatrix, lift_det_universalMatrix, hval, hval, hinv]
      | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
    refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
    change RepresentationAlgebra.lift ((toPoints _).comp ρ₁)
        (f : RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))) = 0 ↔
      RepresentationAlgebra.lift ((toPoints _).comp ρ₂)
        (f : RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))) = 0
    rw [heq f f.2]

/-- The quotient is not the set of orbits: over an infinite field the representation
`1 ↦ [[1, 1], [0, 1]]` of `ℤ` in `GL₂` and the trivial representation have the same image in
`X_{GL₂}(ℤ)`, although no conjugation carries one to the other. -/
theorem characterSchemeQuotientMap_int_upperUnipotent [Infinite k] :
    characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ (zpowersHom _ ⟨upperUnipotent k, Subgroup.mem_top _⟩)) =
      characterSchemeQuotientMap (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k))
        (repClosedPoint _ _ 1) ∧
    ∀ g : (⊤ : Subgroup (GL (Fin 2) k)),
      repConj g (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) k))) ≠
        zpowersHom _ ⟨upperUnipotent k, Subgroup.mem_top _⟩ := by
  constructor
  · rw [characterSchemeQuotientMap_int_glTwo_eq_iff]
    simp only [upperUnipotent, zpowersHom_apply, toAdd_ofAdd, zpow_one, MonoidHom.one_apply,
      OneMemClass.coe_one, Units.val_one, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, mul_one, mul_zero, sub_zero, and_self]
  · intro g h
    have h1 := congrArg (fun ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 2) k)) =>
      ((ρ (Multiplicative.ofAdd (1 : ℤ)) : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 1) h
    simp [upperUnipotent] at h1

/-- The companion matrix with trace `X₀` and determinant `X₁` over `k[X₀, X₁, X₂]/(X₁X₂ - 1)`
gives a representation of `ℤ` in `GL₂` at which the trace function takes the value `X₀`, the
determinant `X₁` and the inverse determinant `X₂`. -/
theorem exists_lift_companion [Infinite k] :
    ∃ φ : RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)) →ₐ[k]
        MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 1 * X 2 - 1 : MvPolynomial (Fin 3) k)},
      φ (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
          (Multiplicative.ofAdd (1 : ℤ))).trace = Ideal.Quotient.mk _ (X 0) ∧
      φ (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
          (Multiplicative.ofAdd (1 : ℤ))).det = Ideal.Quotient.mk _ (X 1) ∧
      φ (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
          (Multiplicative.ofAdd (-1 : ℤ))).det = Ideal.Quotient.mk _ (X 2) := by
  set I : Ideal (MvPolynomial (Fin 3) k) := Ideal.span {(X 1 * X 2 - 1 : MvPolynomial (Fin 3) k)}
  have hde : Ideal.Quotient.mk I (X 1) * Ideal.Quotient.mk I (X 2) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  generalize Ideal.Quotient.mk I (X 0) = t₀ at *
  generalize Ideal.Quotient.mk I (X 1) = d₀ at *
  generalize Ideal.Quotient.mk I (X 2) = e₀ at *
  have hC₁ : (!![0, -d₀; 1, t₀] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) k ⧸ I)) *
      !![t₀ * e₀, 1; -e₀, 0] = 1 := by
    have a1 : 0 * (t₀ * e₀) + -d₀ * -e₀ = 1 := by linear_combination hde
    have a2 : (0 : MvPolynomial (Fin 3) k ⧸ I) * 1 + -d₀ * 0 = 0 := by ring
    have a3 : 1 * (t₀ * e₀) + t₀ * -e₀ = 0 := by ring
    have a4 : (1 : MvPolynomial (Fin 3) k ⧸ I) * 1 + t₀ * 0 = 1 := by ring
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, a1, a2, a3, a4]
  have hC₂ : (!![t₀ * e₀, 1; -e₀, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) k ⧸ I)) *
      !![0, -d₀; 1, t₀] = 1 := by
    have a1 : t₀ * e₀ * 0 + 1 * 1 = (1 : MvPolynomial (Fin 3) k ⧸ I) := by ring
    have a2 : t₀ * e₀ * -d₀ + 1 * t₀ = 0 := by linear_combination (-t₀) * hde
    have a3 : -e₀ * 0 + 0 * 1 = (0 : MvPolynomial (Fin 3) k ⧸ I) := by ring
    have a4 : -e₀ * -d₀ + 0 * t₀ = 1 := by linear_combination hde
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, a1, a2, a3, a4]
  let C₀ : GL (Fin 2) (MvPolynomial (Fin 3) k ⧸ I) :=
    ⟨!![0, -d₀; 1, t₀], !![t₀ * e₀, 1; -e₀, 0], hC₁, hC₂⟩
  let ρ₀ : Multiplicative ℤ →* points (⊤ : Subgroup (GL (Fin 2) k)) (MvPolynomial (Fin 3) k ⧸ I) :=
    (topPoints k (Fin 2) _).comp (zpowersHom _ C₀)
  have h1 : ((ρ₀ (Multiplicative.ofAdd (1 : ℤ)) : points _ _) :
      GL (Fin 2) (MvPolynomial (Fin 3) k ⧸ I)) = C₀ := by
    simp only [ρ₀, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rfl
  have h2 : ((ρ₀ (Multiplicative.ofAdd (-1 : ℤ)) : points _ _) :
      GL (Fin 2) (MvPolynomial (Fin 3) k ⧸ I)) = C₀⁻¹ := by
    simp only [ρ₀, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_neg, zpow_one]
    rfl
  refine ⟨RepresentationAlgebra.lift ρ₀, ?_, ?_, ?_⟩
  · rw [lift_trace_universalMatrix, h1]
    show (!![0, -d₀; 1, t₀] : Matrix (Fin 2) (Fin 2) _).trace = t₀
    rw [Matrix.trace_fin_two_of, zero_add]
  · rw [lift_det_universalMatrix, h1]
    show (!![0, -d₀; 1, t₀] : Matrix (Fin 2) (Fin 2) _).det = d₀
    rw [Matrix.det_fin_two_of]
    ring
  · rw [lift_det_universalMatrix, h2]
    show (!![t₀ * e₀, 1; -e₀, 0] : Matrix (Fin 2) (Fin 2) _).det = e₀
    rw [Matrix.det_fin_two_of]
    ring

/-- A real example of the sources' kind, computed: over an infinite field the ring of functions of
the character scheme `X_{GL₂}(ℤ)` is `k[t, d, d⁻¹]`, written `k[X₀, X₁, X₂]/(X₁X₂ - 1)`, with `t`
the trace and `d` the determinant of the image of the generator. -/
theorem nonempty_ringEquiv_characterScheme_int_glTwo [Infinite k] :
    Nonempty (Γ(characterScheme (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)), ⊤) ≃+*
      MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 1 * X 2 - 1 : MvPolynomial (Fin 3) k)}) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_global (Multiplicative ℤ)
    (⊤ : Subgroup (GL (Fin 2) k))
  obtain ⟨φ, hφ0, hφ1, hφ2⟩ := exists_lift_companion (k := k)
  have hdet : (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (1 : ℤ))).det *
      (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (-1 : ℤ))).det = 1 := by
    rw [← Matrix.det_mul, ← RepresentationAlgebra.universalMatrix_mul, ← ofAdd_add,
      add_neg_cancel, ofAdd_zero, RepresentationAlgebra.universalMatrix_one, Matrix.det_one]
  let v : Fin 3 → RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)) :=
    ![(RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (1 : ℤ))).trace,
      (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (1 : ℤ))).det,
      (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (-1 : ℤ))).det]
  have hv : ∀ i, v i ∈ ({(RepresentationAlgebra.universalMatrix
        (G := (⊤ : Subgroup (GL (Fin 2) k))) (Multiplicative.ofAdd (1 : ℤ))).trace,
      (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (1 : ℤ))).det,
      (RepresentationAlgebra.universalMatrix (G := (⊤ : Subgroup (GL (Fin 2) k)))
        (Multiplicative.ofAdd (-1 : ℤ))).det} :
      Set (RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)))) := by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let s : (MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 1 * X 2 - 1 : MvPolynomial (Fin 3) k)}) →ₐ[k]
      RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 2) k)) :=
    Ideal.Quotient.liftₐ _ (aeval v) fun a ha => by
      have hle : Ideal.span {(X 1 * X 2 - 1 : MvPolynomial (Fin 3) k)} ≤
          RingHom.ker (aeval (R := k) v) := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
          map_mul, aeval_X, aeval_X, map_one]
        exact sub_eq_zero.2 hdet
      exact hle ha
  have hs : ∀ p : MvPolynomial (Fin 3) k, s (Ideal.Quotient.mk _ p) = aeval v p := fun p => rfl
  have hφs : φ.comp s = AlgHom.id k _ := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
    show φ (s (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
    rw [hs, aeval_X]
    fin_cases i
    · exact hφ0
    · exact hφ1
    · exact hφ2
  have hinj : Function.Injective s := fun a b hab => by
    have := congrArg φ hab
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hφs] at this
  have hrange : s.range = RepresentationAlgebra.invariants (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 2) k)) := by
    rw [invariants_int_glTwo]
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem : aeval v p ∈ (aeval (R := k) v).range := ⟨p, rfl⟩
      rw [← Algebra.adjoin_range_eq_range_aeval] at hmem
      refine Algebra.adjoin_le ?_ hmem
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (hv i)
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨Ideal.Quotient.mk _ (X 0), (hs _).trans (aeval_X v 0)⟩
      · exact ⟨Ideal.Quotient.mk _ (X 1), (hs _).trans (aeval_X v 1)⟩
      · exact ⟨Ideal.Quotient.mk _ (X 2), (hs _).trans (aeval_X v 2)⟩
  exact ⟨e.trans ((Subalgebra.equivOfEq _ _ hrange.symm).toRingEquiv.trans
    (AlgEquiv.ofInjective s hinj).symm.toRingEquiv)⟩

end GLTwo

section NonReduced

variable {k : Type*} [Field k]

/-- The character scheme may be non-reduced. Over an infinite field of characteristic two the ring
of functions of the character scheme of the group with two elements in `GL₁` is the group algebra
`k[x]/(x² - 1) = k[x]/(x - 1)²`, in which `x - 1` is nilpotent and not zero. -/
theorem not_isReduced_characterScheme_zmodTwo [Infinite k] [CharP k 2] :
    ¬ AlgebraicGeometry.IsReduced
      (characterScheme (Multiplicative (ZMod 2)) (⊤ : Subgroup (GL (Fin 1) k))) := by
  intro h
  obtain ⟨e⟩ := nonempty_ringEquiv_characterScheme_glOne (k := k) (Multiplicative (ZMod 2))
  have hred : _root_.IsReduced (MonoidAlgebra k (Multiplicative (ZMod 2))) :=
    isReduced_of_injective e.symm e.symm.injective
  have hchar : CharP (MonoidAlgebra k (Multiplicative (ZMod 2))) 2 :=
    CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
      have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
      rw [← map_ofNat (algebraMap k (MonoidAlgebra k (Multiplicative (ZMod 2)))) 2, h2, map_zero])
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hgg : g * g = 1 := by decide
  have hsq : (MonoidAlgebra.of k _ g + 1) ^ 2 =
      (0 : MonoidAlgebra k (Multiplicative (ZMod 2))) := by
    rw [CharTwo.add_sq, ← map_pow, pow_two, hgg, map_one, one_pow, CharTwo.add_self_eq_zero]
  have h0 : MonoidAlgebra.of k _ g + 1 = (0 : MonoidAlgebra k (Multiplicative (ZMod 2))) :=
    IsReduced.eq_zero _ ⟨2, hsq⟩
  have h1 : MonoidAlgebra.of k (Multiplicative (ZMod 2)) g = MonoidAlgebra.of k _ 1 := by
    rw [map_one, ← CharTwo.add_eq_zero]
    exact h0
  exact absurd (MonoidAlgebra.of_injective h1) (by decide)

end NonReduced

section AlgebraicGroup

open scoped TensorProduct

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] {Γ : Type*} [Group Γ]
  {G : Subgroup (GL n k)}

/-- The value at a representation of a polynomial in the entries of a universal matrix. -/
theorem lift_aeval_universalMatrix {A : Type*} [CommRing A] [Algebra k A] (ρ : Γ →* points G A)
    (γ : Γ) (b : MvPolynomial (n × n) k) :
    RepresentationAlgebra.lift ρ (aeval (fun ij : n × n =>
        RepresentationAlgebra.universalMatrix (G := G) γ ij.1 ij.2) b) =
      aeval (fun ij : n × n => ((ρ γ : GL n A) : Matrix n n A) ij.1 ij.2) b := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ij
  rw [RepresentationAlgebra.lift_universalMatrix]

/-- The points `g ∈ G` are dense in the algebraic group: a function on `Hom(ℤ, G)`, the group
itself, that vanishes at every `g ∈ G` is zero. -/
theorem eq_zero_of_forall_lift_zpowersHom_eq_zero
    (r : RepresentationAlgebra (Multiplicative ℤ) G)
    (h : ∀ g : G, RepresentationAlgebra.lift ((toPoints G).comp (zpowersHom G g)) r = 0) :
    r = 0 := by
  obtain ⟨b, N, rfl⟩ := exists_eq_aeval_mul_det_pow G r
  have hb : b ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
    refine mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have h1 := h ⟨g, hg⟩
    rw [map_mul, map_pow, lift_aeval_universalMatrix, lift_det_universalMatrix] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right
      (pow_ne_zero N (Matrix.isUnits_det_units _).ne_zero)
    simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h2
    exact h2
  have h0 := (RepresentationAlgebra.universalRep (Γ := Multiplicative ℤ) (G := G)
    (Multiplicative.ofAdd 1)).2 b hb
  have h0' : aeval (fun ij : n × n => RepresentationAlgebra.universalMatrix (G := G)
      (Multiplicative.ofAdd (1 : ℤ)) ij.1 ij.2) b = 0 := h0
  rw [h0', zero_mul]

/-- The image of a point under a composite of algebra maps. -/
theorem pointsMap_comp_apply {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (M : points G A) :
    pointsMap (ψ.comp φ) M = pointsMap ψ (pointsMap φ M) :=
  Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))

variable (Γ G) in
/-- The universal point of `G`, the universal matrix of the generator of `ℤ`, read in
`R(ℤ, G) ⊗ R(Γ, G)`. -/
def universalPoint :
    points G (RepresentationAlgebra (Multiplicative ℤ) G ⊗[k] RepresentationAlgebra Γ G) :=
  pointsMap Algebra.TensorProduct.includeLeft
    (RepresentationAlgebra.universalRep (Multiplicative.ofAdd (1 : ℤ)))

variable (Γ G) in
/-- The universal representation of `Γ`, read in `R(ℤ, G) ⊗ R(Γ, G)`. -/
def universalRepRight :
    Γ →* points G (RepresentationAlgebra (Multiplicative ℤ) G ⊗[k] RepresentationAlgebra Γ G) :=
  (pointsMap Algebra.TensorProduct.includeRight).comp RepresentationAlgebra.universalRep

variable (Γ G) in
/-- Conjugation by the universal point of `G`: the algebra map `R(Γ, G) → R(ℤ, G) ⊗ R(Γ, G)`
that classifies `γ ↦ x ρ_U(γ) x⁻¹`, where `x` is the universal matrix of the generator of `ℤ`. -/
def universalConj : RepresentationAlgebra Γ G →ₐ[k]
    RepresentationAlgebra (Multiplicative ℤ) G ⊗[k] RepresentationAlgebra Γ G :=
  RepresentationAlgebra.lift
    ((MulAut.conj (universalPoint Γ G)).toMonoidHom.comp (universalRepRight Γ G))

/-- Specialising the universal conjugation. -/
theorem productMap_comp_universalConj {B : Type*} [CommRing B] [Algebra k B]
    (α : RepresentationAlgebra (Multiplicative ℤ) G →ₐ[k] B)
    (β : RepresentationAlgebra Γ G →ₐ[k] B) :
    (Algebra.TensorProduct.productMap α β).comp (universalConj Γ G) =
      RepresentationAlgebra.lift ((MulAut.conj (pointsMap α
        (RepresentationAlgebra.universalRep (Multiplicative.ofAdd (1 : ℤ))))).toMonoidHom.comp
          ((pointsMap β).comp RepresentationAlgebra.universalRep)) := by
  refine (RepresentationAlgebra.comp_lift (Algebra.TensorProduct.productMap α β)
    ((MulAut.conj (universalPoint Γ G)).toMonoidHom.comp (universalRepRight Γ G))).trans ?_
  congr 1
  ext1 γ
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    universalPoint, universalRepRight]
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right]

/-- An element of `R(ℤ, G) ⊗ R(Γ, G)` that vanishes when the first factor is evaluated at any
`g ∈ G` is zero. -/
theorem eq_zero_of_forall_productMap_eq_zero
    (F : RepresentationAlgebra (Multiplicative ℤ) G ⊗[k] RepresentationAlgebra Γ G)
    (h : ∀ g : G, Algebra.TensorProduct.productMap
      ((Algebra.ofId k (RepresentationAlgebra Γ G)).comp
        (RepresentationAlgebra.lift ((toPoints G).comp (zpowersHom G g))))
      (AlgHom.id k (RepresentationAlgebra Γ G)) F = 0) : F = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k (RepresentationAlgebra Γ G)
  let e := TensorProduct.equivFinsuppOfBasisRight
    (M := RepresentationAlgebra (Multiplicative ℤ) G) b
  have key : ∀ (g : G) (F : RepresentationAlgebra (Multiplicative ℤ) G ⊗[k]
      RepresentationAlgebra Γ G)
      (i : Module.Basis.ofVectorSpaceIndex k (RepresentationAlgebra Γ G)),
      RepresentationAlgebra.lift ((toPoints G).comp (zpowersHom G g)) (e F i) =
        b.repr (Algebra.TensorProduct.productMap
          ((Algebra.ofId k (RepresentationAlgebra Γ G)).comp
            (RepresentationAlgebra.lift ((toPoints G).comp (zpowersHom G g))))
          (AlgHom.id k (RepresentationAlgebra Γ G)) F) i := by
    intro g F i
    induction F using TensorProduct.induction_on with
    | zero =>
      rw [LinearEquiv.map_zero, Finsupp.zero_apply, map_zero, map_zero, LinearEquiv.map_zero,
        Finsupp.zero_apply]
    | tmul m v =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, AlgHom.id_apply,
        Algebra.ofId_apply, ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
    | add x y hx hy =>
      rw [LinearEquiv.map_add, Finsupp.add_apply, map_add, hx, hy, map_add, LinearEquiv.map_add,
        Finsupp.add_apply]
  refine e.injective (Finsupp.ext fun i => ?_)
  rw [LinearEquiv.map_zero, Finsupp.zero_apply]
  exact eq_zero_of_forall_lift_zpowersHom_eq_zero _ fun g => by
    rw [key, h g, LinearEquiv.map_zero, Finsupp.zero_apply]

/-- An invariant element takes the same value at a representation over any algebra `A` and at
its conjugate by any `A`-point of `G`. -/
theorem lift_conj_of_mem_invariants {f : RepresentationAlgebra Γ G}
    (hf : f ∈ RepresentationAlgebra.invariants Γ G) {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) (a : points G A) :
    RepresentationAlgebra.lift ((MulAut.conj a).toMonoidHom.comp ρ) f =
      RepresentationAlgebra.lift ρ f := by
  have hμ : universalConj Γ G f = (1 : RepresentationAlgebra (Multiplicative ℤ) G) ⊗ₜ[k] f := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_productMap_eq_zero _ fun g => ?_
    rw [map_sub, sub_eq_zero, ← AlgHom.comp_apply, productMap_comp_universalConj,
      Algebra.TensorProduct.productMap_right_apply, AlgHom.id_apply]
    have h1 : pointsMap ((Algebra.ofId k (RepresentationAlgebra Γ G)).comp
        (RepresentationAlgebra.lift ((toPoints G).comp (zpowersHom G g))))
        (RepresentationAlgebra.universalRep (Multiplicative.ofAdd (1 : ℤ))) =
          constPoint (RepresentationAlgebra Γ G) g := by
      rw [pointsMap_comp_apply, RepresentationAlgebra.pointsMap_lift_universalRep]
      simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
      rfl
    have h2 : (pointsMap (AlgHom.id k (RepresentationAlgebra Γ G))).comp
        RepresentationAlgebra.universalRep =
          RepresentationAlgebra.universalRep (Γ := Γ) (G := G) :=
      MonoidHom.ext fun γ => Subtype.ext (Units.ext (Matrix.ext fun _ _ => rfl))
    rw [h1, h2]
    exact (mem_invariants_iff Γ G f).1 hf g
  have h := congrArg (Algebra.TensorProduct.productMap
    (RepresentationAlgebra.lift (zpowersHom (points G A) a)) (RepresentationAlgebra.lift ρ)) hμ
  rw [← AlgHom.comp_apply, productMap_comp_universalConj,
    Algebra.TensorProduct.productMap_right_apply] at h
  have h1 : pointsMap (RepresentationAlgebra.lift (zpowersHom (points G A) a))
      (RepresentationAlgebra.universalRep (Multiplicative.ofAdd (1 : ℤ))) = a := by
    rw [RepresentationAlgebra.pointsMap_lift_universalRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h2 : (pointsMap (RepresentationAlgebra.lift ρ)).comp RepresentationAlgebra.universalRep =
      ρ :=
    MonoidHom.ext fun γ => RepresentationAlgebra.pointsMap_lift_universalRep ρ γ
  rw [h1, h2] at h
  exact h

end AlgebraicGroup

section AlgebraicGroupQuotient

universe u

variable {n k Γ : Type u} [Fintype n] [DecidableEq n] [Field k] [Group Γ] (G : Subgroup (GL n k))

/-- The quotient map is invariant under the algebraic group, not only under its points over `k`:
for every `k`-algebra `A`, a representation `ρ : Γ → G(A)` and its conjugate by any `A`-point `a`
of `G` give the same `A`-point of `X_G(Γ)`. -/
theorem comp_characterSchemeQuotientMap_conj (A : Type u) [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) (a : points G A) :
    Spec.map (CommRingCat.ofHom
        (RepresentationAlgebra.lift ((MulAut.conj a).toMonoidHom.comp ρ)).toRingHom) ≫
        characterSchemeQuotientMap Γ G =
      Spec.map (CommRingCat.ofHom (RepresentationAlgebra.lift ρ).toRingHom) ≫
        characterSchemeQuotientMap Γ G := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
  ext f
  exact lift_conj_of_mem_invariants f.2 ρ a

/-- `X_G(Γ)` is the categorical quotient of `Hom(Γ, G)` by the algebraic group among affine
schemes: a morphism from `Hom(Γ, G)` to an affine scheme that takes the same value at a
representation over any algebra `A` and at its conjugates by the `A`-points of `G` factors through
the quotient map, in exactly one way; by `comp_characterSchemeQuotientMap_conj` the quotient map
is itself such a morphism. -/
theorem existsUnique_characterSchemeQuotientMap_comp_of_points (B : CommRingCat.{u})
    (f : representationScheme Γ G ⟶ Spec B)
    (hf : ∀ (A : Type u) [CommRing A] [Algebra k A] (ρ : Γ →* points G A) (a : points G A),
      Spec.map (CommRingCat.ofHom
          (RepresentationAlgebra.lift ((MulAut.conj a).toMonoidHom.comp ρ)).toRingHom) ≫ f =
        Spec.map (CommRingCat.ofHom (RepresentationAlgebra.lift ρ).toRingHom) ≫ f) :
    ∃! f' : characterScheme Γ G ⟶ Spec B, characterSchemeQuotientMap Γ G ≫ f' = f := by
  refine existsUnique_characterSchemeQuotientMap_comp Γ G B f fun g => ?_
  have h := hf (RepresentationAlgebra Γ G) RepresentationAlgebra.universalRep
    (constPoint (RepresentationAlgebra Γ G) g)
  rw [RepresentationAlgebra.lift_universalRep] at h
  refine h.trans ?_
  have h1 : CommRingCat.ofHom (AlgHom.id k (RepresentationAlgebra Γ G)).toRingHom =
      𝟙 (CommRingCat.of (RepresentationAlgebra Γ G)) := rfl
  rw [h1, Spec.map_id]
  exact Category.id_comp f

end AlgebraicGroupQuotient

end Matrix.GeneralLinearGroup
