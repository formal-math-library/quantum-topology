import Canon.Other.Proofs.Lemmas.Braid.Artin.Action
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Contravariant

/-!
# The coloured trace of a reversed word

The braiding is invertible and is conjugate to its transpose by the square of a matrix that fixes
colours and weights. So the matrix of a word is conjugate to the transpose of that of the reversed
word, and the two have the same coloured trace.

## Main definitions

* `Canon.FormalQuantumGroup.tensorMatrix`: the tensor power of a matrix.

## Main results

* `Canon.FormalQuantumGroup.colouredTrace_reverse`
-/

noncomputable section

open Matrix

namespace Canon.FormalQuantumGroup

section Positions

variable {R ι : Type*} [CommRing R] [DecidableEq ι] {n : ℕ}

/-- The colours `x` with the pair `p` at the positions of `i`. -/
def setPair (i : Fin (n - 1)) (x : Fin n → ι) (p : ι × ι) : Fin n → ι :=
  Function.update (Function.update x (BraidGroup.left i) p.1) (BraidGroup.right i) p.2

omit [DecidableEq ι] in
lemma setPair_left (i : Fin (n - 1)) (x : Fin n → ι) (p : ι × ι) :
    setPair i x p (BraidGroup.left i) = p.1 := by
  rw [setPair, Function.update_of_ne (BraidGroup.left_ne_right i),
    Function.update_self]

omit [DecidableEq ι] in
lemma setPair_right (i : Fin (n - 1)) (x : Fin n → ι) (p : ι × ι) :
    setPair i x p (BraidGroup.right i) = p.2 :=
  Function.update_self _ _ _

omit [DecidableEq ι] in
lemma setPair_of_ne {i : Fin (n - 1)} (x : Fin n → ι) (p : ι × ι) {q : Fin n}
    (hl : q ≠ BraidGroup.left i) (hr : q ≠ BraidGroup.right i) : setPair i x p q = x q := by
  rw [setPair, Function.update_of_ne hr, Function.update_of_ne hl]

variable [Fintype ι]

/-- An entry on two positions is the sum over the pairs put there. -/
lemma positionMatrix_apply (B : Matrix (ι × ι) (ι × ι) R) (i : Fin (n - 1)) (y x : Fin n → ι) :
    positionMatrix B i y x = ∑ p, if y = setPair i x p then
      B p (x (BraidGroup.left i), x (BraidGroup.right i)) else 0 := by
  rw [positionMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (y (BraidGroup.left i), y (BraidGroup.right i)), if_pos]
    · funext q
      rcases eq_or_ne q (BraidGroup.left i) with rfl | hl
      · exact (setPair_left i x (y (BraidGroup.left i), y (BraidGroup.right i))).symm
      rcases eq_or_ne q (BraidGroup.right i) with rfl | hr
      · exact (setPair_right i x (y (BraidGroup.left i), y (BraidGroup.right i))).symm
      rw [setPair_of_ne _ _ hl hr, h q hl hr]
    · intro p _ hp
      refine if_neg fun e => hp ?_
      rw [e, setPair_left, setPair_right]
    · simp
  · refine (Finset.sum_eq_zero fun p _ => if_neg fun e => h fun q hl hr => ?_).symm
    rw [e, setPair_of_ne _ _ hl hr]

/-- A sum against a column on two positions. -/
lemma sum_mul_positionMatrix (B : Matrix (ι × ι) (ι × ι) R) (i : Fin (n - 1))
    (F : (Fin n → ι) → R) (x : Fin n → ι) :
    ∑ y, F y * positionMatrix B i y x = ∑ p, F (setPair i x p) *
      B p (x (BraidGroup.left i), x (BraidGroup.right i)) := by
  simp only [positionMatrix_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

omit [Fintype ι] in
/-- The transpose on two positions. -/
lemma transpose_positionMatrix (B : Matrix (ι × ι) (ι × ι) R) (i : Fin (n - 1)) :
    (positionMatrix B i)ᵀ = positionMatrix Bᵀ i := Matrix.ext fun y x => by
  rw [Matrix.transpose_apply, positionMatrix, positionMatrix, Matrix.of_apply, Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd (fun p hl hr => (h₁ p hl hr).symm) h₂,
    absurd (fun p hl hr => (h₂ p hl hr).symm) h₁, rfl]

omit [Fintype ι] in
/-- Matrices on two positions along a ring map. -/
lemma map_positionMatrix {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix (ι × ι) (ι × ι) R)
    (i : Fin (n - 1)) : (positionMatrix B i).map f = positionMatrix (B.map f) i :=
  Matrix.ext fun y x => by
    simp only [positionMatrix, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp

/-- Matrices on two positions multiply there. -/
lemma positionMatrix_mul (A B : Matrix (ι × ι) (ι × ι) R) (i : Fin (n - 1)) :
    positionMatrix A i * positionMatrix B i = positionMatrix (A * B) i := by
  refine Matrix.ext fun y x => ?_
  rw [Matrix.mul_apply, sum_mul_positionMatrix]
  simp only [positionMatrix, Matrix.of_apply, setPair_left, setPair_right, Matrix.mul_apply]
  by_cases h : ∀ q, q ≠ BraidGroup.left i → q ≠ BraidGroup.right i → y q = x q
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_pos fun q hl hr => (h q hl hr).trans (setPair_of_ne x p hl hr).symm]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg fun h' => h fun q hl hr => (h' q hl hr).trans (setPair_of_ne x p hl hr), zero_mul]

omit [Fintype ι] in
/-- The identity on two positions. -/
lemma positionMatrix_one (i : Fin (n - 1)) :
    positionMatrix (1 : Matrix (ι × ι) (ι × ι) R) i = 1 := Matrix.ext fun y x => by
  rw [positionMatrix, Matrix.of_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with h'
    · refine Matrix.one_apply_ne fun e => h (funext fun q => ?_)
      rw [Prod.mk.injEq] at e
      rcases eq_or_ne q (BraidGroup.left i) with rfl | hl
      · exact e.1
      rcases eq_or_ne q (BraidGroup.right i) with rfl | hr
      exacts [e.2, h' q hl hr]
    · rfl

/-- An invertible matrix on two positions is invertible. -/
lemma isUnit_positionMatrix {B : Matrix (ι × ι) (ι × ι) R} (h : IsUnit B) (i : Fin (n - 1)) :
    IsUnit (positionMatrix B i) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨⟨positionMatrix ↑U i, positionMatrix (↑U⁻¹) i,
    by rw [positionMatrix_mul, U.mul_inv, positionMatrix_one],
    by rw [positionMatrix_mul, U.inv_mul, positionMatrix_one]⟩, rfl⟩

/-- The tensor power of a matrix. -/
def tensorMatrix (n : ℕ) (G : Matrix ι ι R) : Matrix (Fin n → ι) (Fin n → ι) R :=
  Matrix.of fun y x => ∏ p, G (y p) (x p)

omit [DecidableEq ι] in
lemma tensorMatrix_mul (A B : Matrix ι ι R) :
    tensorMatrix n A * tensorMatrix n B = tensorMatrix n (A * B) := Matrix.ext fun y x => by
  simp only [tensorMatrix, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun p a => A (y p) a * B a (x p)).symm

/-- The tensor power of an invertible matrix is invertible. -/
lemma isUnit_tensorMatrix {G : Matrix ι ι R} (h : IsUnit G) : IsUnit (tensorMatrix n G) := by
  have h1 : tensorMatrix n (1 : Matrix ι ι R) = 1 := Matrix.ext fun y x => by
    simp [tensorMatrix, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  obtain ⟨U, rfl⟩ := h
  exact ⟨⟨tensorMatrix n ↑U, tensorMatrix n ↑U⁻¹, by rw [tensorMatrix_mul, U.mul_inv, h1],
    by rw [tensorMatrix_mul, U.inv_mul, h1]⟩, rfl⟩

/-- The tensor power carries a matrix on two positions as the square carries it. -/
lemma tensorMatrix_mul_positionMatrix {G : Matrix ι ι R} {B B' : Matrix (ι × ι) (ι × ι) R}
    (h : Matrix.kronecker G G * B = B' * Matrix.kronecker G G) (i : Fin (n - 1)) :
    tensorMatrix n G * positionMatrix B i = positionMatrix B' i * tensorMatrix n G := by
  refine Matrix.ext fun y x => ?_
  set l := BraidGroup.left i with hl
  set r := BraidGroup.right i with hr
  have hlr : l ≠ r := BraidGroup.left_ne_right i
  have hsplit : ∀ (a b : Fin n → ι), ∏ p, G (a p) (b p) =
      G (a l) (b l) * G (a r) (b r) *
        ∏ p ∈ (Finset.univ.erase l).erase r, G (a p) (b p) := fun a b => by
    rw [mul_assoc, Finset.mul_prod_erase _ (fun p => G (a p) (b p))
      (Finset.mem_erase.2 ⟨hlr.symm, Finset.mem_univ r⟩),
      Finset.mul_prod_erase _ (fun p => G (a p) (b p)) (Finset.mem_univ l)]
  have hrest : ∀ (a : Fin n → ι) (p : ι × ι) (q : Fin n),
      q ∈ (Finset.univ.erase l).erase r → setPair i a p q = a q := fun a p q hq =>
    setPair_of_ne a p (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1 (Finset.mem_erase.1 hq).1
  have e₁ : (tensorMatrix n G * positionMatrix B i) y x =
      (Matrix.kronecker G G * B) (y l, y r) (x l, x r) *
        ∏ p ∈ (Finset.univ.erase l).erase r, G (y p) (x p) := by
    rw [Matrix.mul_apply, sum_mul_positionMatrix, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorMatrix, Matrix.of_apply, hsplit, hl, setPair_left, ← hl, hr, setPair_right, ← hr,
      Finset.prod_congr rfl fun q hq => by rw [hrest x p q hq]]
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
    ring
  have e₂ : (positionMatrix B' i * tensorMatrix n G) y x =
      (B' * Matrix.kronecker G G) (y l, y r) (x l, x r) *
        ∏ p ∈ (Finset.univ.erase l).erase r, G (y p) (x p) := by
    rw [← Matrix.transpose_apply (positionMatrix B' i * tensorMatrix n G) x y,
      Matrix.transpose_mul, transpose_positionMatrix, Matrix.mul_apply, sum_mul_positionMatrix,
      Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.transpose_apply, tensorMatrix, Matrix.of_apply, hsplit, hl, setPair_left, ← hl, hr,
      setPair_right, ← hr, Finset.prod_congr rfl fun q hq => by rw [hrest y p q hq]]
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    ring
  rw [e₁, e₂, h]

end Positions

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  [Fintype I] [DecidableEq I] {w : List I} {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) (h : IsStandardData D d w)

/-- The braiding is invertible over formal series. -/
theorem isUnit_braidingMatrix : IsUnit (braidingMatrix Λ h) := by
  have hR : IsUnit (rMatrixSeries D d w h) := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [rMatrixSeries, map_mul, PowerSeries.constantCoeff_invOfUnit,
      show PowerSeries.constantCoeff (cartanFactor (gramMatrix D.a d)⁻¹) = 1 by
        simp [cartanFactor, expSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]]
    simp
  obtain ⟨U, hU⟩ := hR.map
    (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ()))
  let E : PowerSeries (Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) k) →
      Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (PowerSeries k) :=
    fun u => Matrix.of fun z x => matrixEntry z x u
  have hmul : ∀ u v, E u * E v = E (u * v) := fun u v => Matrix.ext fun z x => by
    simp only [E, Matrix.mul_apply, Matrix.of_apply, matrixEntry_mul]
  have hone : E 1 = 1 := Matrix.ext fun z x => PowerSeries.ext fun m => by
    rcases eq_or_ne z x with rfl | hzx
    · rcases m with _ | m <;> simp [E]
    · rcases m with _ | m <;> simp [E, Matrix.one_apply_ne hzx]
  let φ : (Σ j, Fin (size j)) × (Σ j, Fin (size j)) ≃ (Fin 2 → Σ j, Fin (size j)) :=
    (piFinTwoEquiv fun _ => Σ j, Fin (size j)).symm
  let ψ : (Σ j, Fin (size j)) × (Σ j, Fin (size j)) ≃ (Fin 2 → Σ j, Fin (size j)) :=
    (Equiv.prodComm _ _).trans φ
  have hB : braidingMatrix Λ h = (E U).submatrix ψ φ := Matrix.ext fun a b => by
    rw [braidingMatrix, Matrix.of_apply, ← hU]
    simp only [E, Matrix.submatrix_apply, Matrix.of_apply]
    rfl
  rw [hB]
  exact ⟨⟨(E U).submatrix ψ φ, (E ↑U⁻¹).submatrix φ ψ,
    by rw [Matrix.submatrix_mul_equiv, hmul, U.mul_inv, hone, Matrix.submatrix_one_equiv],
    by rw [Matrix.submatrix_mul_equiv, hmul, U.inv_mul, hone, Matrix.submatrix_one_equiv]⟩, rfl⟩

variable {g : J → I → ℤ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (g j) (tops j))
  (hg : ∀ j, D.weightLattice.IsDominant (g j))

include hΛ hg in
/-- A word and the reversed word have the same coloured trace. -/
theorem colouredTrace_reverse {n : ℕ} (f : Fin n → J) (u : BraidWord n) :
    colouredTrace Λ h f u.reverse = colouredTrace Λ h f u := by
  obtain ⟨G, hu, hwt, hG⟩ := exists_kronecker_mul_braidingMatrix Λ h hΛ hg
  set φ : Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (PowerSeries k) →+*
      Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (LaurentSeries k) :=
    (algebraMap (PowerSeries k) (LaurentSeries k)).mapMatrix with hφ
  set W := tensorMatrix n G with hW
  have hWu : IsUnit W := isUnit_tensorMatrix hu
  -- each letter
  have hletter : ∀ a : Fin (n - 1) × Bool,
      W * φ (letterBraiding Λ h a) = (φ (letterBraiding Λ h a))ᵀ * W := by
    intro a
    have hpos : W * φ (positionMatrix (braidingMatrix Λ h) a.1) =
        (φ (positionMatrix (braidingMatrix Λ h) a.1))ᵀ * W := by
      rw [hφ, RingHom.mapMatrix_apply, map_positionMatrix, transpose_positionMatrix]
      exact tensorMatrix_mul_positionMatrix hG a.1
    rw [letterBraiding]
    split_ifs
    · exact hpos
    · set X := positionMatrix (braidingMatrix Λ h) a.1
      obtain ⟨V, hV⟩ := (isUnit_positionMatrix (isUnit_braidingMatrix Λ h) a.1 : IsUnit X)
      have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).1 ⟨V, hV⟩
      have h1 : φ X * φ X⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
      have h2 : (φ X⁻¹)ᵀ * (φ X)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc W * φ X⁻¹ = (φ X⁻¹)ᵀ * (φ X)ᵀ * W * φ X⁻¹ := by rw [h2, one_mul]
        _ = (φ X⁻¹)ᵀ * W * (φ X * φ X⁻¹) := by
          rw [mul_assoc ((φ X⁻¹)ᵀ), ← hpos]
          simp only [mul_assoc]
        _ = (φ X⁻¹)ᵀ * W := by rw [h1, mul_one]
  -- each word
  have hword : ∀ v : BraidWord n, W * φ (v.map (letterBraiding Λ h)).prod =
      (φ (v.reverse.map (letterBraiding Λ h)).prod)ᵀ * W := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
        map_mul, map_mul, Matrix.transpose_mul, ← mul_assoc, hletter, mul_assoc, ih, ← mul_assoc]
      simp
  have hP : W * φ (colourPivot Λ f) = φ (colourPivot Λ f) * W := by
    rw [hφ, RingHom.mapMatrix_apply, colourPivot, Matrix.diagonal_map (map_zero _)]
    refine Matrix.ext fun y x => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (W y x)]
    rcases eq_or_ne (W y x) 0 with h0 | h0
    · simp [h0]
    congr 1
    have hp : ∀ p, (y p).1 = (x p).1 ∧ sumWeight Λ (y p) = sumWeight Λ (x p) := fun p =>
      hwt _ _ (Finset.prod_ne_zero_iff.1 (show ∏ p, G (y p) (x p) ≠ 0 from h0) p
        (Finset.mem_univ p))
    simp only [fun p => show (Λ (y p).1).weight (y p).2 = (Λ (x p).1).weight (x p).2 from (hp p).2,
      fun p => (hp p).1]
  obtain ⟨V, hV⟩ := hWu
  refine IsFractionRing.injective (PowerSeries k) (LaurentSeries k) ?_
  rw [colouredTrace, colouredTrace, AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  show Matrix.trace (φ _) = Matrix.trace (φ _)
  set A := φ (u.map (letterBraiding Λ h)).prod with hA
  set P := φ (colourPivot Λ f) with hP'
  have hrev : (φ (u.reverse.map (letterBraiding Λ h)).prod)ᵀ =
      (↑V : Matrix _ _ _) * A * (↑V⁻¹ : Matrix _ _ _) := by
    rw [hA, hV, hword, ← hV, mul_assoc, V.mul_inv, mul_one]
  have hPt : Pᵀ = P := by
    rw [hP', hφ, RingHom.mapMatrix_apply, ← Matrix.transpose_map, colourPivot,
      Matrix.diagonal_transpose]
  rw [map_mul, map_mul, ← hA, ← hP', ← Matrix.trace_transpose, Matrix.transpose_mul, hrev, hPt,
    ← mul_assoc, ← mul_assoc, show P * ↑V = ↑V * P from hV ▸ hP.symm, Matrix.trace_mul_comm,
    ← mul_assoc, ← mul_assoc, V.inv_mul, one_mul, Matrix.trace_mul_comm]

end Canon.FormalQuantumGroup

end
