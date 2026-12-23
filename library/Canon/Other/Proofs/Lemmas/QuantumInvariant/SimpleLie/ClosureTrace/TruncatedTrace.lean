import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Rep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonElement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.PairMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Reversal

/-!
# Lattice braidings in the bead calculus of the truncation

In the sum of lattice representations modulo `ℏ ^ N` the beads of a letter, followed by the exchange
of its positions, are the braiding matrix at its positions or its inverse, and the beads that close
a strand are `K_2ρ`. So the bead calculus of the truncation gives the coloured trace modulo `ℏ ^ N`.

## Main definitions

* `Canon.FormalQuantumGroup.truncEntries`: the entries of a series of matrices modulo `ℏ ^ N`.
* `Canon.FormalQuantumGroup.sumTruncRep`: the sum of the representations of the truncation.
* `Canon.FormalQuantumGroup.colourProjection`: the projection to one colour.

## Main results

* `Canon.FormalQuantumGroup.trace_beads_eq_colouredTrace`
-/

noncomputable section

open scoped TensorProduct
open PowerSeries Matrix

namespace Canon.FormalQuantumGroup

section Entries

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The entries of a series of matrices modulo `ℏ ^ N`. -/
def truncEntries (N : ℕ) : PowerSeries (Matrix n n k) →ₐ[k] Matrix n n (TruncScalar k N) :=
  AlgHom.ofLinearMap
    { toFun := fun u => Matrix.of fun i j => Ideal.Quotient.mk _ (matrixEntry i j u)
      map_add' := fun u v => Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Matrix.add_apply, ← map_add]
        exact congrArg _ (PowerSeries.ext fun m => by simp)
      map_smul' := fun r u => Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
        rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul]
        exact congrArg _ (PowerSeries.ext fun m => by simp) }
    (Matrix.ext fun i j => by
      change Ideal.Quotient.mk _ (matrixEntry i j (1 : PowerSeries (Matrix n n k))) = _
      rw [show matrixEntry i j (1 : PowerSeries (Matrix n n k)) = if i = j then 1 else 0 from
        PowerSeries.ext fun m => by
          rw [coeff_matrixEntry, PowerSeries.coeff_one]
          split_ifs <;> simp_all [Matrix.one_apply, PowerSeries.coeff_one], Matrix.one_apply]
      split_ifs <;> simp)
    (fun u v => Matrix.ext fun i j => by
      change Ideal.Quotient.mk _ (matrixEntry i j (u * v)) = _
      rw [matrixEntry_mul, map_sum]
      exact Finset.sum_congr rfl fun l _ => map_mul _ _ _)

@[simp]
theorem truncEntries_apply (N : ℕ) (u : PowerSeries (Matrix n n k)) (i j : n) :
    truncEntries N u i j = Ideal.Quotient.mk _ (matrixEntry i j u) := rfl

theorem truncEntries_X (N : ℕ) :
    truncEntries N (X : PowerSeries (Matrix n n k)) =
      algebraMap (TruncScalar k N) (Matrix n n (TruncScalar k N)) (truncParam k N) := by
  refine Matrix.ext fun i j => ?_
  rw [truncEntries_apply, Matrix.algebraMap_matrix_apply,
    show matrixEntry i j (X : PowerSeries (Matrix n n k)) = if i = j then X else 0 from
      PowerSeries.ext fun m => by
        rw [coeff_matrixEntry, coeff_X]
        rcases eq_or_ne i j with rfl | hij
        · rw [if_pos rfl, coeff_X]
          split_ifs <;> simp
        · rw [if_neg hij, map_zero]
          split_ifs <;> simp [hij]]
  split_ifs <;> simp [truncParam]

end Entries

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) {N : ℕ}

/-- The sum of the representations of the truncation. -/
def sumTruncRep : Truncation D.a d N →ₐ[TruncScalar k N]
    Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (TruncScalar k N) :=
  (blockHom (TruncScalar k N) size).comp (AlgHom.pi fun j => (Λ j).toMatrixRep.truncRep)

theorem sumTruncRep_apply (z : Truncation D.a d N) :
    sumTruncRep Λ z = Matrix.blockDiagonal' fun j => (Λ j).toMatrixRep.truncRep z := rfl

/-- The sum of the representations on the class of a series. -/
theorem sumTruncRep_truncMk (u : PowerSeries (Free I k)) :
    sumTruncRep Λ (truncMk D.a d N u) = truncEntries N (HAdic.extend (sumAction Λ) u) := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨j, a⟩ := x
  obtain ⟨l, b⟩ := y
  rw [sumTruncRep_apply, truncEntries_apply]
  rcases eq_or_ne j l with rfl | hj
  · rw [Matrix.blockDiagonal'_apply_eq, MatrixRep.truncRep_truncMk, MatrixRep.toHom_mk]
    exact congrArg _ (PowerSeries.ext fun m => by
      simp [coeff_extend_sumAction, Matrix.blockDiagonal'_apply_eq])
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, ← map_zero (Ideal.Quotient.mk _)]
    exact congrArg _ (PowerSeries.ext fun m => by
      simp [coeff_extend_sumAction, Matrix.blockDiagonal'_apply_ne _ _ _ hj])

/-- The projection to the colour `j`. -/
def colourProjection (R : Type*) [CommRing R] (j : J) :
    Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) R :=
  Matrix.diagonal fun x => if x.1 = j then 1 else 0

omit [Fintype J] in
theorem colourProjection_mul_self (R : Type*) [CommRing R] [Fintype J] (j : J) :
    colourProjection (size := size) R j * colourProjection R j = colourProjection R j := by
  rw [colourProjection, Matrix.diagonal_mul_diagonal]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, and_self]

/-- The sum of the representations commutes with the projections. -/
theorem commute_sumTruncRep_colourProjection (j : J) (z : Truncation D.a d N) :
    Commute (sumTruncRep Λ z) (colourProjection (TruncScalar k N) j) := by
  refine Matrix.ext fun x y => ?_
  rw [colourProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, sumTruncRep_apply]
  obtain ⟨l, a⟩ := x
  obtain ⟨l', b⟩ := y
  rcases eq_or_ne l l' with rfl | hl
  · rw [mul_comm]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]

/-- The trace on one colour is the trace of the representation. -/
theorem trace_sumTruncRep_mul_colourProjection (j : J) (z : Truncation D.a d N) :
    (sumTruncRep Λ z * colourProjection (TruncScalar k N) j).trace =
      truncFunctional (Λ j).toMatrixRep.plainTrace z := by
  obtain ⟨u, rfl⟩ := truncMk_surjective z
  rw [truncFunctional_truncMk, MatrixRep.plainTrace_apply, map_sum, Matrix.trace, colourProjection,
    sumTruncRep_apply, Fintype.sum_sigma, Finset.sum_eq_single j
      (fun l _ hl => by simp [Matrix.mul_diagonal, hl]) (by simp)]
  exact Finset.sum_congr rfl fun a _ => by simp [Matrix.mul_diagonal]

omit [Algebra ℚ k] [Fintype J] [DecidableEq J] in
/-- The entries of a series put in one leg of the Kronecker square. -/
theorem matrixEntry_singleLeg {ι : Type*} [Fintype ι] [DecidableEq ι] (i : Fin 2)
    (M : PowerSeries (Matrix ι ι k)) (p q : Fin 2 → ι) :
    matrixEntry p q (mapAlgHom ((piKronecker k fun _ : Fin 2 => ι).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Matrix ι ι k) i)) M) =
      matrixEntry (p i) (q i) M * if p i.rev = q i.rev then 1 else 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_matrixEntry, mapAlgHom_apply, coeff_map, RingHom.coe_coe, AlgHom.comp_apply,
    PiTensorProduct.singleAlgHom_apply, piKronecker_tprod, Fin.prod_univ_two]
  split_ifs with e <;> fin_cases i <;> simp_all

/-- The Kronecker square of the sum on the class of a series in two legs. -/
theorem pairMatrix_truncSquare [Fintype I] [DecidableEq I] [IsSymmetrisedCartan D.a d]
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    BraidBeads.pairMatrix (sumTruncRep Λ) (truncSquare D.a d N u) =
      (truncEntries N (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ())
        u)).submatrix (fun p => ![p.1, p.2]) fun p => ![p.1, p.2] := by
  let E : (Fin 2 → Σ j, Fin (size j)) ≃ (Σ j, Fin (size j)) × Σ j, Fin (size j) := piFinTwoEquiv _
  let ψ := ((Matrix.reindexAlgEquiv (TruncScalar k N) (TruncScalar k N) E).toAlgHom.restrictScalars
    k).comp ((truncEntries N).comp
      (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ())))
  have hsub : ∀ z, ψ z = (truncEntries N (HAdic.extend
      (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ()) z)).submatrix
        (fun p => ![p.1, p.2]) fun p => ![p.1, p.2] := fun z => by
    refine Matrix.ext fun a b => ?_
    rfl
  have hx : ∀ x, sumTruncRep Λ (truncSym D.a d N x) = truncEntries N (sumAction Λ x) := fun x => by
    rw [← HAdic.extend_apply_C (sumAction Λ), ← sumTruncRep_truncMk, truncMk_eq_truncEval,
      truncEval_C]
  rw [← hsub, truncSquare, map_truncEval]
  refine DFunLike.congr_fun (truncEval_ext (N := N)
    (ψ := truncEval (N := N)
      (((BraidBeads.pairMatrix (sumTruncRep Λ)).restrictScalars k).comp
        (truncSquareSym D.a d N))) (ψ' := ψ) (truncEval_X _) ?_ fun z => ?_) u
  · simp only [ψ, AlgHom.comp_apply, HAdic.extend_X, truncEntries_X]
    exact AlgHom.commutes (Matrix.reindexAlgEquiv (TruncScalar k N) (TruncScalar k N) E).toAlgHom _
  rw [truncEval_C]
  suffices hs : ((BraidBeads.pairMatrix (sumTruncRep Λ)).restrictScalars k).comp
      (truncSquareSym D.a d N) = ψ.comp (constSeries k _) from DFunLike.congr_fun hs z
  refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => ?_
  have hr : constSeries k (⨂[k] _ : Fin 2, Free I k) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => Free I k) i x) = legSeries i (PowerSeries.C x) := by
    rw [legSeries, mapAlgHom_apply, map_C]
    rfl
  simp only [AlgHom.comp_apply]
  rw [hr, hsub, HAdic.extend_kroneckerRep_legSeries, HAdic.extend_apply_C]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.submatrix_apply, truncEntries_apply, matrixEntry_singleLeg, map_mul]
  match i with
  | 0 =>
    rw [(truncSquareSym_single D.a d N x).1, AlgHom.restrictScalars_apply,
      BraidBeads.pairMatrix_tmul, map_one, hx, truncEntries_apply, Matrix.one_apply, apply_ite
        (Ideal.Quotient.mk _), map_one, map_zero]
    simp
  | 1 =>
    rw [(truncSquareSym_single D.a d N x).2, AlgHom.restrictScalars_apply,
      BraidBeads.pairMatrix_tmul, map_one, hx, truncEntries_apply, Matrix.one_apply, apply_ite
        (Ideal.Quotient.mk _), map_one, map_zero]
    rcases eq_or_ne a.1 b.1 with e | e <;> simp [e]

variable [Fintype I] [DecidableEq I] {w : List I}

omit [Algebra ℚ k] [Fintype I] in
/-- For standard data the roots of the word add up to `2ρ`. -/
theorem IsStandardData.sum_wordRoot (h : IsStandardData D d w) :
    ∑ r : Fin w.length, D.wordRoot w r = D.twoRho := by
  have hD := h.isFiniteType
  rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
    show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot w) from
      Finset.coe_injective (by simp [h.isLongestWord.range_wordRoot hD]),
    Finset.sum_image fun r _ r' _ e => h.isLongestWord.1.wordRoot_injective hD e]

variable [IsSymmetrisedCartan D.a d] (h : IsStandardData D d w)

omit [IsSymmetrisedCartan D.a d] in
include h in
/-- The inverse of the balanced element acts by `K_2ρ`. -/
theorem sumTruncRep_truncBalanced_neg_one (hd : ∀ i, (d i : k) = D.d i) :
    sumTruncRep Λ (truncBalanced D d w N (-1)) = Matrix.diagonal fun x =>
      Ideal.Quotient.mk _ ((QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * 1) ^
        D.weightPairing ((Λ x.1).weight x.2) D.twoRho : (PowerSeries k)ˣ) : PowerSeries k) := by
  have hK : FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)) =
      K D.a d (∑ r, D.wordRoot w r) := by
    rw [K_eq_mk, balancedSeries, cartanSymbol]
    refine congrArg (fun z : Free I k ↦ FormalQuantumGroup.mk D.a d (expSeries (k := k) z))
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 2
    simp [Finsupp.finsetSum_apply]
  rw [sumTruncRep_apply]
  refine Matrix.ext fun x y => ?_
  obtain ⟨j, a⟩ := x
  obtain ⟨l, b⟩ := y
  rcases eq_or_ne j l with rfl | hj
  · rw [Matrix.blockDiagonal'_apply_eq, truncBalanced, MatrixRep.truncRep_truncMk, hK,
      h.sum_wordRoot, LatticeRep.toHom_K _ hd, Matrix.diagonal_apply]
    rw [mul_one, ← QuantumGroup.formalExp_intCast_mul]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [hab]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Matrix.diagonal_apply_ne]
    exact fun e => hj (congrArg Sigma.fst e)

/-- The positive letter is the braiding matrix modulo `ℏ ^ N`. -/
theorem pairMatrix_truncR :
    (BraidBeads.pairMatrix (sumTruncRep Λ) (truncR N h)).submatrix Prod.swap _root_.id =
      (braidingMatrix Λ h).map (Ideal.Quotient.mk _) := by
  rw [truncR, pairMatrix_truncSquare]
  rfl

/-- **The bead calculus of the truncation gives the coloured trace.** On the colours `g` of the
positions the trace of the matrices of the letters against the closing beads is the coloured trace
modulo `ℏ ^ N`. -/
theorem trace_beads_eq_colouredTrace {v : Truncation D.a d N}
    (hv : IsRibbonElement (truncR N h) v) (hG : balancedElement hv = truncBalanced D d w N 1)
    (hd : ∀ i, (d i : k) = D.d i) {m : ℕ} (g : Fin m → J) (u : BraidWord m) :
    ((u.map fun a =>
        BraidBeads.positionPerm (TruncScalar k N) (Σ j, Fin (size j))
            (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) *
          BraidBeads.beadMatrix (sumTruncRep Λ) (Fin m)
            (BraidBeads.letterBeads hv a.2 (BraidGroup.left a.1) (BraidGroup.right a.1))).prod *
      piKronecker (TruncScalar k N) (fun _ : Fin m => Σ j, Fin (size j))
        (PiTensorProduct.tprod (TruncScalar k N) fun p =>
          sumTruncRep Λ (HopfAlgebra.antipode (TruncScalar k N) (balancedElement hv)) *
            colourProjection (TruncScalar k N) (g p))).trace =
      Ideal.Quotient.mk _ (colouredTrace Λ h g u) := by
  set φ : Matrix (Fin m → Σ j, Fin (size j)) (Fin m → Σ j, Fin (size j)) (PowerSeries k) →+*
      Matrix (Fin m → Σ j, Fin (size j)) (Fin m → Σ j, Fin (size j)) (TruncScalar k N) :=
    (Ideal.Quotient.mk _).mapMatrix with hφ
  have hpos : ∀ i : Fin (m - 1),
      BraidBeads.positionPerm (TruncScalar k N) (Σ j, Fin (size j))
            (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) *
          BraidBeads.beadMatrix (sumTruncRep Λ) (Fin m)
            (BraidBeads.letterBeads hv true (BraidGroup.left i) (BraidGroup.right i)) =
        φ (positionMatrix (braidingMatrix Λ h) i) := fun i => by
    rw [BraidBeads.positionPerm_mul_beadMatrix_letterBeads, pairMatrix_truncR, hφ,
      RingHom.mapMatrix_apply, map_positionMatrix]
  have hletter : ∀ a : Fin (m - 1) × Bool,
      BraidBeads.positionPerm (TruncScalar k N) (Σ j, Fin (size j))
            (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) *
          BraidBeads.beadMatrix (sumTruncRep Λ) (Fin m)
            (BraidBeads.letterBeads hv a.2 (BraidGroup.left a.1) (BraidGroup.right a.1)) =
        φ (letterBraiding Λ h a) := by
    rintro ⟨i, _ | _⟩
    · rw [letterBraiding, if_neg Bool.false_ne_true]
      have hinv := BraidBeads.letterMatrix_false_mul_true (sumTruncRep Λ) hv i
      rw [hpos] at hinv
      have hX : IsUnit (positionMatrix (braidingMatrix Λ h) i).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_positionMatrix (isUnit_braidingMatrix Λ h) i)
      have hr : φ (positionMatrix (braidingMatrix Λ h) i) *
          φ (positionMatrix (braidingMatrix Λ h) i)⁻¹ = 1 := by
        rw [← map_mul, Matrix.mul_nonsing_inv _ hX, map_one]
      exact left_inv_eq_right_inv hinv hr
    · rw [letterBraiding, if_pos rfl]
      exact hpos i
  have hpivot : piKronecker (TruncScalar k N) (fun _ : Fin m => Σ j, Fin (size j))
        (PiTensorProduct.tprod (TruncScalar k N) fun p =>
          sumTruncRep Λ (HopfAlgebra.antipode (TruncScalar k N) (balancedElement hv)) *
            colourProjection (TruncScalar k N) (g p)) = φ (colourPivot Λ g) := by
    rw [hG, antipode_truncBalanced, sumTruncRep_truncBalanced_neg_one Λ h hd]
    refine Matrix.ext fun x y => ?_
    rw [piKronecker_tprod, hφ, RingHom.mapMatrix_apply, Matrix.map_apply, colourPivot]
    simp only [colourProjection, Matrix.diagonal_mul_diagonal]
    rcases eq_or_ne x y with rfl | hxy
    · simp only [Matrix.diagonal_apply_eq]
      split_ifs with hg
      · rw [map_prod]
        exact Finset.prod_congr rfl fun p _ => by rw [if_pos (hg p), mul_one]
      · obtain ⟨p, hp⟩ := not_forall.1 hg
        rw [map_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [if_neg hp, mul_zero])
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hxy
      rw [Matrix.diagonal_apply_ne _ hxy, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (Matrix.diagonal_apply_ne _ hp)
  rw [colouredTrace, AddMonoidHom.map_trace, List.map_congr_left (fun a _ => hletter a), hpivot]
  show Matrix.trace _ = Matrix.trace (φ _)
  rw [map_mul, map_list_prod, List.map_map]
  rfl

end Canon.FormalQuantumGroup

end
