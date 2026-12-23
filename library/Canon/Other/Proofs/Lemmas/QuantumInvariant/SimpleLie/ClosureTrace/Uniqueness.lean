import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeRelations

/-!
# Matrices that exchange the comultiplication of the `F i`

On the square of a sum of lattice representations of dominant weights, a matrix that exchanges
the comultiplication of every `F i` with its opposite is fixed by its columns at the pairs whose
second vector has highest weight, since the `F i` generate everything from those vectors.

## Main definitions

* `Canon.FormalQuantumGroup.pairVec`: the tensor product of two vectors on the square of the sum.
* `Canon.FormalQuantumGroup.IsFExchange`: the exchange at every `F i`.

## Main results

* `Canon.FormalQuantumGroup.eq_top_of_tops`
* `Canon.FormalQuantumGroup.IsFExchange.eq_of_eqOn_tops`
-/

noncomputable section

open Matrix

namespace Canon.FormalQuantumGroup

open QuantumGroup RootDatum.TriangularModel

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j))

/-- The tensor product of two vectors of the sum, the left one in the second place. -/
def pairVec (a c : (Σ j, Fin (size j)) → LaurentSeries k) :
    (Fin 2 → Σ j, Fin (size j)) → LaurentSeries k :=
  fun z => a (z 1) * c (z 0)

omit [Algebra ℚ k] in
/-- A matrix on the second place acts on the left vector. -/
lemma onLeg_one_mulVec_pairVec
    (A : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k))
    (a c : (Σ j, Fin (size j)) → LaurentSeries k) :
    onLeg 1 A *ᵥ pairVec a c = pairVec (A *ᵥ a) c := by
  funext z
  have h := fun x => onLeg_mul_onLeg_apply (k := k) (size := size) 1 A z x
  simp only [map_one, one_mul] at h
  rw [Matrix.mulVec, dotProduct, ← (piFinTwoEquiv fun _ => Σ j, Fin (size j)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [h, pairVec, Matrix.mulVec, dotProduct, Matrix.one_apply, piFinTwoEquiv, Finset.sum_mul,
    mul_assoc]

omit [Algebra ℚ k] in
/-- A matrix on the first place acts on the right vector. -/
lemma onLeg_zero_mulVec_pairVec
    (A : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k))
    (a c : (Σ j, Fin (size j)) → LaurentSeries k) :
    onLeg 0 A *ᵥ pairVec a c = pairVec a (A *ᵥ c) := by
  funext z
  have h := fun x => onLeg_mul_onLeg_apply (k := k) (size := size) A 1 z x
  simp only [map_one, mul_one] at h
  rw [Matrix.mulVec, dotProduct, ← (piFinTwoEquiv fun _ => Σ j, Fin (size j)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [h, pairVec, Matrix.mulVec, dotProduct, Matrix.one_apply, piFinTwoEquiv, Finset.mul_sum,
    mul_left_comm]

variable {g : J → I → ℤ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (g j) (tops j))

include hΛ in
/-- A subspace of the sum that contains every highest weight vector and is stable under the `F i`
is everything. -/
theorem eq_top_of_tops (P : Submodule (LaurentSeries k) ((Σ j, Fin (size j)) → LaurentSeries k))
    (htop : ∀ j, Pi.single ⟨j, tops j⟩ 1 ∈ P)
    (hF : ∀ i, ∀ v ∈ P, sumRep Λ (QuantumGroup.F i) *ᵥ v ∈ P) : P = ⊤ := by
  have hneg : ∀ (y : Pos D (laurentParam (1 : k))), ∀ v ∈ P,
      sumRep Λ (negHom D _ y) *ᵥ v ∈ P := by
    intro y
    induction y using Pos.induction with
    | algebraMap r =>
      intro v hv
      rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      convert P.smul_mem r hv using 1
      funext x
      simp [Matrix.mulVec_diagonal]
    | theta i => intro v hv; rw [negHom_theta]; exact hF i v hv
    | mul a b ha hb =>
      intro v hv
      rw [map_mul, map_mul, ← Matrix.mulVec_mulVec]
      exact ha _ (hb v hv)
    | add a b ha hb =>
      intro v hv
      rw [map_add, map_add, Matrix.add_mulVec]
      exact P.add_mem (ha v hv) (hb v hv)
  have hbasis : ∀ x : Σ j, Fin (size j), Pi.single x (1 : LaurentSeries k) ∈ P := by
    rintro ⟨j, a⟩
    obtain ⟨e, he, htop'⟩ := hΛ j
    obtain ⟨u, hu⟩ := (singularSubmodule D (laurentParam (1 : k)) (g j)).mkQ_surjective
      (e.symm (Pi.single a 1))
    obtain ⟨y, rfl⟩ := (Verma.mk D (laurentParam (1 : k)) (g j)).surjective u
    convert hneg y _ (htop j) using 1
    funext x
    obtain ⟨l, b⟩ := x
    rw [Matrix.mulVec_single_one, Matrix.col_apply, sumRep_apply]
    rcases eq_or_ne l j with rfl | hl
    · rw [Matrix.blockDiagonal'_apply_eq]
      have hb := congrFun ((congrArg e hu).trans (e.apply_symm_apply _)) b
      rw [← mul_one y, ← Verma.negHom_smul, map_smul, he, htop', Matrix.mulVec_single_one,
        Matrix.col_apply] at hb
      rw [hb, Pi.single_apply, Pi.single_apply]
      simp
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hl, Pi.single_eq_of_ne]
      simp [hl]
  refine eq_top_iff.2 fun v _ => ?_
  rw [pi_eq_sum_univ' v]
  refine P.sum_mem fun x _ => P.smul_mem _ ?_
  convert hbasis x

/-- The matrix exchanges the comultiplication of every `F i` with its opposite. -/
def IsFExchange
    (X : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k)) : Prop :=
  ∀ i, X * (onLeg 0 (sumRep Λ (QuantumGroup.F i)) *
          onLeg 1 (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1))) +
        onLeg 1 (sumRep Λ (QuantumGroup.F i))) =
      (onLeg 1 (sumRep Λ (QuantumGroup.F i)) *
          onLeg 0 (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1))) +
        onLeg 0 (sumRep Λ (QuantumGroup.F i))) * X

/-- The R-matrix exchanges at every `F i`. -/
lemma isFExchange_rValue [Fintype I] [DecidableEq I] {w : List I} (h : IsStandardData D d w) :
    IsFExchange Λ (rValue Λ h) :=
  rValue_mul_comul_F Λ h

include hΛ in
/-- Two exchanging matrices with the same columns at the pairs with second vector of highest
weight are equal. -/
theorem IsFExchange.eq_of_eqOn_tops
    {X Y : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k)}
    (hX : IsFExchange Λ X) (hY : IsFExchange Λ Y)
    (htop : ∀ z x : Fin 2 → Σ j, Fin (size j), (∃ j, x 1 = ⟨j, tops j⟩) → X z x = Y z x) :
    X = Y := by
  let P : Submodule (LaurentSeries k) ((Σ j, Fin (size j)) → LaurentSeries k) :=
    { carrier := {a | ∀ γ c, X *ᵥ pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ a) c =
        Y *ᵥ pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ a) c}
      zero_mem' := fun γ c => by
        have h0 : pairVec (0 : (Σ j, Fin (size j)) → LaurentSeries k) c = 0 :=
          funext fun z => zero_mul _
        rw [Matrix.mulVec_zero, h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
      add_mem' := fun {a b} ha hb γ c => by
        rw [Matrix.mulVec_add, show pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ a +
          sumRep Λ (QuantumGroup.K γ) *ᵥ b) c = pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ a) c +
            pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ b) c from funext fun z => add_mul _ _ _,
          Matrix.mulVec_add, Matrix.mulVec_add, ha, hb]
      smul_mem' := fun r a ha γ c => by
        rw [Matrix.mulVec_smul, show pairVec (r • (sumRep Λ (QuantumGroup.K γ) *ᵥ a)) c =
          r • pairVec (sumRep Λ (QuantumGroup.K γ) *ᵥ a) c from funext fun z => mul_assoc _ _ _,
          Matrix.mulVec_smul, Matrix.mulVec_smul, ha] }
  have hP : P = ⊤ := eq_top_of_tops Λ hΛ P (fun j γ c => ?_) fun i a ha γ c => ?_
  · refine Matrix.ext fun z x => ?_
    have e := congrFun ((hP ▸ Submodule.mem_top : (Pi.single (x 1) 1) ∈ P) 0
      (Pi.single (x 0) 1)) z
    rw [QuantumGroup.K_zero, map_one, Matrix.one_mulVec,
      show pairVec (Pi.single (x 1) (1 : LaurentSeries k)) (Pi.single (x 0) 1) = Pi.single x 1 from
        funext fun y => by simp [pairVec, Pi.single_apply, funext_iff, Fin.forall_fin_two, ite_and],
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
    exact e
  · refine funext fun z => Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_ne (x 1) ⟨j, tops j⟩ with hx | hx
    · show X z x * _ = Y z x * _
      rw [htop z x ⟨j, hx⟩]
    · simp [pairVec, sumRep_K, Matrix.mulVec_diagonal, hx]
  · have hKF := congrArg (sumRep Λ) (QuantumGroup.K_mul_F (R := D.rootLattice)
      (q := laurentParam (1 : k)) γ i)
    rw [map_mul, map_smul, map_mul] at hKF
    rw [Matrix.mulVec_mulVec, hKF, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    set r := ((laurentParam (1 : k) ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) :
      (LaurentSeries k)ˣ) : LaurentSeries k)
    set b := sumRep Λ (QuantumGroup.K γ) *ᵥ a with hb
    rw [show pairVec (r • (sumRep Λ (QuantumGroup.F i) *ᵥ b)) c =
      r • pairVec (sumRep Λ (QuantumGroup.F i) *ᵥ b) c from funext fun z => mul_assoc _ _ _,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    have eX := congrArg (· *ᵥ pairVec b c) (hX i)
    have eY := congrArg (· *ᵥ pairVec b c) (hY i)
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
      onLeg_one_mulVec_pairVec, onLeg_zero_mulVec_pairVec] at eX eY
    have hXY : X *ᵥ pairVec b c = Y *ᵥ pairVec b c := ha γ c
    have hKK : ∀ c', X *ᵥ pairVec (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) *ᵥ b) c' =
        Y *ᵥ pairVec (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) *ᵥ b) c' := fun c' => by
      rw [hb, Matrix.mulVec_mulVec, ← map_mul, QuantumGroup.K_mul_K]
      exact ha _ c'
    rw [hKK, hXY] at eX
    exact add_left_cancel (eX.trans eY.symm)

end Canon.FormalQuantumGroup

end
