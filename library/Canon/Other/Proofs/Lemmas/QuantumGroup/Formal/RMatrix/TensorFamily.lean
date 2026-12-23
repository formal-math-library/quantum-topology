import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.KroneckerHexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Weights

/-!
# Evaluation of tensor products of matrix representations

The representation on the Kronecker product of two members of a family by the Drinfeld–Jimbo
comultiplication evaluates over Laurent series to the comultiplication followed by the two
representations, and if the `K γ` act diagonally on the members they do so on the product, the
weights adding.

## Main definitions

* `Canon.FormalQuantumGroup.tensorPi`: the representation over Laurent series.
* `Canon.FormalQuantumGroup.tensorCartanValue`: the values of the `H i`.

## Main results

* `Canon.FormalQuantumGroup.evaluates_tensor`, `tensorPi_K`.
-/

open scoped TensorProduct Matrix

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

/-- Renaming the indices commutes with reading series of matrices as Laurent series. -/
theorem laurentMatrix_reindex {k : Type*} [CommRing k] {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (u : PowerSeries (Matrix m m k)) :
    laurentMatrix k n (mapAlgHom (Matrix.reindexAlgEquiv k k e).toAlgHom u) =
      Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k) e (laurentMatrix k m u) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    laurentMatrix_apply, laurentMatrix_apply]
  refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun N ↦ ?_)
  simp [coeff_matrixEntry, mapAlgHom_apply, coeff_map]

/-- A diagonal matrix of one factor is diagonal on the tensor product. -/
theorem legMatrix_diagonal {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (i : ι) (f : m i → k) :
    legMatrix k m i (Matrix.diagonal f) = Matrix.diagonal fun x ↦ f (x i) := by
  refine Matrix.ext fun x y ↦ ?_
  rw [legMatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exact absurd (funext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        exacts [h2, h1 j hj]) hxy
    · rfl
    · rfl

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I}
  {q : (LaurentSeries k)ˣ} {Λ : Type*} {size : Λ → ℕ}

/-- The representation over Laurent series on the product of two members: the comultiplication
followed by the two, with the indices renamed. -/
def tensorPi (π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k)) (l : Fin 2 → Λ) :
    QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (Fin (Fintype.card (∀ i, Fin (size (l i)))))
          (Fin (Fintype.card (∀ i, Fin (size (l i)))))
        (LaurentSeries k) :=
  (Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k)
      (Fintype.equivFin (∀ i, Fin (size (l i))))).toAlgHom.comp
    (QuantumGroup.twistedComulPair (legPi π l 0) (legPi π l 1)
      (commute_legPi π l (show (0 : Fin 2) ≠ 1 by decide)))

/-- The values of the `H i` on the product of two members. -/
def tensorCartanValue (h : ∀ l, I → Matrix (Fin (size l)) (Fin (size l)) k) (l : Fin 2 → Λ)
    (i : I) :
    Matrix (Fin (Fintype.card (∀ i, Fin (size (l i)))))
        (Fin (Fintype.card (∀ i, Fin (size (l i))))) k :=
  Matrix.reindexAlgEquiv k k (Fintype.equivFin (∀ i, Fin (size (l i))))
    (legMatrix k (fun j ↦ Fin (size (l j))) 0 (h (l 0) i) +
      legMatrix k (fun j ↦ Fin (size (l j))) 1 (h (l 1) i))

variable {d : I → kˣ} {φ : ∀ l, MatrixRep D.a d (size l)}
  {π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
    Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k)}
  {h : ∀ l, I → Matrix (Fin (size l)) (Fin (size l)) k}

/-- The tensor representation of two evaluating members evaluates. -/
theorem evaluates_tensor
    (hev : ∀ l, Evaluates D d q (HahnSeries.ofPowerSeries ℤ k)
      (laurentMatrix k (Fin (size l))) (φ l).action (π l) (h l))
    (hΔ : ∀ r, Rel d D.a r →
      HAdic.extend (drinfeldJimboComul d) r ∈
        relationIdeal d D.a 2)
    (l : Fin 2 → Λ) :
    Evaluates D d q (HahnSeries.ofPowerSeries ℤ k)
      (laurentMatrix k (Fin (Fintype.card (∀ i, Fin (size (l i))))))
      (MatrixRep.tensor φ (drinfeldJimboComul d) hΔ l).action (tensorPi π l)
      (tensorCartanValue h l) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hK : kroneckerRep (fun l ↦ (φ l).action) l =
      pairEval (legRep φ l 0) (legRep φ l 1) (commute_legRep φ l h01) :=
    PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ by
      simp only [AlgHom.comp_apply, kroneckerRep, tensorPowerLift_single, pairEval_single]
      match i with
      | 0 => rfl
      | 1 => rfl
  have key := ((Evaluates.leg hev l 0).comulAction (commute_legRep φ l h01)
    (Evaluates.leg hev l 1)).map
    (Matrix.reindexAlgEquiv k k (Fintype.equivFin (∀ i, Fin (size (l i))))).toAlgHom
    (Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k)
      (Fintype.equivFin (∀ i, Fin (size (l i))))).toAlgHom
    laurentMatrix_scalarSeries_mul (laurentMatrix_reindex _)
  have e : (MatrixRep.tensor φ (drinfeldJimboComul d) hΔ l).action =
      (mapAlgHom (Matrix.reindexAlgEquiv k k
        (Fintype.equivFin (∀ i, Fin (size (l i))))).toAlgHom).comp
        (comulAction d (legRep φ l 0) (legRep φ l 1)
            (commute_legRep φ l h01)) := by
    show (mapAlgHom _).comp ((HAdic.extend _).comp _) = _
    rw [comulAction, hK]
  rw [e]
  exact key

omit [Algebra ℚ k] in
/-- When the `K γ` act diagonally by powers of `q` on the members they do so on the product, with
the sums of the weights. -/
theorem tensorPi_K {μ : ∀ l, Fin (size l) → I → ℤ}
    (hK : ∀ l γ, π l (QuantumGroup.K γ) = Matrix.diagonal fun a ↦
      ((q ^ D.weightPairing (μ l a) γ : (LaurentSeries k)ˣ) : LaurentSeries k))
    (l : Fin 2 → Λ) (γ : I →₀ ℤ) :
    tensorPi π l (QuantumGroup.K γ) = Matrix.diagonal fun a ↦
      ((q ^ D.weightPairing (μ (l 0) ((Fintype.equivFin (∀ i, Fin (size (l i)))).symm a 0) +
        μ (l 1) ((Fintype.equivFin (∀ i, Fin (size (l i)))).symm a 1)) γ :
          (LaurentSeries k)ˣ) : LaurentSeries k) := by
  simp only [tensorPi, AlgHom.comp_apply, QuantumGroup.twistedComulPair_K, legPi, hK]
  rw [legMatrix_diagonal, legMatrix_diagonal, Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun a b ↦ ?_
  simp [Matrix.diagonal_apply, D.weightPairing_add_left, zpow_add]

end Canon.FormalQuantumGroup

end
