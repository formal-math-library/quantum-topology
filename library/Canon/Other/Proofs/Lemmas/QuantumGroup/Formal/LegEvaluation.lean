import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation

/-!
# Evaluation on the legs of a Kronecker product

A matrix representation of `U_ℏ` that evaluates to a representation of the quantum group over
Laurent series still does so when it is placed in one leg of a Kronecker product of matrix
representations, and different legs have commuting images.

## Main definitions

* `Canon.legMatrix`: matrices of one factor as matrices on a tensor product.
* `Canon.FormalQuantumGroup.legRep`, `legPi`: the two representations in a leg.

## Main results

* `Canon.FormalQuantumGroup.Evaluates.leg`: evaluation in a leg.
-/

open scoped TensorProduct

noncomputable section

namespace Canon

section LegMatrix

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*}
  [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

variable (k m) in
/-- The matrices of the `i`-th factor as matrices on the tensor product, with the identity in the
other factors. -/
def legMatrix (i : ι) : Matrix (m i) (m i) k →ₐ[k] Matrix (∀ j, m j) (∀ j, m j) k :=
  (piKronecker k m).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun j ↦ Matrix (m j) (m j) k) i)

/-- An entry of a matrix placed in one factor. -/
theorem legMatrix_apply (i : ι) (M : Matrix (m i) (m i) k) (x y : ∀ j, m j) :
    legMatrix k m i M x y = if (∀ j, j ≠ i → x j = y j) then M (x i) (y i) else 0 := by
  rw [legMatrix, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, piKronecker_tprod]
  split_ifs with h
  · rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj, h j hj]) (by simp), Pi.mulSingle_eq_same]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, Matrix.one_apply_ne hne])

/-- Matrices in different factors commute. -/
theorem commute_legMatrix {i j : ι} (h : i ≠ j) (M : Matrix (m i) (m i) k)
    (N : Matrix (m j) (m j) k) : Commute (legMatrix k m i M) (legMatrix k m j N) := by
  simp only [legMatrix, AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply]
  exact (Commute.tprod (Pi.mulSingle_commute h _ _)).map _

end LegMatrix

namespace FormalQuantumGroup

open PowerSeries

/-- Placing a series of matrices in a leg commutes with reading it as Laurent series. -/
theorem laurentMatrix_legMatrix {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (i : ι)
    (u : PowerSeries (Matrix (m i) (m i) k)) :
    laurentMatrix k (∀ j, m j) (mapAlgHom (legMatrix k m i) u) =
      legMatrix (LaurentSeries k) m i (laurentMatrix k (m i) u) := by
  refine Matrix.ext fun x y ↦ ?_
  rw [laurentMatrix_apply, legMatrix_apply, laurentMatrix_apply]
  split_ifs with h
  · refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun N ↦ ?_)
    rw [coeff_matrixEntry, coeff_matrixEntry, mapAlgHom_apply, coeff_map, RingHom.coe_coe,
      legMatrix_apply, if_pos h]
  · rw [← map_zero (HahnSeries.ofPowerSeries ℤ k)]
    refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun N ↦ ?_)
    rw [coeff_matrixEntry, mapAlgHom_apply, coeff_map, RingHom.coe_coe, legMatrix_apply, if_neg h,
      map_zero]

namespace Evaluates

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {L : Type*} [Field L]
  {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {A A' : Type*} [Ring A]
  [Algebra L A] [Ring A'] [Algebra L A'] {D : CartanDatum I} {d : I → kˣ} {q : Lˣ}
  {σ : PowerSeries k →+* L} {ι : PowerSeries B →+* A} {ι' : PowerSeries B' →+* A'}
  {φ : Free I k →ₐ[k] PowerSeries B} {π : QuantumGroup D.rootLattice q →ₐ[L] A} {h : I → B}

/-- Evaluation is carried along compatible maps. -/
theorem map (hev : Evaluates D d q σ ι φ π h) (g : B →ₐ[k] B') (G : A →ₐ[L] A')
    (hs : ∀ (s : PowerSeries k) (u : PowerSeries B'), ι' (scalarSeries s * u) = σ s • ι' u)
    (hG : ∀ u, ι' (mapAlgHom g u) = G (ι u)) :
    Evaluates D d q σ ι' ((mapAlgHom g).comp φ) (G.comp π) fun i ↦ g (h i) where
  map_scalar := hs
  map_q := hev.map_q
  symm := hev.symm
  action_H i := by rw [AlgHom.comp_apply, hev.action_H, mapAlgHom_apply, map_C, RingHom.coe_coe]
  commute_H i j := (hev.commute_H i j).map g
  map_E i := by rw [AlgHom.comp_apply, hG, hev.map_E, AlgHom.comp_apply]
  map_F i := by rw [AlgHom.comp_apply, hG, hev.map_F, AlgHom.comp_apply]
  map_Ki i := by
    rw [← map_smul g, ← mapAlgHom_expSeries_apply, hG, hev.map_Ki, AlgHom.comp_apply]

end Evaluates

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {q : (LaurentSeries k)ˣ} {Λ : Type*} {size : Λ → ℕ} {n : ℕ}

/-- A representation in the leg `p` of a Kronecker product, by series of matrices. -/
def legRep (φ : ∀ l, MatrixRep D.a d (size l)) (l : Fin n → Λ) (p : Fin n) :
    Free I k →ₐ[k] PowerSeries (Matrix (∀ i, Fin (size (l i))) (∀ i, Fin (size (l i))) k) :=
  (mapAlgHom (legMatrix k (fun i ↦ Fin (size (l i))) p)).comp (φ (l p)).action

/-- A representation over Laurent series in the leg `p` of a Kronecker product. -/
def legPi (π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k))
    (l : Fin n → Λ) (p : Fin n) :
    QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (∀ i, Fin (size (l i))) (∀ i, Fin (size (l i))) (LaurentSeries k) :=
  (legMatrix (LaurentSeries k) (fun i ↦ Fin (size (l i))) p).comp (π (l p))

variable {φ : ∀ l, MatrixRep D.a d (size l)}
  {π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
    Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k)}
  {h : ∀ l, I → Matrix (Fin (size l)) (Fin (size l)) k}

/-- A representation that evaluates over Laurent series does so in every leg. -/
theorem Evaluates.leg
    (hev : ∀ l, Evaluates D d q (HahnSeries.ofPowerSeries ℤ k) (laurentMatrix k (Fin (size l)))
      (φ l).action (π l) (h l))
    (l : Fin n → Λ) (p : Fin n) :
    Evaluates D d q (HahnSeries.ofPowerSeries ℤ k) (laurentMatrix k (∀ i, Fin (size (l i))))
      (legRep φ l p) (legPi π l p)
      fun i ↦ legMatrix k (fun j ↦ Fin (size (l j))) p (h (l p) i) :=
  (hev (l p)).map (legMatrix k (fun j ↦ Fin (size (l j))) p)
    (legMatrix (LaurentSeries k) (fun j ↦ Fin (size (l j))) p) laurentMatrix_scalarSeries_mul
    (laurentMatrix_legMatrix (m := fun j ↦ Fin (size (l j))) p)

/-- The series representations in different legs commute. -/
theorem commute_legRep (φ : ∀ l, MatrixRep D.a d (size l)) (l : Fin n → Λ) {p p' : Fin n}
    (hp : p ≠ p') (x y : Free I k) : Commute (legRep φ l p x) (legRep φ l p' y) :=
  HAdic.commute_of_coeff fun a b ↦ by
    simpa [legRep, mapAlgHom_apply] using
      commute_legMatrix (m := fun j ↦ Fin (size (l j))) (k := k) hp _ _

omit [Algebra ℚ k] in
/-- The representations over Laurent series in different legs commute. -/
theorem commute_legPi (π : ∀ l, QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k))
    (l : Fin n → Λ) {p p' : Fin n} (hp : p ≠ p') (x y : QuantumGroup D.rootLattice q) :
    Commute (legPi π l p x) (legPi π l p' y) :=
  commute_legMatrix hp _ _

omit [Algebra ℚ k] in
/-- Nilpotency of root vectors is carried to the legs. -/
theorem isRootNilpotent_legPi [DecidableEq I] {N : ℕ} {w : List I}
    (hE : ∀ l r, π l (QuantumGroup.rootVectorE D.rootLattice q w r ^ N) = 0)
    (hF : ∀ l r, π l (QuantumGroup.rootVectorF D.rootLattice q w r ^ N) = 0)
    (l : Fin n → Λ) (p p' : Fin n) :
    QuantumGroup.IsRootNilpotent (legPi π l p) (legPi π l p') N w := fun r ↦
  ⟨by rw [legPi, AlgHom.comp_apply, hE, map_zero],
    by rw [legPi, AlgHom.comp_apply, hF, map_zero]⟩

end FormalQuantumGroup

end Canon

end
