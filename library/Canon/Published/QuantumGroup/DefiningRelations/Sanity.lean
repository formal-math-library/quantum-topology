import Canon.Published.QuantumGroup.DefiningRelations
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the defining relations of a quantum group

The relations are those of the presentation of `U_q(𝔤)`: they hold for the generators and for
their images under algebra homomorphisms, and elements satisfy them exactly when the homomorphism
from the free algebra to which they belong respects each relation of the presentation. The matrices
of the vector representation of `U_q(𝔰𝔩₃)` satisfy them, and with the matrices of the `E i` and the
`F i` exchanged they do not. The elements `0`, `0` and `1` satisfy them, and `0`, `0` and `0` do not.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

namespace DefiningRelationsSanity

variable {k : Type*} [Field k] {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {B : Type*} [Ring B] [Algebra k B]

/-- The relations for elements of an algebra say that the homomorphism from the free algebra which
sends the free generators to them respects each relation of the presentation of `U_q(𝔤)`. -/
theorem satisfiesRelations_iff (q : kˣ) (R : LatticeDatum C Λ) (e f : I → B) (t : Λ → B) :
    SatisfiesRelations q R e f t ↔ ∀ x y, Uq.Rel k q R x y →
      FreeAlgebra.lift k (Sum.elim e (Sum.elim f t)) x =
        FreeAlgebra.lift k (Sum.elim e (Sum.elim f t)) y := by
  constructor
  · rintro h x y (⟨rfl, rfl⟩ | ⟨μ, ν, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simpa using h.torus_zero
    · simpa using h.torus_add μ ν
    · simpa using h.torus_mul_e μ i
    · simpa using h.torus_mul_f μ i
    · simpa using h.commutator i
    · simpa [sub_eq_zero] using h.commute i j hij
    · simpa [map_qSerre] using h.serre_e i j hij
    · simpa [map_qSerre] using h.serre_f i j hij
  · intro h
    have h1 := h _ _ (Or.inl ⟨rfl, rfl⟩)
    have h2 (μ ν : Λ) := h _ _ (Or.inr (Or.inl ⟨μ, ν, rfl, rfl⟩))
    have h3 (μ : Λ) (i : I) := h _ _ (Or.inr (Or.inr (Or.inl ⟨μ, i, rfl, rfl⟩)))
    have h4 (μ : Λ) (i : I) := h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨μ, i, rfl, rfl⟩))))
    have h5 (i : I) := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
    have h6 (i j : I) (hij : i ≠ j) :=
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))))))
    have h7 (i j : I) (hij : i ≠ j) :=
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)))))))
    have h8 (i j : I) (hij : i ≠ j) :=
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)))))))
    exact
      { torus_zero := by simpa using h1
        torus_add := fun μ ν => by simpa using h2 μ ν
        torus_mul_e := fun μ i => by simpa using h3 μ i
        torus_mul_f := fun μ i => by simpa using h4 μ i
        commutator := fun i => by simpa using h5 i
        commute := fun i j hij => by simpa [sub_eq_zero] using h6 i j hij
        serre_e := fun i j hij => by simpa [map_qSerre] using h7 i j hij
        serre_f := fun i j hij => by simpa [map_qSerre] using h8 i j hij }

/-- The generators of `U_q(𝔤)` satisfy the defining relations, and so do their images under an
algebra homomorphism. -/
theorem satisfiesRelations_map (q : kˣ) (R : LatticeDatum C Λ) (φ : Uq k q R →ₐ[k] B) :
    SatisfiesRelations q R (fun i => φ (Uq.E k q R i)) (fun i => φ (Uq.F k q R i))
      (fun μ => φ (Uq.K k q R μ)) where
  torus_zero := by simp
  torus_add μ ν := by simp [← map_mul, Uq.K_mul_K]
  torus_mul_e μ i := by simp [← map_mul, ← map_smul, Uq.K_mul_E]
  torus_mul_f μ i := by simp [← map_mul, ← map_smul, Uq.K_mul_F]
  commutator i := by simp only [← map_mul, ← map_sub, ← map_smul, Uq.E_mul_F_sub]
  commute i j h := by simp only [← map_mul, Uq.E_mul_F_comm h]
  serre_e i j h := by simp only [← map_qSerre, Uq.qSerre_E h, map_zero]
  serre_f i j h := by simp only [← map_qSerre, Uq.qSerre_F h, map_zero]

/-- The elements `0`, `0` and `1` of the ground field satisfy the relations: they give the
augmentation. -/
theorem satisfiesRelations_zero_one (q : kˣ) (R : LatticeDatum C Λ) :
    SatisfiesRelations q R (fun _ => (0 : k)) (fun _ => 0) (fun _ => 1) where
  torus_zero := rfl
  torus_add _ _ := mul_one 1
  torus_mul_e _ _ := by simp
  torus_mul_f _ _ := by simp
  commutator _ := by simp
  commute _ _ _ := rfl
  serre_e _ _ _ := by simp [qSerre]
  serre_f _ _ _ := by simp [qSerre]

/-- The elements `0`, `0` and `0` of the ground field do not satisfy the relations, as `K 0` is the
unit. -/
theorem not_satisfiesRelations_zero (q : kˣ) (R : LatticeDatum C Λ) :
    ¬ SatisfiesRelations q R (fun _ => (0 : k)) (fun _ => 0) (fun _ => 0) :=
  fun h => zero_ne_one h.torus_zero

/-- The pairings of the root lattice of `𝔰𝔩₃` with the simple roots, in coordinates. -/
theorem pairing_slThree (i : Fin 2) (μ : Fin 2 →₀ ℤ) :
    (RootDatum.rootLattice (CartanDatum.typeA 2)).pairing i μ =
      ![2 * μ 0 - μ 1, 2 * μ 1 - μ 0] i := by
  have h (j : Fin 2) : (RootDatum.rootLattice (CartanDatum.typeA 2)).pairing i
      (Finsupp.single j 1) = CartanMatrix.A 2 j i :=
    (LatticeDatum.pairing_root _ j i).trans (one_mul _)
  have hμ : μ = μ 0 • Finsupp.single 0 1 + μ 1 • Finsupp.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hμ]
  rw [map_add, map_zsmul, map_zsmul, h, h]
  fin_cases i <;> simp [CartanMatrix.A] <;> ring

/-- A quantum Serre element of degree two vanishes if each of its monomials does. -/
theorem qSerre_two_eq_zero (v : kˣ) (x y : B) (h : x * x = 0) (h' : x * y * x = 0) :
    qSerre k v 2 x y = 0 := by
  simp [qSerre, Finset.sum_range_succ, sq, h, h']

/-- The vector representation of `U_q(𝔰𝔩₃)`, for `q ^ 2 ≠ 1`: the matrix units `e_(i, i + 1)` and
`e_(i + 1, i)` and the diagonal matrices with entries `q ^ (μ 0)`, `q ^ (μ 1 - μ 0)` and
`q ^ (-μ 1)` satisfy the relations. -/
theorem satisfiesRelations_slThree (q : kˣ) (hq : q ^ 2 ≠ 1) :
    SatisfiesRelations q (RootDatum.rootLattice (CartanDatum.typeA 2))
      (fun i => Matrix.single i.castSucc i.succ 1) (fun i => Matrix.single i.succ i.castSucc 1)
      (fun μ => Matrix.diagonal fun a => ((q ^ ![μ 0, μ 1 - μ 0, -μ 1] a : kˣ) : k)) where
  torus_zero := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  torus_add μ ν := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    fin_cases a <;> simp <;> ring
  torus_mul_e μ i := by
    ext a b
    rw [pairing_slThree, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
      smul_eq_mul, mul_left_comm, ← Units.val_mul, ← zpow_add, mul_comm]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp <;> congr 1 <;> ring
  torus_mul_f μ i := by
    ext a b
    rw [pairing_slThree, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
      smul_eq_mul, mul_left_comm, ← Units.val_mul, ← zpow_add, mul_comm]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [-zpow_neg] <;> congr 1 <;> ring
  commutator i := by
    have h : (q : k) - (q : k)⁻¹ ≠ 0 := by
      intro h
      refine hq (Units.ext ?_)
      rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
      nth_rewrite 2 [sub_eq_zero.1 h]
      exact mul_inv_cancel₀ q.ne_zero
    have h1 : (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := rfl
    have h2 : (CartanDatum.typeA 2).d i = 1 := rfl
    have h3 : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k)⁻¹ - q) = -1 := by
      rw [← neg_sub (q : k) (q : k)⁻¹, mul_neg, inv_mul_cancel₀ h]
    rw [h1, h2]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [h, h3]
  commute i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp
  serre_e i j h := by
    have h2 : (CartanDatum.typeA 2).serreExp i j = 2 := by revert i j; decide
    rw [h2]
    refine qSerre_two_eq_zero _ _ _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp
  serre_f i j h := by
    have h2 : (CartanDatum.typeA 2).serreExp i j = 2 := by revert i j; decide
    rw [h2]
    refine qSerre_two_eq_zero _ _ _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp

/-- With the matrices of the `E i` and the `F i` exchanged the relations fail, for `q ^ 4 ≠ 1`. -/
theorem not_satisfiesRelations_slThree (q : kˣ) (hq : q ^ 4 ≠ 1) :
    ¬ SatisfiesRelations q (RootDatum.rootLattice (CartanDatum.typeA 2))
      (fun i => Matrix.single i.succ i.castSucc 1) (fun i => Matrix.single i.castSucc i.succ 1)
      (fun μ => Matrix.diagonal fun a => ((q ^ ![μ 0, μ 1 - μ 0, -μ 1] a : kˣ) : k)) := by
  intro h
  have h1 := congrFun (congrFun (h.torus_mul_e (Finsupp.single 0 1) 0) 1) 0
  rw [pairing_slThree] at h1
  have h2 : (q : k)⁻¹ = (q : k) ^ 2 * q := by simpa using h1
  refine hq (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, Units.val_one, pow_succ, pow_succ, ← h2, inv_mul_cancel₀ q.ne_zero]

end DefiningRelationsSanity

end Published.QuantumGroup
