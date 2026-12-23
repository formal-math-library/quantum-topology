/-
The fundamental modules of `U_q(sp_4)` and the seven-dimensional module of `U_q(g_2)`.
-/
import Canon.Hopf.FDRep.Dual
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.Lemmas.QuantumGroup.MatrixWeightRep

/-!
# Fundamental modules of rank two

In `CartanDatum.typeB2` and `CartanDatum.typeG2` the root of index `0` is short.  The fundamental
module of that index is four-dimensional for `B₂` and seven-dimensional for `G₂`; the other one
is five-dimensional for `B₂`.  Each is given by matrices on a basis of weight vectors, in which
an arrow through the zero weight carries the factor `[2]` on one side.

## Main definitions

* `QuantumGroup.B2Fundamental.V₁`, `QuantumGroup.B2Fundamental.V₂`.
* `QuantumGroup.G2Fundamental.V`.
-/

namespace QuantumGroup

open Matrix

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

include hq in
/-- At a parameter that is not a root of unity every `q ^ d - q ^ (-d)`, `d ≠ 0`, is non-zero. -/
theorem pow_sub_inv_pow_ne_zero {d : ℕ} (hd : d ≠ 0) :
    ((q ^ d : Kˣ) : K) - (((q ^ d)⁻¹ : Kˣ) : K) ≠ 0 := fun h => by
  refine hq.out (2 * d) (by omega) ?_
  rw [two_mul, pow_add]
  exact (eq_inv_iff_mul_eq_one (a := q ^ d) (b := q ^ d)).1 (Units.ext (sub_eq_zero.1 h))

/-- The quantum integer `[2]` is `v + v⁻¹`. -/
theorem qInt_two_eq {R : Type*} [CommRing R] (v : Rˣ) :
    qInt v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  rw [qInt, Int.sign_eq_one_of_pos two_pos]
  simp [Finset.sum_range_succ]

namespace B2Fundamental

/-- The weights of the five-dimensional module, in fundamental weights. -/
def weight : Fin 5 → Fin 2 → ℤ :=
  ![![0, 1], ![2, -1], ![0, 0], ![-2, 1], ![0, -1]]

/-- The raising matrices. -/
def e : Fin 2 → Matrix (Fin 5) (Fin 5) K :=
  ![Matrix.single 1 2 (qInt q 2) + Matrix.single 2 3 1,
    Matrix.single 0 1 1 + Matrix.single 3 4 1]

/-- The lowering matrices. -/
def f : Fin 2 → Matrix (Fin 5) (Fin 5) K :=
  ![Matrix.single 2 1 1 + Matrix.single 3 2 (qInt q 2),
    Matrix.single 1 0 1 + Matrix.single 4 3 1]

/-- The action of `U_q(sp_4)` on the five-dimensional module. -/
def rep :
    Uq K q (RootDatum.rootLattice CartanDatum.typeB2) →ₐ[K] Matrix (Fin 5) (Fin 5) K :=
  weightRep CartanDatum.typeB2 q weight (e q) (f q)
    (fun i => pow_sub_inv_pow_ne_zero q (CartanDatum.typeB2.d_pos i).ne')
    (fun i j a b => by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        first | (intro; decide) | (intro h; exact absurd (by simp [e]) h))
    (fun i j a b => by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        first | (intro; decide) | (intro h; exact absurd (by simp [f]) h))
    (fun i => by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [weightTorus, weight, CartanDatum.typeB2, e, f, Matrix.mul_apply,
          Matrix.single_apply, qInt_two_eq] <;> field_simp <;> ring)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | simp [e, f, Matrix.add_mul, Matrix.mul_add])
    (fun i j h l hl => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | (simp only [CartanDatum.serreExp, CartanDatum.typeB2, CartanMatrix.B] at hl
           simp at hl
           interval_cases l <;> simp [CartanDatum.serreExp, CartanDatum.typeB2, CartanMatrix.B,
             e, pow_succ, Matrix.add_mul, Matrix.mul_add]))
    (fun i j h l hl => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | (simp only [CartanDatum.serreExp, CartanDatum.typeB2, CartanMatrix.B] at hl
           simp at hl
           interval_cases l <;> simp [CartanDatum.serreExp, CartanDatum.typeB2, CartanMatrix.B,
             f, pow_succ, Matrix.add_mul, Matrix.mul_add]))

/-- The four-dimensional fundamental module `V₁` of `U_q(sp_4)`, of highest weight the
fundamental weight of the short root.

See more: kuperberg-spiders p.11 -/
def V₁ : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2)) where
  V := Fin 4 → K
  ρ := (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4)).toAlgHom.comp
    (B2Spin.rep q fun h => hq.out 4 (by omega) (Units.ext (by simpa using h)))

/-- The five-dimensional fundamental module `V₂` of `U_q(sp_4)`, of highest weight the
fundamental weight of the long root.

See more: kuperberg-spiders p.11 -/
def V₂ : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2)) where
  V := Fin 5 → K
  ρ := (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5)).toAlgHom.comp (rep q)

end B2Fundamental

namespace G2Fundamental

/-- The weights of the seven-dimensional module, in fundamental weights. -/
def weight : Fin 7 → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 1], ![2, -1], ![0, 0], ![-2, 1], ![1, -1], ![-1, 0]]

/-- The raising matrices. -/
def e : Fin 2 → Matrix (Fin 7) (Fin 7) K :=
  ![Matrix.single 0 1 1 + Matrix.single 2 3 (qInt q 2) + Matrix.single 3 4 1 +
      Matrix.single 5 6 1,
    Matrix.single 1 2 1 + Matrix.single 4 5 1]

/-- The lowering matrices. -/
def f : Fin 2 → Matrix (Fin 7) (Fin 7) K :=
  ![Matrix.single 1 0 1 + Matrix.single 3 2 1 + Matrix.single 4 3 (qInt q 2) +
      Matrix.single 6 5 1,
    Matrix.single 2 1 1 + Matrix.single 5 4 1]

omit hq in
/-- The raising matrices shift the weights by the simple roots. -/
theorem e_weight (i j : Fin 2) (a b : Fin 7) (h : e q j a b ≠ 0) :
    weight a i - weight b i = CartanDatum.typeG2.cartan i j := by
  have key : ∀ j a b, e q j a b ≠ 0 → (j, a, b) ∈
      [((0 : Fin 2), (0 : Fin 7), (1 : Fin 7)), (0, 2, 3), (0, 3, 4), (0, 5, 6), (1, 1, 2),
        (1, 4, 5)] := by
    intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [e]
  have := key j a b h
  revert this
  clear h key
  revert i j a b
  decide

omit hq in
/-- The lowering matrices shift the weights by the negatives of the simple roots. -/
theorem f_weight (i j : Fin 2) (a b : Fin 7) (h : f q j a b ≠ 0) :
    weight a i - weight b i = -CartanDatum.typeG2.cartan i j := by
  have key : ∀ j a b, f q j a b ≠ 0 → (j, b, a) ∈
      [((0 : Fin 2), (0 : Fin 7), (1 : Fin 7)), (0, 2, 3), (0, 3, 4), (0, 5, 6), (1, 1, 2),
        (1, 4, 5)] := by
    intro j a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [f]
  have := key j a b h
  revert this
  clear h key
  revert i j a b
  decide

omit hq in
/-- The commutators of the matrices are the torus matrices. -/
theorem commutator (i : Fin 2) :
    (((q ^ CartanDatum.typeG2.d i : Kˣ) : K) - (((q ^ CartanDatum.typeG2.d i)⁻¹ : Kˣ) : K)) •
        (e q i * f q i - f q i * e q i) =
      weightTorus CartanDatum.typeG2 q weight i - weightTorus CartanDatum.typeG2 q (-weight) i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [weightTorus, weight, CartanDatum.typeG2, e, f, Matrix.mul_apply, Matrix.single_apply,
      qInt_two_eq] <;> field_simp <;> ring

/-- The action of `U_q(g_2)` on the seven-dimensional module. -/
def rep :
    Uq K q (RootDatum.rootLattice CartanDatum.typeG2) →ₐ[K] Matrix (Fin 7) (Fin 7) K :=
  weightRep CartanDatum.typeG2 q weight (e q) (f q)
    (fun i => pow_sub_inv_pow_ne_zero q (CartanDatum.typeG2.d_pos i).ne')
    (e_weight q) (f_weight q) (commutator q)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | simp [e, f, Matrix.add_mul, Matrix.mul_add])
    (fun i j h l hl => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | (simp only [CartanDatum.serreExp, CartanDatum.typeG2, CartanMatrix.G₂] at hl
           simp at hl
           interval_cases l <;> simp [CartanDatum.serreExp, CartanDatum.typeG2, CartanMatrix.G₂,
             e, pow_succ, Matrix.add_mul, Matrix.mul_add]))
    (fun i j h l hl => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl h
        | (simp only [CartanDatum.serreExp, CartanDatum.typeG2, CartanMatrix.G₂] at hl
           simp at hl
           interval_cases l <;> simp [CartanDatum.serreExp, CartanDatum.typeG2, CartanMatrix.G₂,
             f, pow_succ, Matrix.add_mul, Matrix.mul_add]))

/-- The seven-dimensional fundamental module `V` of `U_q(g_2)`, of highest weight the fundamental
weight of the short root.

See more: kuperberg-spiders p.11 -/
def V : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) where
  V := Fin 7 → K
  ρ := (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7)).toAlgHom.comp (rep q)

end G2Fundamental

end

end QuantumGroup
