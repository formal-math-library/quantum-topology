/-
Tests for `U_t(sl_N)` with its standard ribbon structure and its defining representation.
-/
import Canon.QuantumGroup.QuantumDModule.SlN
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNHecke
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbonSign
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialModules
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.TypeADet
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FinCases

/-!
# Tests for the defining representation and the standard structure of `U_t(sl_N)`

* The form `N (x, y)` for `N = 2, 3`, and the values of the generators on the defining
  representation: `e_1` is its highest weight vector, `e_N` its lowest.
* The defining representation is of type 1; a character with `K_λ = (-1)^λ` is not.
* Values of a standard structure: the braiding on `e_1 ⊗ e_b`, `R` on `e_a ⊗ e_N`, the ribbon
  element on `e_1` and on the trivial module.
* In the algebra `E_i` is not zero, `K_x K_y = K_(x+y)`, `E_i F_i ≠ F_i E_i` and
  `K_x E_i = t^(x_i) E_i K_x`; for `N = 3` the Serre relation holds with the coefficient
  `t + t⁻¹` and with no other, and `E_1`, `E_2` do not commute, while for `N = 4` the generators
  `E_1`, `E_3` do. For `N = 3` the classes of weights modulo roots give a character of order
  three. At `t² = 1`, outside the domain, `E_i` and `F_i` commute.
* For every `N` the generators `E_i` and `E_j` commute exactly when the `i`-th and the `j`-th simple
  root are not neighbours; the root lattice grades the algebra, and `K_x` multiplies the degree `μ`
  by `t^{(x, μ)}`; for generic `t`, over the rational functions say, the `K_x` are different.
* For `N ≥ 3` the algebra has no irreducible module of dimension two.
* The coproduct and the counit on the generators: `Δ E_i = E_i ⊗ K_α + 1 ⊗ E_i`. The coproduct is
  the opposite of the one of `CartanDatum.simplyConnectedQuantumGroup`.
* On the defining representation for `N = 2`, `q = 2`, the torus part of `R` and the number `1/8`
  have the standard values on the extreme vectors; the identity has them neither as `R` nor as
  ribbon element, and the inverses do not have them either.
* The braiding of a standard structure on all `e_a ⊗ e_b`, the Hecke relation
  `(σ - t^(1-1/N)) (σ + t^(-1-1/N)) = 0`, and an eigenvector for each of the two eigenvalues.
* The quantum group with the generators `K_i^{±1}` of the simple roots alone is a Hopf subalgebra
  with which the `K_λ` generate the algebra; it does not contain `K_(ω_1)`, so that for a standard
  structure the L-operator of the defining representation has no values in it.
* For `N = 2`, `q = 2` a standard structure exists; the one carried by the trivial modules alone
  is not standard, nor is the structure with the same R-matrix and the other ribbon element, that
  times the sign `(-1)^x` on the weight `x`.
-/

noncomputable section

namespace QuantumGroup.SlN.Sanity

universe u

open TensorProduct
open CartanDatum.simplyConnectedQuantumGroup (E F K)

/-- `N (x, y)` for `N = 2`. -/
theorem form_one (x y : Fin 1 → ℤ) : form 1 x y = x 0 * y 0 := by
  simp [form, CartanDatum.scaledWeightForm, dotProduct, Matrix.mulVec, CartanDatum.typeA,
    CartanDatum.ofSymm, Matrix.adjugate_fin_one]

/-- `N (x, y)` for `N = 3` on the fundamental weights. -/
theorem form_two :
    form 2 (Pi.single 0 1) (Pi.single 0 1) = 2 ∧ form 2 (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      form 2 (Pi.single 1 1) (Pi.single 1 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [form, CartanDatum.scaledWeightForm, dotProduct, Matrix.mulVec, CartanDatum.typeA,
      CartanDatum.ofSymm, Matrix.adjugate_fin_two, CartanMatrix.A, Fin.sum_univ_two]

/-- The weight of the first basis vector: `ε_1` is the first fundamental weight. -/
def highestWeight (m : ℕ) : Fin m → ℤ := fun i => if i.val = 0 then 1 else 0

/-- The weight of the last basis vector: `ε_N` is minus the last fundamental weight. -/
def lowestWeight (m : ℕ) : Fin m → ℤ := fun i => if i.val + 1 = m then -1 else 0

variable {k : Type u} [Field k] (m : ℕ) (q : kˣ) (hq : (q ^ (m + 1)) ^ 2 ≠ 1)

/-- `E_i e_(i+1) = e_i` and `E_i` kills the other basis vectors. -/
theorem definingRep_E (i : Fin m) (a : Fin (m + 1)) :
    (definingRep m q hq).ρ (E _ k _ i) (Pi.single a 1) =
      if a = i.succ then Pi.single i.castSucc 1 else 0 :=
  (definingRep_ρ_apply m q hq a).1 i

/-- `F_i e_i = e_(i+1)` and `F_i` kills the other basis vectors. -/
theorem definingRep_F (i : Fin m) (a : Fin (m + 1)) :
    (definingRep m q hq).ρ (F _ k _ i) (Pi.single a 1) =
      if a = i.castSucc then Pi.single i.succ 1 else 0 :=
  (definingRep_ρ_apply m q hq a).2.1 i

/-- `e_1` is a highest weight vector of weight `ω_1`: it is killed by every `E_i`. -/
theorem highest_vector :
    IsHighestVector m q (definingRep m q hq) (highestWeight m) (Pi.single 0 1) := by
  refine ⟨?_, fun i => (definingRep_E m q hq i 0).trans (if_neg (Fin.succ_ne_zero i).symm)⟩
  have e : highestWeight m = fun i : Fin m =>
      (if (0 : Fin (m + 1)) = i.castSucc then 1 else 0) -
        if (0 : Fin (m + 1)) = i.succ then 1 else 0 := by
    funext i
    simp [highestWeight, Fin.ext_iff, eq_comm]
  rw [e]
  exact isWeightVector_single m q hq 0

/-- `K_x` multiplies `e_1` by `t^{(x, ω_1)}`, not by its inverse. -/
theorem highest_weight :
    IsWeightVector m q (definingRep m q hq) (highestWeight m) (Pi.single 0 1) :=
  (highest_vector m q hq).1

/-- `e_N` is a lowest weight vector of weight `-ω_(N-1)`: it is killed by every `F_i`. -/
theorem lowest_vector :
    IsLowestVector m q (definingRep m q hq) (lowestWeight m) (Pi.single (Fin.last m) 1) := by
  refine ⟨?_, fun i => (definingRep_F m q hq i _).trans (if_neg (Fin.castSucc_lt_last i).ne')⟩
  have e : lowestWeight m = fun i : Fin m =>
      (if Fin.last m = i.castSucc then 1 else 0) - if Fin.last m = i.succ then 1 else 0 := by
    funext i
    have := i.isLt
    simp only [lowestWeight, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  rw [e]
  exact isWeightVector_single m q hq (Fin.last m)

/-- For `N = 2` the eigenvalues of `K_ω`, the square root of `K_α`, are `q` and `q⁻¹`. -/
theorem definingRep_K_two (hq : (q ^ 2) ^ 2 ≠ 1) (a : Fin 2) :
    (definingRep 1 q hq).ρ (K (CartanDatum.typeA 1) k (q ^ 2) 1) (Pi.single a 1) =
      ((if a = 0 then q else q⁻¹ : kˣ) : k) • (Pi.single a 1 : Fin 2 → k) := by
  refine ((definingRep_ρ_apply 1 q hq a).2.2 1).trans ?_
  fin_cases a <;> (simp [TypeAVector.weightExp]; rfl)

/-- The defining representation is of type 1. -/
theorem isTypeOne_definingRep : IsTypeOne m q (definingRep m q hq) := by
  rw [IsTypeOne, eq_top_iff]
  refine (Pi.basisFun k (Fin (m + 1))).span_eq.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact ⟨_, by rw [Pi.basisFun_apply]; exact isWeightVector_single m q hq a⟩

/-- In the algebra the torus is that of the weight lattice and the generators are not zero and
do not commute. -/
theorem algebra_generators (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (i : Fin m) (x y : Fin m → ℤ) :
    (K (CartanDatum.typeA m) k (q ^ (m + 1)) x * K (CartanDatum.typeA m) k (q ^ (m + 1)) y :
        Algebra m (q ^ (m + 1))) = K (CartanDatum.typeA m) k (q ^ (m + 1)) (x + y) ∧
      (E (CartanDatum.typeA m) k (q ^ (m + 1)) i : Algebra m (q ^ (m + 1))) ≠ 0 ∧
      (E (CartanDatum.typeA m) k (q ^ (m + 1)) i * F (CartanDatum.typeA m) k (q ^ (m + 1)) i :
          Algebra m (q ^ (m + 1))) ≠
        F (CartanDatum.typeA m) k (q ^ (m + 1)) i * E (CartanDatum.typeA m) k (q ^ (m + 1)) i := by
  refine ⟨Uq.K_mul_K .., fun h => ?_, fun h => ?_⟩
  · have := definingRep_E m q hq i i.succ
    rw [if_pos rfl, h, map_zero] at this
    have h2 : (0 : k) = (Pi.single i.castSucc 1 : Fin (m + 1) → k) i.castSucc :=
      congrFun this i.castSucc
    rw [Pi.single_eq_same] at h2
    exact zero_ne_one h2
  · have := congrArg (fun u => (definingRep m q hq).ρ u (Pi.single i.castSucc 1)) h
    rw [map_mul, map_mul] at this
    change (definingRep m q hq).ρ _ ((definingRep m q hq).ρ _ (Pi.single i.castSucc 1)) =
      (definingRep m q hq).ρ _ ((definingRep m q hq).ρ _ (Pi.single i.castSucc 1)) at this
    rw [definingRep_F, if_pos rfl,
      definingRep_E, if_pos rfl, definingRep_E, if_neg (Fin.castSucc_lt_succ).ne] at this
    have h2 : (Pi.single i.castSucc 1 : Fin (m + 1) → k) i.castSucc = 0 :=
      congrFun (this.trans (map_zero _)) i.castSucc
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- At `t² = 1`, outside the source's domain, `E_i` and `F_i` commute. -/
theorem algebra_sq_eq_one (t : kˣ) (ht : t ^ 2 = 1) (i : Fin m) :
    (E (CartanDatum.typeA m) k t i * F (CartanDatum.typeA m) k t i : Algebra m t) =
      F (CartanDatum.typeA m) k t i * E (CartanDatum.typeA m) k t i := by
  have h := Uq.E_mul_F_sub (k := k) (q := t) (R := (CartanDatum.typeA m).weightDatum) i
  have hi : (t : k) - ((t⁻¹ : kˣ) : k) = 0 := by
    rw [sub_eq_zero]
    exact congrArg Units.val (eq_inv_of_mul_eq_one_left (by rw [← pow_two, ht]))
  rw [show (CartanDatum.typeA m).d i = 1 from rfl, pow_one, hi, inv_zero, zero_smul] at h
  exact sub_eq_zero.1 h

/-- `K_x E_i = t^(x_i) E_i K_x`, and `E_i F_i - F_i E_i` is `(K_α - K_α⁻¹) / (t - t⁻¹)` for the
simple root `α`, whose coordinates are the `i`-th column of the Cartan matrix. -/
theorem algebra_relations (t : kˣ) (i : Fin m) (x : Fin m → ℤ) :
    (K (CartanDatum.typeA m) k t x * E (CartanDatum.typeA m) k t i : Algebra m t) =
        ((t ^ x i : kˣ) : k) • (E (CartanDatum.typeA m) k t i * K (CartanDatum.typeA m) k t x) ∧
      (E (CartanDatum.typeA m) k t i * F (CartanDatum.typeA m) k t i -
          F (CartanDatum.typeA m) k t i * E (CartanDatum.typeA m) k t i : Algebra m t) =
        ((t : k) - ((t⁻¹ : kˣ) : k))⁻¹ •
          (K (CartanDatum.typeA m) k t (fun j => CartanMatrix.A m j i) -
            K (CartanDatum.typeA m) k t (fun j => -CartanMatrix.A m j i)) := by
  have hd : (CartanDatum.typeA m).d i = 1 := rfl
  have hp : (CartanDatum.typeA m).weightDatum.pairing i x = x i := by
    simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
      CartanDatum.ofSymm]
  have hroot : (CartanDatum.typeA m).weightDatum.root i = fun j => CartanMatrix.A m j i := rfl
  refine ⟨?_, ?_⟩
  · refine (Uq.K_mul_E ..).trans ?_
    rw [hp]
  · refine (Uq.E_mul_F_sub ..).trans ?_
    rw [hd, pow_one, hroot]
    rfl

/-- The torus of the algebra is indexed by the weights: for the coordinate vector `x` the element
`K_x` commutes past `E_i` up to `t^(x_i)`, so that `K` of the `i`-th unit vector is the one of the
fundamental weight, and not of the simple root, where the factor would be `t²`. -/
theorem algebra_lattice (t : kˣ) (i : Fin m) (x : Fin m → ℤ) :
    (Uq.K k t _ x * Uq.E k t _ i : Algebra m t) =
      ((t ^ x i : kˣ) : k) • (Uq.E k t _ i * Uq.K k t _ x : Algebra m t) :=
  (algebra_relations m t i x).1

/-- The Hopf structure on the generators: every `K_x` is group-like, `Δ E_i = E_i ⊗ K_α + 1 ⊗ E_i`
and `Δ F_i = F_i ⊗ 1 + K_α⁻¹ ⊗ F_i` for the simple root `α`, and the counit kills `E_i` and
`F_i`. -/
theorem algebra_hopf (t : kˣ) (i : Fin m) (x : Fin m → ℤ) :
    Coalgebra.comul (R := k) (K (CartanDatum.typeA m) k t x : Algebra m t) =
        K (CartanDatum.typeA m) k t x ⊗ₜ[k] K (CartanDatum.typeA m) k t x ∧
      Coalgebra.comul (R := k) (E (CartanDatum.typeA m) k t i : Algebra m t) =
        E (CartanDatum.typeA m) k t i ⊗ₜ[k]
            K (CartanDatum.typeA m) k t (fun j => CartanMatrix.A m j i) +
          1 ⊗ₜ[k] E (CartanDatum.typeA m) k t i ∧
      Coalgebra.comul (R := k) (F (CartanDatum.typeA m) k t i : Algebra m t) =
        F (CartanDatum.typeA m) k t i ⊗ₜ[k] 1 +
          K (CartanDatum.typeA m) k t (fun j => -CartanMatrix.A m j i) ⊗ₜ[k]
            F (CartanDatum.typeA m) k t i ∧
      Coalgebra.counit (R := k) (E (CartanDatum.typeA m) k t i : Algebra m t) = 0 ∧
      Coalgebra.counit (R := k) (F (CartanDatum.typeA m) k t i : Algebra m t) = 0 :=
  ⟨Uq.comul_K x, Uq.comul_E i, Uq.comul_F i, Uq.counit_E i, Uq.counit_F i⟩

/-- The coproduct that Habiro and Lê use on the same algebra, with `Δ' E_i = K_α ⊗ E_i + E_i ⊗ 1`:
that of `CartanDatum.simplyConnectedQuantumGroup.instHopfAlgebra`. -/
def habiroLeComul (t : kˣ) : Algebra m t →ₗ[k] Algebra m t ⊗[k] Algebra m t :=
  (CartanDatum.simplyConnectedQuantumGroup.instHopfAlgebra (CartanDatum.typeA m) k t).comul

/-- The coproduct `Δ` of the algebra and the coproduct `Δ'` of Habiro and Lê differ by the exchange
of the two factors. -/
theorem algebra_comul_opposite (t : kˣ) (u : Algebra m t) :
    habiroLeComul m t u =
      TensorProduct.comm k (Algebra m t) (Algebra m t) (Coalgebra.comul (R := k) u) :=
  AlgHom.congr_fun (Uq.comulOp_eq (k := k) (q := t) (R := (CartanDatum.typeA m).weightDatum)) u

/-- `E_i` on a product of two copies of the defining representation: `E_i ⊗ K_α + 1 ⊗ E_i`. -/
theorem tensor_E (i : Fin m) (a b : Fin (m + 1)) :
    Hopf.tensorRep (definingRep m q hq).ρ (definingRep m q hq).ρ
        (E (CartanDatum.typeA m) k (q ^ (m + 1)) i)
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k)) =
      (if a = i.succ then ((q ^ (((m : ℤ) + 1) * ((if b = i.castSucc then 1 else 0) -
          if b = i.succ then 1 else 0)) : kˣ) : k) •
            ((Pi.single i.castSucc 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k))
        else 0) +
      if b = i.succ then
        (Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single i.castSucc 1 : Fin (m + 1) → k)
      else 0 := by
  have e : Coalgebra.comul (R := k) (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i) =
      Uq.E k _ _ i ⊗ₜ[k] Uq.K k _ _ ((CartanDatum.typeA m).weightDatum.root i) +
        1 ⊗ₜ[k] Uq.E k _ _ i :=
    (Uq.comul_E i : _)
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map (definingRep m q hq).ρ (definingRep m q hq).ρ
      (Coalgebra.comul (R := k) (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i))) _ = _
  rw [e, map_add, map_add, LinearMap.add_apply]
  change (definingRep m q hq).ρ _ (Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k]
      (definingRep m q hq).ρ _ (Pi.single b 1 : Fin (m + 1) → k) +
    (definingRep m q hq).ρ 1 (Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k]
      (definingRep m q hq).ρ _ (Pi.single b 1 : Fin (m + 1) → k) = _
  rw [map_one, definingRep_E m q hq i a, definingRep_E m q hq i b,
    (definingRep_ρ_apply m q hq b).2.2 ((CartanDatum.typeA m).weightDatum.root i),
    show TypeAVector.weightExp b ((CartanDatum.typeA m).weightDatum.root i) = _ from
      TypeAVector.isWeightExp_weightExp.2 b i]
  congr 1
  · by_cases ha : a = i.succ
    · rw [if_pos ha, if_pos ha]
      exact (TensorProduct.mk k (Fin (m + 1) → k) (Fin (m + 1) → k)
        (Pi.single i.castSucc 1)).map_smul _ _
    · rw [if_neg ha, if_neg ha]
      exact TensorProduct.zero_tmul _ _
  · by_cases hb : b = i.succ
    · rw [if_pos hb, if_pos hb]
      rfl
    · rw [if_neg hb, if_neg hb]
      exact TensorProduct.tmul_zero _ _

/-- For `N = 3` the Serre relation has the coefficient `t + t⁻¹`, and no other coefficient gives
a relation of the algebra. -/
theorem algebra_serre (q : kˣ) (hq : (q ^ (2 + 1)) ^ 2 ≠ 1) (c : k) :
    (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 * E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 *
          E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1 -
        c • (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 * E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1 *
          E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0) +
        E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1 * E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 *
          E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 : Algebra 2 (q ^ (2 + 1))) = 0 ↔
      c = ((q ^ (2 + 1) : kˣ) : k) + (((q ^ (2 + 1))⁻¹ : kˣ) : k) := by
  constructor
  · intro h
    let π : Algebra 2 (q ^ (2 + 1)) →ₐ[k] Module.End k ((Fin 3 → k) ⊗[k] (Fin 3 → k)) :=
      Hopf.tensorRep (definingRep 2 q hq).ρ (definingRep 2 q hq).ρ
    have hπ : ∀ (i : Fin 2) (a b : Fin 3), π (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) i)
        ((Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k)) =
      (if a = i.succ then ((q ^ (((2 : ℕ) + 1 : ℤ) * ((if b = i.castSucc then 1 else 0) -
          if b = i.succ then 1 else 0)) : kˣ) : k) •
            ((Pi.single i.castSucc 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k))
        else 0) +
      if b = i.succ then (Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single i.castSucc 1 : Fin 3 → k)
      else 0 := tensor_E 2 q hq
    let e : Fin 3 → Fin 3 → k := fun a => Pi.single a 1
    let x : Module.End k ((Fin 3 → k) ⊗[k] (Fin 3 → k)) :=
      π (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0)
    let y : Module.End k ((Fin 3 → k) ⊗[k] (Fin 3 → k)) :=
      π (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1)
    have y12 : y (e 1 ⊗ₜ[k] e 2) = e 1 ⊗ₜ[k] e 1 := (hπ 1 1 2).trans (by simp [e, Fin.ext_iff])
    have y02 : y (e 0 ⊗ₜ[k] e 2) = e 0 ⊗ₜ[k] e 1 := (hπ 1 0 2).trans (by simp [e, Fin.ext_iff])
    have x12 : x (e 1 ⊗ₜ[k] e 2) = e 0 ⊗ₜ[k] e 2 := (hπ 0 1 2).trans (by simp [e, Fin.ext_iff])
    have x02 : x (e 0 ⊗ₜ[k] e 2) = 0 := (hπ 0 0 2).trans (by simp [Fin.ext_iff])
    have x11 : x (e 1 ⊗ₜ[k] e 1) =
        (((q ^ (2 + 1))⁻¹ : kˣ) : k) • (e 0 ⊗ₜ[k] e 1) + e 1 ⊗ₜ[k] e 0 :=
      (hπ 0 1 1).trans (by simp [e])
    have x10 : x (e 1 ⊗ₜ[k] e 0) = ((q ^ (2 + 1) : kˣ) : k) • (e 0 ⊗ₜ[k] e 0) :=
      (hπ 0 1 0).trans (by simp [e])
    have x01 : x (e 0 ⊗ₜ[k] e 1) = e 0 ⊗ₜ[k] e 0 := (hπ 0 0 1).trans (by simp [e])
    have h' : x (x (y (e 1 ⊗ₜ[k] e 2))) - c • x (y (x (e 1 ⊗ₜ[k] e 2))) +
        y (x (x (e 1 ⊗ₜ[k] e 2))) = 0 := by
      have := congrArg (fun u => π u (e 1 ⊗ₜ[k] e 2)) h
      simpa only [map_add, map_sub, map_mul, map_smul, map_zero, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, Module.End.mul_apply]
        using this
    simp only [y12, y02, x12, x02, x11, x10, x01, map_add, map_smul, map_zero, add_zero,
      ← add_smul, ← sub_smul] at h'
    have hne : e 0 ⊗ₜ[k] e 0 ≠ 0 := fun h0 => by
      simpa [e] using congrArg (fun z => TensorProduct.lid k k
        (TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 0) z)) h0
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hne)).symm.trans (add_comm _ _)
  · rintro rfl
    have h := Uq.qSerre_E (k := k) (q := q ^ (2 + 1))
      (R := (CartanDatum.typeA 2).weightDatum) (show (0 : Fin 2) ≠ 1 by decide)
    rw [TypeAVector.serreExp_typeA (show (0 : Fin 2) ≠ 1 by decide), if_pos (by decide),
      show (CartanDatum.typeA 2).d 0 = 1 from rfl, pow_one] at h
    simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
      qBinomial_one_right, qBinomial_self, Nat.cast_ofNat, qInt_two, pow_two, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, mul_one, one_mul, zero_add, neg_mul, neg_neg, neg_smul, one_smul,
      ← sub_eq_add_neg, show 2 - 1 = 1 from rfl, ← mul_assoc] at h
    exact h

/-- The generators `E_1`, `E_2` of the algebra for `N = 3`. -/
abbrev generatorThree (q : kˣ) (i : Fin 2) : Algebra 2 (q ^ (2 + 1)) :=
  E (CartanDatum.typeA 2) k (q ^ (2 + 1)) i

/-- The Serre relation `E_1² E_2 - c E_1 E_2 E_1 + E_2 E_1² = 0` holds for `c = t + t⁻¹` alone. -/
theorem generatorThree_serre (q : kˣ) (hq : (q ^ (2 + 1)) ^ 2 ≠ 1) (c : k) :
    generatorThree q 0 * generatorThree q 0 * generatorThree q 1 -
        c • (generatorThree q 0 * generatorThree q 1 * generatorThree q 0) +
        generatorThree q 1 * generatorThree q 0 * generatorThree q 0 = 0 ↔
      c = ((q ^ (2 + 1) : kˣ) : k) + (((q ^ (2 + 1))⁻¹ : kˣ) : k) :=
  algebra_serre q hq c

/-- `E_1` and `E_2` do not commute for `N = 3`; `E_1` and `E_3` commute for `N = 4`. -/
theorem algebra_commutation (q : kˣ) (hq : (q ^ (2 + 1)) ^ 2 ≠ 1) (t : kˣ) :
    (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 * E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1 :
        Algebra 2 (q ^ (2 + 1))) ≠
      E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 1 * E (CartanDatum.typeA 2) k (q ^ (2 + 1)) 0 ∧
    (E (CartanDatum.typeA 3) k t 0 * E (CartanDatum.typeA 3) k t 2 : Algebra 3 t) =
      E (CartanDatum.typeA 3) k t 2 * E (CartanDatum.typeA 3) k t 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · let π : Algebra 2 (q ^ (2 + 1)) →ₐ[k] Module.End k (Fin 3 → k) := (definingRep 2 q hq).ρ
    have hπ : ∀ (i : Fin 2) (a : Fin 3), π (E (CartanDatum.typeA 2) k (q ^ (2 + 1)) i)
        (Pi.single a 1) = if a = i.succ then Pi.single i.castSucc 1 else 0 := definingRep_E 2 q hq
    have h' := congrArg (fun u => π u (Pi.single 2 1) 0) h
    simp only [map_mul, Module.End.mul_apply] at h'
    simp [hπ, Fin.ext_iff] at h'
  · have h := Uq.qSerre_E (k := k) (q := t)
      (R := (CartanDatum.typeA 3).weightDatum) (show (0 : Fin 3) ≠ 2 by decide)
    rw [TypeAVector.serreExp_typeA (show (0 : Fin 3) ≠ 2 by decide), if_neg (by decide)] at h
    simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self] at h
    exact add_neg_eq_zero.1 h

/-- For `N = 3` a cube root of unity `ω ≠ 1` gives a character of order three, the grading by
the classes of the weight lattice modulo the root lattice: `K_λ ↦ ω^(λ_1 + 2 λ_2)`. -/
theorem algebra_character_three (ω t : kˣ) (h3 : ω ^ 3 = 1) (h1 : ω ≠ 1) :
    ∃ φ : Algebra 2 t →ₐ[k] k, φ ≠ Bialgebra.counitAlgHom k (Algebra 2 t) ∧
      (Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift φ φ fun _ _ => Commute.all _ _).comp
            (Bialgebra.comulAlgHom k (Algebra 2 t)))
          φ fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom k (Algebra 2 t)) =
        Bialgebra.counitAlgHom k (Algebra 2 t) := by
  have hd : ∀ n : ℤ, ω ^ (3 * n) = 1 := fun n => by
    rw [zpow_mul, show ω ^ (3 : ℤ) = 1 from h3, one_zpow]
  have hroot : ∀ i : Fin 2, ∃ n : ℤ, (CartanDatum.typeA 2).weightDatum.root i 0 +
      2 * (CartanDatum.typeA 2).weightDatum.root i 1 = 3 * n := fun i =>
    ⟨if i = 0 then 0 else 1, by
      fin_cases i <;> simp [CartanDatum.weightDatum, LatticeDatum.weightLattice,
        CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]⟩
  let φ : Algebra 2 t →ₐ[k] k :=
    Uq.lift (R := (CartanDatum.typeA 2).weightDatum) (fun _ => 0) (fun _ => 0)
      (fun x => ((ω ^ (x 0 + 2 * x 1) : kˣ) : k)) (by simp)
      (fun x y => by
        rw [← Units.val_mul, ← zpow_add, Pi.add_apply, Pi.add_apply]
        congr 2
        ring)
      (by simp) (by simp)
      (fun i => by
        obtain ⟨n, hn⟩ := hroot i
        have hneg : (-(CartanDatum.typeA 2).weightDatum.root i) 0 +
            2 * (-(CartanDatum.typeA 2).weightDatum.root i) 1 = 3 * -n := by
          simp only [Pi.neg_apply]
          linarith
        rw [hneg, hn, hd, hd]
        simp)
      (by simp) (by simp [qSerre]) (by simp [qSerre])
  have hK : ∀ x, φ (K _ k _ x) = ((ω ^ (x 0 + 2 * x 1) : kˣ) : k) := fun x => Uq.lift_K ..
  have hE : ∀ i, φ (E _ k _ i) = 0 := fun i => Uq.lift_E ..
  have hF : ∀ i, φ (F _ k _ i) = 0 := fun i => Uq.lift_F ..
  refine ⟨φ, fun h => h1 (Units.ext ?_), Uq.hom_ext (fun i => ?_) (fun i => ?_) fun x => ?_⟩
  · have h' := congrArg (fun f : Algebra 2 t →ₐ[k] k => f (K _ k _ (Pi.single 0 1))) h
    simp only [hK] at h'
    simpa [Bialgebra.counitAlgHom_apply, show Coalgebra.counit (R := k)
      (K (CartanDatum.typeA 2) k t (Pi.single 0 1) : Algebra 2 t) = 1 from Uq.counit_K _] using h'
  · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
      show Coalgebra.comul (R := k) (Uq.E k t (CartanDatum.typeA 2).weightDatum i) = _ from
        Uq.comul_E i,
      show Coalgebra.counit (R := k) (Uq.E k t (CartanDatum.typeA 2).weightDatum i) = 0 from
        Uq.counit_E i]
    simp [hE, show Coalgebra.comul (R := k) (Uq.E k t (CartanDatum.typeA 2).weightDatum i) = _ from
      Uq.comul_E i]
  · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
      show Coalgebra.comul (R := k) (Uq.F k t (CartanDatum.typeA 2).weightDatum i) = _ from
        Uq.comul_F i,
      show Coalgebra.counit (R := k) (Uq.F k t (CartanDatum.typeA 2).weightDatum i) = 0 from
        Uq.counit_F i]
    simp [hF, show Coalgebra.comul (R := k) (Uq.F k t (CartanDatum.typeA 2).weightDatum i) = _ from
      Uq.comul_F i]
  · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply,
      show Coalgebra.comul (R := k) (Uq.K k t (CartanDatum.typeA 2).weightDatum x) = _ from
        Uq.comul_K x,
      show Coalgebra.counit (R := k) (Uq.K k t (CartanDatum.typeA 2).weightDatum x) = 1 from
        Uq.counit_K x,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      show Coalgebra.comul (R := k) (Uq.K k t (CartanDatum.typeA 2).weightDatum x) = _ from
        Uq.comul_K x,
      Algebra.TensorProduct.lift_tmul, hK, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add, show x 0 + 2 * x 1 + (x 0 + 2 * x 1) + (x 0 + 2 * x 1) =
        3 * (x 0 + 2 * x 1) from by ring, hd, Units.val_one]

section relations

variable {k : Type u} [Field k] (m : ℕ) (q : kˣ)

/-- There is a Serre relation between `E_i` and `E_(i+1)`, which do not commute, while any other
two of the `E_i` do. -/
theorem algebra_commute_iff (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (i j : Fin m) :
    (Uq.E k (q ^ (m + 1)) _ i * Uq.E k (q ^ (m + 1)) _ j : Algebra m (q ^ (m + 1))) =
        Uq.E k (q ^ (m + 1)) _ j * Uq.E k (q ^ (m + 1)) _ i ↔
      i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
  have key : ∀ i j : Fin m, (Uq.E k (q ^ (m + 1)) _ i * Uq.E k (q ^ (m + 1)) _ j :
      Algebra m (q ^ (m + 1))) = Uq.E k (q ^ (m + 1)) _ j * Uq.E k (q ^ (m + 1)) _ i →
      i.val + 1 ≠ j.val := fun i j h hij => by
    let π : Algebra m (q ^ (m + 1)) →ₐ[k] Module.End k (Fin (m + 1) → k) := (definingRep m q hq).ρ
    have hπ : ∀ (i : Fin m) (a : Fin (m + 1)), π (Uq.E k (q ^ (m + 1)) _ i) (Pi.single a 1) =
        if a = i.succ then Pi.single i.castSucc 1 else 0 := definingRep_E m q hq
    have h' := congrArg (fun u => π u (Pi.single j.succ 1) i.castSucc) h
    simp only [map_mul, Module.End.mul_apply] at h'
    rw [hπ, if_pos rfl, hπ, if_pos (Fin.ext hij.symm), hπ, if_neg (fun e => by
      have := congrArg Fin.val e
      simp at this
      omega), map_zero, Pi.single_eq_same] at h'
    exact one_ne_zero h'
  refine ⟨fun h => ⟨key i j h, key j i h.symm⟩, fun ⟨h1, h2⟩ => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h := Uq.qSerre_E (k := k) (q := q ^ (m + 1)) (R := (CartanDatum.typeA m).weightDatum) hij
  rw [TypeAVector.serreExp_typeA hij, if_neg (by omega)] at h
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self] at h
  exact add_neg_eq_zero.1 h

/-- The grading by the root lattice, in which `E_i` has degree `α_i`, `F_i` degree `-α_i` and `K_x`
degree `0`, as the action of the characters `χ` of that lattice: it multiplies an element of degree
`μ` by `χ(μ)`. For the character `t^{(x, ·)}` it is the conjugation by `K_x`. -/
theorem algebra_grading (t : kˣ) (χ : Fin m → kˣ) :
    ∃ φ : Algebra m t →ₐ[k] Algebra m t,
      (∀ i, φ (Uq.E k t _ i) = (χ i : k) • (Uq.E k t _ i : Algebra m t)) ∧
      (∀ i, φ (Uq.F k t _ i) = (((χ i)⁻¹ : kˣ) : k) • (Uq.F k t _ i : Algebra m t)) ∧
      (∀ x, φ (Uq.K k t _ x) = Uq.K k t _ x) ∧
      ∀ x : Fin m → ℤ, (∀ i, χ i = t ^ x i) → ∀ u : Algebra m t,
        (Uq.K k t _ x : Algebra m t) * u = φ u * Uq.K k t _ x := by
  let R := (CartanDatum.typeA m).weightDatum
  have hS (v : kˣ) (n : ℕ) (a b : k) (x y : Algebra m t) (h : qSerre k v n x y = 0) :
      qSerre k v n (a • x) (b • y) = 0 := by
    have e : qSerre k v n (a • x) (b • y) = (a ^ n * b) • qSerre k v n x y := by
      simp only [qSerre, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l ≤ n := Finset.mem_range_succ_iff.1 hl
      rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul]
      congr 1
      rw [← pow_sub_mul_pow a hl']
      ring
    rw [e, h, smul_zero]
  have hu (i : Fin m) : (χ i : k) * (((χ i)⁻¹ : kˣ) : k) = 1 := Units.mul_inv _
  let φ : Algebra m t →ₐ[k] Algebra m t :=
    Uq.lift (R := R) (fun i => (χ i : k) • (Uq.E k t R i : Algebra m t))
      (fun i => (((χ i)⁻¹ : kˣ) : k) • (Uq.F k t R i : Algebra m t)) (fun x => Uq.K k t R x)
      Uq.K_zero Uq.K_mul_K
      (fun μ i => by
        rw [mul_smul_comm, smul_mul_assoc, smul_comm, ← Uq.K_mul_E])
      (fun μ i => by
        rw [mul_smul_comm, smul_mul_assoc, smul_comm, ← Uq.K_mul_F])
      (fun i => by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm _ (χ i : k), hu, one_smul, one_smul]
        exact Uq.E_mul_F_sub i)
      (fun i j hij => by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (χ i : k), Uq.E_mul_F_comm hij])
      (fun i j hij => hS _ _ _ _ _ _ (Uq.qSerre_E hij))
      (fun i j hij => hS _ _ _ _ _ _ (Uq.qSerre_F hij))
  have hE (i : Fin m) : φ (Uq.E k t R i) = (χ i : k) • (Uq.E k t R i : Algebra m t) :=
    Uq.lift_E ..
  have hF (i : Fin m) : φ (Uq.F k t R i) = (((χ i)⁻¹ : kˣ) : k) • (Uq.F k t R i : Algebra m t) :=
    Uq.lift_F ..
  have hK (x : Fin m → ℤ) : φ (Uq.K k t R x) = Uq.K k t R x := Uq.lift_K ..
  refine ⟨φ, hE, hF, hK, fun x hx u => ?_⟩
  have hp (i : Fin m) : R.pairing i x = x i := by
    simp [R, CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
      CartanDatum.ofSymm]
  induction u using Uq.induction_on with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | E i =>
    rw [hE, smul_mul_assoc, hx, ← hp]
    exact Uq.K_mul_E x i
  | F i =>
    rw [hF, smul_mul_assoc, hx, ← hp, ← zpow_neg]
    exact Uq.K_mul_F x i
  | K μ => rw [hK]; exact Uq.K_comm x μ
  | add u v hu hv => rw [mul_add, map_add, add_mul, hu, hv]
  | mul u v hu hv => rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, mul_assoc]

/-- For a generic parameter the elements `K_x` of the torus are different from each other. -/
theorem algebra_K_injective (hq : ¬ IsOfFinOrder q) : Function.Injective fun x : Fin m → ℤ =>
    (Uq.K k (q ^ (m + 1)) _ x : Algebra m (q ^ (m + 1))) := fun x y h => by
  have ht : ¬ IsOfFinOrder (q ^ (m + 1)) := fun h' => hq (h'.of_pow m.succ_ne_zero)
  have hq2 : (q ^ (m + 1)) ^ 2 ≠ 1 := fun h' =>
    ht (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h'⟩)
  funext i
  have e (z : Fin m → ℤ) := algebra_lattice (k := k) m (q ^ (m + 1)) i z
  have hE := (algebra_generators m q hq2 i x x).2.1
  have h1 : (((q ^ (m + 1)) ^ x i : kˣ) : k) • (Uq.E k (q ^ (m + 1)) _ i : Algebra m (q ^ (m + 1))) =
      (((q ^ (m + 1)) ^ y i : kˣ) : k) • (Uq.E k (q ^ (m + 1)) _ i : Algebra m (q ^ (m + 1))) := by
    refine (Uq.isUnit_K (k := k) (q := q ^ (m + 1)) (R := (CartanDatum.typeA m).weightDatum)
      x).mul_right_cancel ?_
    rw [smul_mul_assoc, smul_mul_assoc]
    refine (e x).symm.trans (Eq.trans ?_ ((e y).trans ?_))
    · exact congrArg (· * (Uq.E k (q ^ (m + 1)) _ i : Algebra m (q ^ (m + 1)))) h
    · exact congrArg (fun u : Algebra m (q ^ (m + 1)) => (((q ^ (m + 1)) ^ y i : kˣ) : k) •
        ((Uq.E k (q ^ (m + 1)) _ i : Algebra m (q ^ (m + 1))) * u)) h.symm
  exact (injective_zpow_iff_not_isOfFinOrder.2 ht) (Units.ext (smul_left_injective k hE h1))

/-- The indeterminate `v` of the field of rational functions. -/
def genericUnit : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- Over the rational functions in `v` the parameter `q = v` is generic, so the `K_x` are different
from each other. -/
theorem algebra_generic : Function.Injective fun x : Fin m → ℤ =>
    (Uq.K (RatFunc ℂ) (genericUnit ^ (m + 1)) _ x : Algebra m (genericUnit ^ (m + 1))) :=
  algebra_K_injective m _ fun h => by
    obtain ⟨r, hr, h'⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h2 : (RatFunc.X : RatFunc ℂ) ^ r = 1 := by
      simpa [genericUnit] using congrArg Units.val h'
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ))] at h2
    have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℂ h2)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
    exact hr.ne' h3

/-- Two matrices of size two that commute with a third one commute with each other, unless the third
one is a multiple of the identity. -/
theorem commute_or_eq_smul_one {X Y Z : Matrix (Fin 2) (Fin 2) k} (hY : Commute X Y)
    (hZ : Commute X Z) : Commute Y Z ∨ ∃ c : k, X = c • 1 := by
  have e (W : Matrix (Fin 2) (Fin 2) k) (hW : Commute X W) (i j : Fin 2) :
      X i 0 * W 0 j + X i 1 * W 1 j = W i 0 * X 0 j + W i 1 * X 1 j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hW i) j
  have y1 := e Y hY 0 0
  have y2 := e Y hY 0 1
  have y3 := e Y hY 1 0
  have z1 := e Z hZ 0 0
  have z2 := e Z hZ 0 1
  have z3 := e Z hZ 1 0
  have key : (Y 0 1 * Z 1 0 = Z 0 1 * Y 1 0 ∧
      Z 0 1 * (Y 0 0 - Y 1 1) = Y 0 1 * (Z 0 0 - Z 1 1) ∧
      Y 1 0 * (Z 0 0 - Z 1 1) = Z 1 0 * (Y 0 0 - Y 1 1)) → Commute Y Z := fun ⟨h1, h2, h3⟩ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination -h1
  by_cases hb : X 0 1 = 0
  · by_cases hc : X 1 0 = 0
    · by_cases hd : X 0 0 = X 1 1
      · refine Or.inr ⟨X 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]
      · refine Or.inl (key ?_)
        have hd' := sub_ne_zero.2 hd
        have a1 : Y 0 1 = 0 := (mul_eq_zero.1 (show (X 0 0 - X 1 1) * Y 0 1 = 0 by
          rw [hb] at y2; linear_combination y2)).resolve_left hd'
        have a2 : Y 1 0 = 0 := (mul_eq_zero.1 (show (X 0 0 - X 1 1) * Y 1 0 = 0 by
          rw [hc] at y3; linear_combination -y3)).resolve_left hd'
        have b1 : Z 0 1 = 0 := (mul_eq_zero.1 (show (X 0 0 - X 1 1) * Z 0 1 = 0 by
          rw [hb] at z2; linear_combination z2)).resolve_left hd'
        have b2 : Z 1 0 = 0 := (mul_eq_zero.1 (show (X 0 0 - X 1 1) * Z 1 0 = 0 by
          rw [hc] at z3; linear_combination -z3)).resolve_left hd'
        simp [a1, a2, b1, b2]
    · refine Or.inl (key ⟨mul_left_cancel₀ hc ?_, mul_left_cancel₀ (mul_ne_zero hc hc) ?_,
        mul_left_cancel₀ hc ?_⟩)
      · linear_combination Y 1 0 * z1 - Z 1 0 * y1
      · linear_combination X 0 1 * Z 1 0 * y3 - X 0 1 * Y 1 0 * z3 +
          X 1 0 * (Z 0 0 - Z 1 1) * y1 - X 1 0 * (Y 0 0 - Y 1 1) * z1
      · linear_combination Y 1 0 * z3 - Z 1 0 * y3
  · refine Or.inl (key ⟨mul_left_cancel₀ hb ?_, mul_left_cancel₀ hb ?_,
      mul_left_cancel₀ (mul_ne_zero hb hb) ?_⟩)
    · linear_combination Y 0 1 * z1 - Z 0 1 * y1
    · linear_combination Y 0 1 * z2 - Z 0 1 * y2
    · linear_combination X 0 1 * (Z 0 0 - Z 1 1) * y1 - X 0 1 * (Y 0 0 - Y 1 1) * z1 -
        X 1 0 * Y 0 1 * z2 + X 1 0 * Z 0 1 * y2

/-- For `N ≥ 3` the algebra acts on a space of dimension two by operators that commute, so it has
no irreducible module of dimension two. For `N = 2` the defining representation is one. -/
theorem commute_two_dimensional (hm : 2 ≤ m) (t : kˣ) (ht : t ^ 4 ≠ 1)
    (φ : Algebra m t →ₐ[k] Matrix (Fin 2) (Fin 2) k) (u v : Algebra m t) :
    φ u * φ v = φ v * φ u := by
  let R := (CartanDatum.typeA m).weightDatum
  have ht1 : (t : k) ≠ 1 := fun h => ht (by rw [show t = 1 from Units.ext h, one_pow])
  have ht2 : (t : k) ^ 2 ≠ 1 := fun h => ht (Units.ext (by
    rw [Units.val_pow_eq_pow_val, show 4 = 2 * 2 from rfl, pow_mul, h, one_pow, Units.val_one]))
  have hp (i : Fin m) (x : Fin m → ℤ) : R.pairing i x = x i := by
    simp [R, CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
      CartanDatum.ofSymm]
  have hr (i j : Fin m) : R.root i j = CartanMatrix.A m j i := rfl
  have hKE (x : Fin m → ℤ) (i : Fin m) : φ (Uq.K k t R x) * φ (Uq.E k t R i) =
      ((t ^ x i : kˣ) : k) • (φ (Uq.E k t R i) * φ (Uq.K k t R x)) := by
    rw [← map_mul, ← map_mul, ← map_smul, ← hp i x]
    exact congrArg φ (Uq.K_mul_E x i)
  have hKF (x : Fin m → ℤ) (i : Fin m) : φ (Uq.K k t R x) * φ (Uq.F k t R i) =
      ((t ^ (-x i) : kˣ) : k) • (φ (Uq.F k t R i) * φ (Uq.K k t R x)) := by
    rw [← map_mul, ← map_mul, ← map_smul, ← hp i x]
    exact congrArg φ (Uq.K_mul_F x i)
  have zero (x : Fin m → ℤ) (X : Matrix (Fin 2) (Fin 2) k) (a b : k)
      (h1 : φ (Uq.K k t R x) * X = a • (X * φ (Uq.K k t R x)))
      (h2 : φ (Uq.K k t R x) * X = b • (X * φ (Uq.K k t R x))) (hab : a ≠ b) : X = 0 := by
    have h := sub_eq_zero.2 (h1.symm.trans h2)
    rw [← sub_smul] at h
    exact (((Uq.isUnit_K x).map φ).mul_left_eq_zero).1
      ((smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab))
  have hKK (i : Fin m) (h : φ (Uq.E k t R i) * φ (Uq.F k t R i) = φ (Uq.F k t R i) *
      φ (Uq.E k t R i)) : φ (Uq.K k t R (R.root i)) = φ (Uq.K k t R (-R.root i)) := by
    have h1 := congrArg φ (Uq.E_mul_F_sub (k := k) (q := t) (R := R) i)
    rw [map_sub, map_mul, map_mul, h, sub_self, map_smul, map_sub] at h1
    refine sub_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero fun h0 => ht2 ?_))
    rw [show (CartanDatum.typeA m).d i = 1 from rfl, pow_one] at h0
    rw [pow_two]
    nth_rw 1 [sub_eq_zero.1 h0]
    exact Units.inv_mul t
  have hE0 (i : Fin m) : φ (Uq.E k t R i) = 0 := by
    obtain ⟨j, hij, hA⟩ : ∃ j : Fin m, i ≠ j ∧ CartanMatrix.A m i j = -1 := by
      by_cases h : i.val + 1 < m
      · exact ⟨⟨i.val + 1, h⟩, by simp [Fin.ext_iff], by simp [CartanMatrix.A, Fin.ext_iff]⟩
      · exact ⟨⟨i.val - 1, by omega⟩, by simp [Fin.ext_iff]; omega, by
          simp [CartanMatrix.A, Fin.ext_iff]; omega⟩
    rcases commute_or_eq_smul_one (X := φ (Uq.E k t R i)) (Y := φ (Uq.F k t R j))
        (Z := φ (Uq.K k t R (Pi.single j 1)))
        ((show Commute _ _ from Uq.E_mul_F_comm hij).map φ)
        (show _ = _ by simpa [hij] using (hKE (Pi.single j 1) i).symm) with h | ⟨c, hc⟩
    · have hF : φ (Uq.F k t R j) = 0 := zero (Pi.single j 1) _ _ 1 (hKF _ j)
        (by rw [one_smul]; exact h.symm) (by simpa using ht1)
      have hK := hKK j (by rw [hF, mul_zero, zero_mul])
      refine zero (R.root j) _ _ (t : k) (hKE _ i) (by rw [hK, hKE]; simp [hr, hA]) fun h0 => ht2 ?_
      rw [hr, hA, zpow_neg_one] at h0
      rw [pow_two]
      nth_rw 1 [← h0]
      exact Units.inv_mul t
    · refine zero (Pi.single i 1) _ _ 1 (hKE _ i) (by rw [hc]; simp) (by simpa using ht1)
  have hF0 (i : Fin m) : φ (Uq.F k t R i) = 0 := by
    have hK := hKK i (by rw [hE0, mul_zero, zero_mul])
    have hA : CartanMatrix.A m i i = 2 := by simp [CartanMatrix.A]
    refine zero (R.root i) _ _ ((t ^ (2 : ℤ) : kˣ) : k) (hKF _ i)
      (by rw [hK, hKF]; simp [hr, hA]) fun h0 => ht ?_
    have h1 := Units.ext h0
    rw [hr, hA] at h1
    calc t ^ 4 = t ^ (2 : ℤ) * t ^ (2 : ℤ) := by rw [← zpow_add]; norm_cast
      _ = t ^ (-2 : ℤ) * t ^ (2 : ℤ) := by rw [h1]
      _ = 1 := by rw [← zpow_add]; norm_num
  suffices h : ∀ u v : Algebra m t, Commute (φ u) (φ v) from h u v
  intro u v
  induction u using Uq.induction_on with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | E i => rw [hE0]; exact Commute.zero_left _
  | F i => rw [hF0]; exact Commute.zero_left _
  | K μ =>
    induction v using Uq.induction_on with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | E i => rw [hE0]; exact Commute.zero_right _
    | F i => rw [hF0]; exact Commute.zero_right _
    | K ν => exact (show Commute _ _ from Uq.K_comm μ ν).map φ
    | add u v hu hv => rw [map_add]; exact hu.add_right hv
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
  | add u v hu hv => rw [map_add]; exact hu.add_left hv
  | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv

end relations

/-- The unit `2` of the rationals. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The character of `U_t(sl_2)` with `E, F ↦ 0` and `K_λ ↦ (-1)^λ`, at `q = 2`. -/
def signChar : Algebra 1 (two ^ (1 + 1)) →ₐ[ℚ] Module.End ℚ ℚ :=
  Uq.lift (R := (CartanDatum.typeA 1).weightDatum) (fun _ => 0) (fun _ => 0)
    (fun x => (((-1 : ℚˣ) ^ x 0 : ℚˣ) : ℚ) • (1 : Module.End ℚ ℚ)) (by simp)
    (fun x y => by
      rw [smul_mul_smul_comm, one_mul, ← Units.val_mul, ← zpow_add, Pi.add_apply])
    (by simp) (by simp)
    (fun i => by
      fin_cases i
      simp [CartanDatum.weightDatum, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A])
    (by simp) (by simp [qSerre]) (by simp [qSerre])

/-- The character `K_λ ↦ (-1)^λ` is not of type 1. -/
theorem not_isTypeOne_signChar : ¬ IsTypeOne 1 two ⟨ℚ, signChar⟩ := by
  intro h
  have hempty : ({w : ℚ | ∃ y, IsWeightVector 1 two ⟨ℚ, signChar⟩ y w} : Set ℚ) ⊆ {0} := by
    rintro w ⟨y, hy⟩
    have h1 := hy 1
    rw [form_one] at h1
    change signChar (Uq.K ℚ _ _ 1) w = _ at h1
    rw [signChar, Uq.lift_K] at h1
    simp only [Pi.one_apply, zpow_one, one_mul, Units.val_neg, Units.val_one, Module.End.one_apply,
      LinearMap.smul_apply, smul_eq_mul] at h1
    by_contra hw
    have hpos : (0 : ℚ) < (two : ℚ) ^ y 0 := zpow_pos (by norm_num [two]) _
    have : (-1 : ℚ) = (two : ℚ) ^ y 0 :=
      mul_right_cancel₀ hw (h1.trans (by rw [Units.val_zpow_eq_zpow_val]))
    linarith
  rw [IsTypeOne] at h
  have := (Submodule.span_mono hempty) (h.ge (Submodule.mem_top (x := (1 : ℚ))))
  simp at this

variable {m q} {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))}

/-- In a standard structure the braiding multiplies `e_1 ⊗ e_1` by `t^{1-1/N}` and sends
`e_1 ⊗ e_b`, `b > 1`, to `t^{-1/N} e_b ⊗ e_1`. -/
theorem braiding_first (h : IsStandard m q 𝓡) (hV : 𝓡.category (definingRep m q hq))
    (b : Fin (m + 1)) :
    𝓡.braiding (definingRep m q hq) (definingRep m q hq) hV hV
        ((Pi.single 0 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k)) =
      ((q ^ (if b = 0 then (m : ℤ) else -1) : kˣ) : k) •
        ((Pi.single b 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single 0 1 : Fin (m + 1) → k)) := by
  refine (congrArg (TensorProduct.comm k _ _)
    ((h.2.1 _ _ hV hV _ (Pi.single b 1 : Fin (m + 1) → k)).1 _ (highest_vector m q hq))).trans ?_
  refine (congrArg (· ⊗ₜ[k] _) ((definingRep_ρ_apply m q hq b).2.2 _)).trans ?_
  rw [TensorProduct.smul_tmul']
  congr 4
  rcases m with _ | m'
  · simp [TypeAVector.weightExp, Fin.fin_one_eq_zero b]
  · simp only [TypeAVector.weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, highestWeight]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Fin.val_eq_zero_iff, hj]) (by simp)]
    simp only [Fin.val_zero, if_true, Nat.le_zero, Fin.val_eq_zero_iff]
    split_ifs <;> omega

/-- In a standard structure `R` multiplies `e_N ⊗ e_N` by `t^{1-1/N}` and `e_a ⊗ e_N`, `a < N`, by
`t^{-1/N}`. -/
theorem rMatrix_last (h : IsStandard m q 𝓡) (hV : 𝓡.category (definingRep m q hq))
    (a : Fin (m + 1)) :
    (𝓡.rMatrix (definingRep m q hq) (definingRep m q hq) hV hV).val
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single (Fin.last m) 1 : Fin (m + 1) → k)) =
      ((q ^ (if a = Fin.last m then (m : ℤ) else -1) : kˣ) : k) •
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k]
          (Pi.single (Fin.last m) 1 : Fin (m + 1) → k)) := by
  refine ((h.2.1 _ _ hV hV (Pi.single a 1 : Fin (m + 1) → k) _).2 _
    (lowest_vector m q hq)).trans ?_
  refine (congrArg (· ⊗ₜ[k] _) ((definingRep_ρ_apply m q hq a).2.2 _)).trans ?_
  rw [TensorProduct.smul_tmul']
  congr 4
  rcases m with _ | m'
  · simp [TypeAVector.weightExp, Fin.fin_one_eq_zero a]
  · simp only [TypeAVector.weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lowestWeight]
    rw [Finset.sum_eq_single (Fin.last m') (fun j _ hj => by
      simp [show j.val ≠ m' from fun h => hj (Fin.ext h)]) (by simp)]
    have ha := a.isLt
    simp only [Fin.val_last, Fin.ext_iff, if_true]
    split_ifs <;> omega

/-- In a standard structure the ribbon element multiplies `e_1` by `t^{-(N² - 1)/N}`. -/
theorem ribbon_first (h : IsStandard m q 𝓡) (hV : 𝓡.category (definingRep m q hq)) :
    (𝓡.ribbon (definingRep m q hq) hV : Module.End k (definingRep m q hq).V)
        (Pi.single 0 1 : Fin (m + 1) → k) =
      ((q ^ (-((m : ℤ) * (m + 2))) : kˣ) : k) • (Pi.single 0 1 : Fin (m + 1) → k) := by
  refine (h.2.2 _ hV _ _ (highest_vector m q hq)).trans ?_
  congr 4
  have hx : highestWeight m = fun i : Fin m =>
      (if (0 : Fin (m + 1)) = i.castSucc then 1 else 0) -
        if (0 : Fin (m + 1)) = i.succ then 1 else 0 := by
    funext i
    simp [highestWeight, Fin.ext_iff, eq_comm]
  conv_lhs => rw [form, CartanDatum.scaledWeightForm_comm]
  conv_lhs => arg 3; rw [hx]
  rw [TypeAVector.scaledWeightForm_vectorWeight]
  simp only [TypeAVector.weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.val_zero,
    Nat.zero_le, if_true, highestWeight]
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 * ((n : ℤ) - j) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∀ j ∈ Finset.range n, 2 * (((n + 1 : ℕ) : ℤ) - j) = 2 * ((n : ℤ) - j) + 2 :=
        fun j _ => by push_cast; ring
      rw [Finset.sum_range_succ, Finset.sum_congr rfl e, Finset.sum_add_distrib, ih]
      simp
      ring
  rcases m with _ | m'
  · simp
  · have split : ∀ j : Fin (m' + 1),
        (((if j.val = 0 then 1 else 0) + 2) * (((m' + 1 : ℕ) : ℤ) + 1 - ((j.val : ℤ) + 1)) : ℤ) =
          (if j.val = 0 then ((m' + 1 : ℕ) : ℤ) else 0) +
            (fun j : ℕ => 2 * (((m' + 1 : ℕ) : ℤ) - j)) j.val := by
      intro j
      split_ifs with hj
      · simp [hj]
        ring
      · ring
    rw [Finset.sum_congr rfl fun j _ => split j, Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * (((m' + 1 : ℕ) : ℤ) - j)), key]
    simp [Fin.val_eq_zero_iff]
    ring

/-- In a standard structure the ribbon element is `1` on the trivial module. -/
theorem ribbon_trivial (h : IsStandard m q 𝓡) :
    (𝓡.ribbon (Hopf.FDRep.trivial k (Algebra m (q ^ (m + 1)))) 𝓡.trivial_mem :
      Module.End k k) 1 = 1 := by
  refine (h.2.2 _ 𝓡.trivial_mem 0 (1 : k) ⟨fun x => ?_, fun i => ?_⟩).trans ?_
  · change
      Coalgebra.counit (R := k) (Uq.K k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum x) * 1 = _
    simp [form, CartanDatum.scaledWeightForm, show Coalgebra.counit (R := k)
      (Uq.K k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum x) = 1 from Uq.counit_K x]
  · change
      Coalgebra.counit (R := k) (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i) * 1 = 0
    simp [show Coalgebra.counit (R := k)
      (Uq.E k (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum i) = 0 from Uq.counit_E i]
  · simp [form, CartanDatum.scaledWeightForm]

/-- Two standard structures give the same braiding of the defining representation. -/
theorem braiding_unique (𝓡' : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1))))
    (h : IsStandard m q 𝓡)
    (h' : IsStandard m q 𝓡') :
    𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
        (category_definingRep h hq) =
      𝓡'.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h' hq)
        (category_definingRep h' hq) :=
  (braiding_definingRep h hq).trans (braiding_definingRep h' hq).symm

/-- In a standard structure the braiding sends `e_a ⊗ e_b` to
`q⁻¹ (t^(δ_ab) e_b ⊗ e_a + [b < a] (t - t⁻¹) e_a ⊗ e_b)`: the part of `R` beyond the torus acts on
`e_a ⊗ e_b` with `a > b`. -/
theorem braiding_basis (h : IsStandard m q 𝓡) (a b : Fin (m + 1)) :
    𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
        (category_definingRep h hq)
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k)) =
      ((q⁻¹ : kˣ) : k) •
        ((if a = b then ((q ^ (m + 1) : kˣ) : k) else 1) •
            ((Pi.single b 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single a 1 : Fin (m + 1) → k)) +
          (if b < a then ((q ^ (m + 1) : kˣ) : k) - ((q ^ (m + 1) : kˣ) : k)⁻¹ else 0) •
            ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k))) := by
  rw [braiding_definingRep h hq]
  have e := TypeAVector.vectorBraiding_apply (Pi.basisFun k (Fin (m + 1))) ((q⁻¹ : kˣ) : k)
    ((q ^ (m + 1) : kˣ) : k) a b
  simp only [Pi.basisFun_apply] at e
  exact e

/-- In a standard structure `σ = τ ∘ R` on `V ⊗ V` satisfies the Hecke relation
`(σ - q^m) (σ + q^(-m-2)) = 0`, that is `(σ - t^(1-1/N)) (σ + t^(-1-1/N)) = 0`. -/
theorem hecke_relation (h : IsStandard m q 𝓡) :
    (𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
          (category_definingRep h hq) - ((q ^ m : kˣ) : k) • (1 : Module.End k _)) *
      (𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
          (category_definingRep h hq) + (((q ^ (m + 2))⁻¹ : kˣ) : k) • (1 : Module.End k _)) = 0 :=
  braiding_hecke h hq

/-- Both eigenvalues occur: `e_1 ⊗ e_1` has `q^m`, and `t e_a ⊗ e_b - e_b ⊗ e_a`, `a < b`, which is
not zero, has `-q^(-m-2)`. -/
theorem hecke_eigenvectors (h : IsStandard m q 𝓡) {a b : Fin (m + 1)} (hab : a < b) :
    let σ : Module.End k ((Fin (m + 1) → k) ⊗[k] (Fin (m + 1) → k)) :=
      𝓡.braiding (definingRep m q hq) (definingRep m q hq) (category_definingRep h hq)
        (category_definingRep h hq)
    let e : Fin (m + 1) → Fin (m + 1) → k := fun i => Pi.single i 1
    let w := ((q ^ (m + 1) : kˣ) : k) • (e a ⊗ₜ[k] e b) - e b ⊗ₜ[k] e a
    σ (e 0 ⊗ₜ[k] e 0) = ((q ^ m : kˣ) : k) • (e 0 ⊗ₜ[k] e 0) ∧ w ≠ 0 ∧
      σ w = (-(((q ^ (m + 2))⁻¹ : kˣ) : k)) • w := by
  intro σ e w
  have hσ : ∀ i j, σ (e i ⊗ₜ[k] e j) = ((q⁻¹ : kˣ) : k) •
      ((if i = j then ((q ^ (m + 1) : kˣ) : k) else 1) • (e j ⊗ₜ[k] e i) +
        (if j < i then ((q ^ (m + 1) : kˣ) : k) - ((q ^ (m + 1) : kˣ) : k)⁻¹ else 0) •
          (e i ⊗ₜ[k] e j)) := braiding_basis hq h
  refine ⟨?_, fun h0 => ?_, ?_⟩
  · rw [hσ]
    simp only [if_true, lt_irrefl, if_false, zero_smul, add_zero, smul_smul]
    rw [← Units.val_mul, pow_succ', inv_mul_cancel_left]
  · have h1 := congrArg (fun z => TensorProduct.lid k k
      (TensorProduct.map (LinearMap.proj b) (LinearMap.proj a) z)) h0
    simp [w, e, hab.ne, hab.ne'] at h1
  · simp only [w, map_sub, map_smul]
    rw [hσ a b, hσ b a]
    simp only [if_neg hab.ne, if_neg hab.ne', if_pos hab, if_neg hab.not_gt, one_smul, zero_smul,
      add_zero]
    have ht : ((q ^ (m + 2) : kˣ) : k) = (q : k) * ((q ^ (m + 1) : kˣ) : k) := by
      rw [← Units.val_mul, ← pow_succ']
    have hq0 := q.ne_zero
    have ht0 := (q ^ (m + 1)).ne_zero
    simp only [Units.val_inv_eq_inv_val, ht, mul_inv]
    match_scalars <;> field_simp
    ring

section LocalValues

/-- The matrices of the generators for `N = 2`, read on the components of a vector. -/
theorem apply_two {q : ℚˣ} (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) (v : Fin 2 → ℚ) :
    ((definingRep 1 q hq).ρ (E _ ℚ _ 0) v : Fin 2 → ℚ) 0 = v 1 ∧
      ((definingRep 1 q hq).ρ (F _ ℚ _ 0) v : Fin 2 → ℚ) 1 = v 0 ∧
      ∀ z a, ((definingRep 1 q hq).ρ (K _ ℚ _ z) v : Fin 2 → ℚ) a =
        ((q ^ (if a = 0 then z 0 else -z 0) : ℚˣ) : ℚ) * v a := by
  refine ⟨?_, ?_, fun z a => ?_⟩ <;>
    (change Matrix.mulVec (definingHom 1 q hq _) v _ = _; unfold definingHom TypeAVector.rep)
  · rw [E, Uq.lift_E]
    simp [TypeAVector.E, Matrix.single_mulVec]
  · rw [F, Uq.lift_F]
    simp [TypeAVector.F, Matrix.single_mulVec]
  · rw [K, Uq.lift_K]
    fin_cases a <;> simp [TypeAVector.torus, Matrix.mulVec_diagonal, TypeAVector.weightExp]

/-- For `N = 2` and `q = 2` the only extreme vectors of the defining representation are the
multiples of `e_1` and of `e_2`. -/
theorem extreme_two {q : ℚˣ} (h2 : (q : ℚ) = 2) (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) (x : Fin 1 → ℤ)
    (v : Fin 2 → ℚ) :
    (IsHighestVector 1 q (definingRep 1 q hq) x v → v = 0 ∨ v 1 = 0 ∧ x = highestWeight 1) ∧
      (IsLowestVector 1 q (definingRep 1 q hq) x v → v = 0 ∨ v 0 = 0 ∧ x = lowestWeight 1) := by
  have key : IsWeightVector 1 q (definingRep 1 q hq) x v →
      ∀ a, v a ≠ 0 → x 0 = if a = 0 then 1 else -1 := fun hv a ha => by
    have h : ((q ^ (if a = 0 then 1 else -1 : ℤ) : ℚˣ) : ℚ) * v a =
        ((q ^ form 1 1 x : ℚˣ) : ℚ) * v a :=
      ((apply_two hq v).2.2 1 a).symm.trans (congrFun (hv 1) a)
    rw [form_one, Pi.one_apply, one_mul] at h
    have h' := mul_right_cancel₀ ha h
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, h2] at h'
    exact (zpow_right_injective₀ (show (0 : ℚ) < 2 by norm_num) (by norm_num) h').symm
  refine ⟨fun ⟨hv, hE⟩ => or_iff_not_imp_left.2 fun hne => ?_,
    fun ⟨hv, hF⟩ => or_iff_not_imp_left.2 fun hne => ?_⟩
  · have h1 : v 1 = 0 := (apply_two hq v).1.symm.trans (congrFun (hE 0) 0)
    have h0 : v 0 ≠ 0 := fun h => hne (by funext j; fin_cases j <;> simp [h, h1])
    refine ⟨h1, funext fun i => ?_⟩
    fin_cases i
    simpa [highestWeight] using key hv 0 h0
  · have h0 : v 0 = 0 := (apply_two hq v).2.1.symm.trans (congrFun (hF 0) 1)
    have h1 : v 1 ≠ 0 := fun h => hne (by funext j; fin_cases j <;> simp [h, h0])
    refine ⟨h0, funext fun i => ?_⟩
    fin_cases i
    simpa [lowestWeight] using key hv 1 h1

/-- The operator on `k² ⊗ k²` that multiplies `e_1 ⊗ e_1` and `e_2 ⊗ e_2` by `c` and the other two
basis vectors by `c⁻¹`. -/
def diagonalOp (c : ℚˣ) : Module.End ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) :=
  TensorProduct.map (Matrix.toLin' !![1, 0; 0, 0]) (Matrix.toLin' !![(c : ℚ), 0; 0, (c : ℚ)⁻¹]) +
    TensorProduct.map (Matrix.toLin' !![0, 0; 0, 1]) (Matrix.toLin' !![(c : ℚ)⁻¹, 0; 0, (c : ℚ)])

/-- For `N = 2` and `q = 2` this operator has the values of `R` on the extreme vectors exactly for
`c = 2`, when it is the torus part of `R`. -/
theorem hasStandardRMatrix_diagonalOp_iff {q : ℚˣ} (h2 : (q : ℚ) = 2)
    (hq : (q ^ (1 + 1)) ^ 2 ≠ 1) (c : ℚˣ) :
    HasStandardRMatrix 1 q (definingRep 1 q hq) (definingRep 1 q hq) (diagonalOp c) ↔
      (c : ℚ) = 2 := by
  have hd : ∀ v w : Fin 2 → ℚ, diagonalOp c (v ⊗ₜ[ℚ] w) =
      (![v 0, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] ![c * w 0, (c : ℚ)⁻¹ * w 1] +
        (![0, v 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] ![(c : ℚ)⁻¹ * w 0, c * w 1] := fun v w => by
    simp only [diagonalOp, LinearMap.add_apply, TensorProduct.map_tmul]
    congr 2 <;> (funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct])
  constructor
  · intro h
    have h1 := congrArg (fun t => TensorProduct.lid ℚ ℚ
        (TensorProduct.map (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0)
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0) t))
      ((hd _ _).symm.trans
        ((h (Pi.single 0 1 : Fin 2 → ℚ) (Pi.single 0 1 : Fin 2 → ℚ)).1 _ (highest_vector 1 q hq)))
    change _ = (1 : ℚ) * ((definingRep 1 q hq).ρ (K _ ℚ _ _) (Pi.single 0 1 : Fin 2 → ℚ) :
      Fin 2 → ℚ) 0 at h1
    rw [(apply_two hq _).2.2] at h1
    simpa [highestWeight, h2] using h1
  · intro hc v w
    have hK : ∀ (z : Fin 1 → ℤ) (u : Fin 2 → ℚ), (definingRep 1 q hq).ρ (K _ ℚ _ z) u =
        (![(2 : ℚ) ^ z 0 * u 0, (2 : ℚ) ^ (-z 0) * u 1] : Fin 2 → ℚ) := fun z u => by
      funext a
      refine ((apply_two hq u).2.2 z a).trans ?_
      fin_cases a <;> simp [h2]
    have first : ∀ (x : Fin 1 → ℤ) (v w : Fin 2 → ℚ), v = 0 ∨ v 1 = 0 ∧ x = highestWeight 1 →
        diagonalOp c (v ⊗ₜ[ℚ] w) = v ⊗ₜ[ℚ] ![(2 : ℚ) ^ x 0 * w 0, (2 : ℚ) ^ (-x 0) * w 1] := by
      rintro x v w (rfl | ⟨h0, rfl⟩)
      · simp only [TensorProduct.zero_tmul, map_zero]
      · have e : (![v 0, 0] : Fin 2 → ℚ) = v := by funext a; fin_cases a <;> simp [h0]
        have e' : (![0, v 1] : Fin 2 → ℚ) = 0 := by funext a; fin_cases a <;> simp [h0]
        rw [hd, e, e', TensorProduct.zero_tmul, add_zero, hc]
        simp [highestWeight]
    have last : ∀ (x : Fin 1 → ℤ) (v w : Fin 2 → ℚ), w = 0 ∨ w 0 = 0 ∧ x = lowestWeight 1 →
        diagonalOp c (v ⊗ₜ[ℚ] w) =
          (![(2 : ℚ) ^ x 0 * v 0, (2 : ℚ) ^ (-x 0) * v 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] w := by
      rintro x v w (rfl | ⟨h0, rfl⟩)
      · simp only [TensorProduct.tmul_zero, map_zero]
      · have e : ∀ a b : ℚ, (![a * w 0, b * w 1] : Fin 2 → ℚ) = b • w := fun a b => by
          funext i; fin_cases i <;> simp [h0]
        rw [hd, e, e, hc, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
          ← TensorProduct.add_tmul]
        congr 1
        funext i
        fin_cases i <;> simp [lowestWeight]
    exact ⟨fun x hv => (first x v w ((extreme_two h2 hq x v).1 hv)).trans
        (congrArg (fun u : Fin 2 → ℚ => (v : Fin 2 → ℚ) ⊗ₜ[ℚ] u) (hK x w).symm),
      fun x hw => (last x v w ((extreme_two h2 hq x w).2 hw)).trans
        (congrArg (fun u : Fin 2 → ℚ => u ⊗ₜ[ℚ] (w : Fin 2 → ℚ)) (hK x v).symm)⟩

/-- For `N = 2` and `q = 2` a number has the values of the ribbon element on the highest weight
vectors of the defining representation exactly if it is `q⁻³ = 1/8`. -/
theorem hasStandardRibbon_smul_iff {q : ℚˣ} (h2 : (q : ℚ) = 2) (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)
    (c : ℚ) :
    HasStandardRibbon 1 q (definingRep 1 q hq) (c • 1) ↔ c = 1 / 8 := by
  have hval : ((q ^ (-form 1 (highestWeight 1) (fun i => highestWeight 1 i + 2)) : ℚˣ) : ℚ) =
      1 / 8 := by
    rw [form_one, Units.val_zpow_eq_zpow_val, h2]
    norm_num [highestWeight]
  constructor
  · intro h
    have h1 : c * (Pi.single 0 1 : Fin 2 → ℚ) 0 = _ * (Pi.single 0 1 : Fin 2 → ℚ) 0 :=
      congrFun (h _ _ (highest_vector 1 q hq)) 0
    rwa [hval, Pi.single_eq_same, mul_one, mul_one] at h1
  · rintro rfl x v hv
    obtain h0 | ⟨-, rfl⟩ := (extreme_two h2 hq x v).1 hv
    · exact (congrArg _ h0).trans ((map_zero _).trans
        ((smul_zero _).symm.trans (congrArg _ h0.symm)))
    · rw [hval]
      rfl

end LocalValues

/-- The trivial modules alone do not carry a standard structure: the defining representation is of
type 1 and not trivial. -/
theorem not_isStandard_trivialModules (hq : (q ^ (m + 1)) ^ 2 ≠ 1) (hm : 0 < m) :
    ¬ IsStandard m q (Hopf.RibbonCompletion.trivialModules k (Algebra m (q ^ (m + 1)))) := by
  intro h
  let i : Fin m := ⟨0, hm⟩
  have hV : Hopf.RibbonCompletion.IsTrivialModule k (Algebra m (q ^ (m + 1)))
      (definingRep m q hq) :=
    (h.1 _).2 (isTypeOne_definingRep m q hq)
  have h1 := (definingRep_E m q hq i i.succ).symm.trans
    (LinearMap.congr_fun (hV _) (Pi.single i.succ 1))
  rw [if_pos rfl, show Coalgebra.counit (R := k)
    (E (CartanDatum.typeA m) k (q ^ (m + 1)) i) = 0 from Uq.counit_E i] at h1
  have h2 : (Pi.single i.castSucc 1 : Fin (m + 1) → k) i.castSucc =
      (0 : k) * (Pi.single i.succ 1 : Fin (m + 1) → k) i.castSucc := congrFun h1 i.castSucc
  rw [Pi.single_eq_same, zero_mul] at h2
  exact one_ne_zero h2

/-- `2` is no root of unity. -/
theorem two_pow_ne_one (r : ℕ) (hr : 0 < r) : two ^ r ≠ 1 := by
  intro h
  have h1 : ((2 : ℚ)) ^ r = 1 := by
    have := congrArg (Units.val) h
    simpa [two, Units.val_pow_eq_pow_val] using this
  exact absurd h1 (one_lt_pow₀ (by norm_num) hr.ne').ne'

/-- For `N = 2` and `q = 2` a standard structure exists, its class contains the defining
representation, and the braiding multiplies `e_1 ⊗ e_1` by `q = 2`. -/
theorem exists_isStandard_two (hq : (two ^ (1 + 1)) ^ 2 ≠ 1) :
    ∃ 𝓡 : Hopf.RibbonCompletion ℚ (Algebra 1 (two ^ (1 + 1))), IsStandard 1 two 𝓡 ∧
      ∃ hV : 𝓡.category (definingRep 1 two hq),
        𝓡.braiding (definingRep 1 two hq) (definingRep 1 two hq) hV hV
            ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) =
          (2 : ℚ) • ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) := by
  obtain ⟨𝓡, -, h⟩ := exists_isStandard (k := ℚ) (m := 1) (q := two) two_pow_ne_one
  refine ⟨𝓡, h, (h.1 _).2 (isTypeOne_definingRep 1 two hq), ?_⟩
  refine (braiding_first hq h _ 0).trans ?_
  simp [two]
  rfl

/-- The class of a standard structure has no other modules than those of type 1: for `N = 2` and
`q = 2` the character `K_λ ↦ (-1)^λ` is not in it. -/
theorem signChar_notMem {𝓡 : Hopf.RibbonCompletion ℚ (Algebra 1 (two ^ (1 + 1)))}
    (h : IsStandard 1 two 𝓡) : ¬ 𝓡.category ⟨ℚ, signChar⟩ :=
  fun hc => not_isTypeOne_signChar ((h.1 _).1 hc)

/-- For `N = 2`, `q = 2` there is a ribbon structure with the class and the R-matrix of a standard
one whose ribbon element is `-1/8` on `e_1`, not `1/8`; it is not standard. -/
theorem exists_other_ribbon_two (hq : (two ^ (1 + 1)) ^ 2 ≠ 1) :
    ∃ 𝓡 𝓡' : Hopf.RibbonCompletion ℚ (Algebra 1 (two ^ (1 + 1))), IsStandard 1 two 𝓡 ∧
      (∀ W, 𝓡'.category W ↔ IsTypeOne 1 two W) ∧
      (∀ V W hV hW hV' hW', 𝓡'.rMatrix V W hV' hW' = 𝓡.rMatrix V W hV hW) ∧
      (∃ hV : 𝓡'.category (definingRep 1 two hq),
        (𝓡'.ribbon (definingRep 1 two hq) hV : Module.End ℚ (definingRep 1 two hq).V)
            (Pi.single 0 1 : Fin 2 → ℚ) = (-1 / 8 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ)) ∧
      ¬ IsStandard 1 two 𝓡' := by
  obtain ⟨𝓡, -, h⟩ := exists_isStandard (k := ℚ) (m := 1) (q := two) two_pow_ne_one
  obtain ⟨𝓡', hcat, hR, h'⟩ := exists_ribbon_mul_sign two_pow_ne_one h.1
    (fun x => (-1 : ℚˣ) ^ x 0) (fun x y => by simp [zpow_add])
    (fun i => by
      fin_cases i
      simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
        CartanDatum.ofSymm, CartanMatrix.A])
    (fun x => by simp [zpow_neg, ← inv_zpow])
  have hV : 𝓡.category (definingRep 1 two hq) :=
    (h.1 _).2 (isTypeOne_definingRep 1 two hq)
  have hV' := (hcat _).2 hV
  obtain ⟨hw, hE⟩ := highest_vector 1 two hq
  have hval : (𝓡'.ribbon _ hV' : Module.End ℚ (definingRep 1 two hq).V)
      (Pi.single 0 1 : Fin 2 → ℚ) = (-1 / 8 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) := by
    refine (h' _ hV hV' _ _ hw).trans ((congrArg _ (ribbon_first hq h hV)).trans ?_)
    refine (smul_smul _ _ (Pi.single 0 1 : Fin 2 → ℚ)).trans ?_
    congr 1
    simp [highestWeight, two]
    norm_num
  refine ⟨𝓡, 𝓡', h, fun W => (hcat W).trans (h.1 W), hR, ⟨hV', hval⟩, fun hs => ?_⟩
  have h8 : (-1 / 8 : ℚ) * (Pi.single 0 1 : Fin 2 → ℚ) 0 =
      ((two ^ (-((1 : ℕ) * ((1 : ℕ) + 2) : ℤ)) : ℚˣ) : ℚ) * (Pi.single 0 1 : Fin 2 → ℚ) 0 :=
    congrFun (hval.symm.trans (ribbon_first hq hs hV')) 0
  norm_num [two] at h8

section AdjointForm

variable {k : Type u} [Field k] (m : ℕ) (q t : kˣ)

/-- The map into `U_t(sl_N)` of the quantum group generated by the `E_i`, the `F_i` and one
`K_i^{±1}` for every simple root. -/
def ofAdjointForm :
    Uq k t (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[k] Algebra m t :=
  Uq.ofRootLattice t (CartanDatum.typeA m).weightDatum

/-- The quantum group with one `K_i^{±1}` for every simple root is a subalgebra: the map is
injective. -/
theorem ofAdjointForm_injective : Function.Injective (ofAdjointForm (k := k) m t) :=
  Uq.ofRootLattice_injective
    (Uq.rootSum_weightLattice_injective_of_det_ne_zero (CartanDatum.typeA m)
      (by rw [TypeAVector.det_cartan_typeA]; omega))

/-- The map sends `E_i` to `E_i`, `F_i` to `F_i` and `K_i` to `K_(α_i)`, and it respects the
coproduct and the counit. -/
theorem ofAdjointForm_hopf (i : Fin m) (x : Uq k t (RootDatum.rootLattice (CartanDatum.typeA m))) :
    ofAdjointForm m t (Uq.E k t _ i) = E (CartanDatum.typeA m) k t i ∧
      ofAdjointForm m t (Uq.F k t _ i) = F (CartanDatum.typeA m) k t i ∧
      ofAdjointForm m t (Uq.K k t _ (Finsupp.single i 1)) =
        K (CartanDatum.typeA m) k t (fun j => (CartanDatum.typeA m).cartan j i) ∧
      Coalgebra.comul (R := k) (ofAdjointForm m t x) =
        Algebra.TensorProduct.map (ofAdjointForm m t) (ofAdjointForm m t)
          (Uq.comul k t _ x) ∧
      Coalgebra.counit (R := k) (ofAdjointForm m t x) = Uq.counit k t _ x :=
  ⟨Uq.ofRootLattice_E t _ i, Uq.ofRootLattice_F t _ i,
    Uq.ofRootLattice_K_single (CartanDatum.typeA m) k t i,
    Uq.comul_mapLattice (Uq.rootSum _) (Uq.rootSum_root _) (Uq.pairing_rootSum _) x,
    Uq.counit_mapLattice (Uq.rootSum _) (Uq.rootSum_root _) (Uq.pairing_rootSum _) x⟩

/-- Every element is a sum of products of a `K_λ` and an element of that subalgebra. -/
theorem span_K_mul_ofAdjointForm :
    Submodule.span k {y : Algebra m t | ∃ (x : Fin m → ℤ)
      (u : Uq k t (RootDatum.rootLattice (CartanDatum.typeA m))),
        y = K (CartanDatum.typeA m) k t x * ofAdjointForm m t u} = ⊤ :=
  Uq.span_K_mul_ofRootLattice t (LatticeDatum.weightLattice (CartanDatum.typeA m))

/-- For `N ≥ 2` the element `K_(ω_1)` is not in that subalgebra. -/
theorem K_highest_not_mem_adjointForm (hm : 0 < m) :
    K (CartanDatum.typeA m) k t (highestWeight m) ∉ Set.range (ofAdjointForm (k := k) m t) := by
  intro hmem
  obtain ⟨μ, hμ⟩ := (Uq.K_mem_range_ofRootLattice_iff (k := k) (q := t)
    (R := LatticeDatum.weightLattice (CartanDatum.typeA m)) (highestWeight m)).1 hmem
  have hdvd : ∀ ν : Fin m →₀ ℤ, ((m : ℤ) + 1) ∣ TypeAVector.weightExp 0
      (Uq.rootSum (LatticeDatum.weightLattice (CartanDatum.typeA m)) ν) := by
    intro ν
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν =>
      rw [map_add, map_add]
      exact dvd_add hμ hν
    | single i n =>
      rw [Uq.rootSum_weightLattice_single, map_zsmul, smul_eq_mul]
      refine Dvd.dvd.mul_left ?_ n
      exact ⟨_, TypeAVector.isWeightExp_weightExp.2 0 i⟩
  have h1 := hdvd μ
  rw [hμ] at h1
  have h2 : TypeAVector.weightExp 0 (highestWeight m) = (m : ℤ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [TypeAVector.weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, highestWeight]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Fin.val_eq_zero_iff, hj]) (by simp)]
    simp
  rw [h2] at h1
  have := Int.le_of_dvd (by omega) h1
  omega

/-- The L-operator of the defining representation in a standard structure does not have values in
that subalgebra, so the quantum group of the weight lattice is needed. -/
theorem lPlus_not_mem_adjointForm (hm : 0 < m) {hq : (q ^ (m + 1)) ^ 2 ≠ 1}
    {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))} [𝓡.LOperators] (h : IsStandard m q 𝓡)
    (hV : 𝓡.category (definingRep m q hq)) :
    (𝓡.lPlus (definingRep m q hq) hV :
        Module.End k (definingRep m q hq).V ⊗[k] Algebra m (q ^ (m + 1))) ∉
      Set.range ((ofAdjointForm (k := k) m (q ^ (m + 1))).toLinearMap.lTensor
        (Module.End k (definingRep m q hq).V)) := by
  rintro ⟨P, hP⟩
  have h1 : (LinearMap.applyₗ (R := k) (Pi.single 0 1 : Fin (m + 1) → k)).rTensor
      (Algebra m (q ^ (m + 1))) (𝓡.lPlus (definingRep m q hq) hV :
        Module.End k (definingRep m q hq).V ⊗[k] Algebra m (q ^ (m + 1))) =
      (Pi.single 0 1 : Fin (m + 1) → k) ⊗ₜ[k] K (CartanDatum.typeA m) k (q ^ (m + 1))
        (highestWeight m) :=
    (Hopf.RibbonCompletion.LOperators.hasEnoughModules (𝓡 := 𝓡)).ext_of_applyₗ fun W hW w =>
      (Hopf.RibbonCompletion.actOn_apply_tmul W.ρ _ _ w).symm.trans
        ((LinearMap.congr_fun (Hopf.RibbonCompletion.LOperators.actOn_lPlus (𝓡 := 𝓡) _ W hV hW)
          _).trans ((h.2.1 _ W hV hW _ w).1 _ (highest_vector m q hq)))
  rw [← hP] at h1
  let p₀ : (definingRep m q hq).V →ₗ[k] k :=
    LinearMap.proj (R := k) (φ := fun _ : Fin (m + 1) => k) 0
  let φ : Module.End k (definingRep m q hq).V →ₗ[k] k :=
    p₀ ∘ₗ LinearMap.applyₗ (R := k) (Pi.single 0 1 : Fin (m + 1) → k)
  have key : ∀ P, TensorProduct.lid k (Algebra m (q ^ (m + 1))) (φ.rTensor _
      ((ofAdjointForm (k := k) m (q ^ (m + 1))).toLinearMap.lTensor _ P)) =
      ofAdjointForm m (q ^ (m + 1)) (TensorProduct.lid k _ (φ.rTensor _ P)) := by
    intro P
    induction P using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    | tmul f u => exact (map_smul (ofAdjointForm (k := k) m (q ^ (m + 1))) (φ f) u).symm
    | add P P' hP hP' =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hP, hP']
  have h2 : TensorProduct.lid k (Algebra m (q ^ (m + 1))) (φ.rTensor _
      ((ofAdjointForm (k := k) m (q ^ (m + 1))).toLinearMap.lTensor _ P)) =
      p₀ (Pi.single 0 1 : Fin (m + 1) → k) •
        K (CartanDatum.typeA m) k (q ^ (m + 1)) (highestWeight m) := by
    rw [LinearMap.rTensor_comp_apply]
    exact congrArg (fun z => TensorProduct.lid k _ (p₀.rTensor _ z)) h1
  have h3 : p₀ (Pi.single 0 1 : Fin (m + 1) → k) = 1 := by
    change (Pi.single 0 1 : Fin (m + 1) → k) 0 = 1
    simp
  rw [h3, one_smul, key P] at h2
  exact K_highest_not_mem_adjointForm (k := k) m (q ^ (m + 1)) hm ⟨_, h2⟩

end AdjointForm

end QuantumGroup.SlN.Sanity

end
