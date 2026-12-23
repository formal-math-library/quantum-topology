/-
Tests for the q-Schur algebras.
-/
import Canon.LinearAlgebra.TensorPowerSite.Sanity
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published2.QSchur
import Canon.QuantumGroup.JimboRMatrix.Sanity
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the q-Schur algebras

* For `q` not a root of unity the q-Schur algebra is the image of `U_q(gl_N)`, by the double
  centraliser theorem.
* At `q = 1` it consists of the endomorphisms that commute with the permutations of the factors: the
  classical Schur algebra.
* In degrees `0` and `1` it is everything; in degree `2` the operator `e_11 ⊗ 1` is not in it.
* The operators of an element of `U_q(gl_N)` form a sequence in the product of the q-Schur algebras.
-/

namespace Published2.QSchur.Sanity

open scoped TensorProduct
open QuantumGroup

section General

variable {k : Type*} [CommRing k] (q : kˣ) {N n : ℕ}

/-- Property. In degree at most `1` every endomorphism is in the q-Schur algebra. -/
theorem algebra_eq_top (hn : n ≤ 1) : algebra q N n = ⊤ := by
  have : IsEmpty (Fin (n - 1)) := by
    rw [Nat.sub_eq_zero_of_le hn]
    infer_instance
  rw [algebra, Set.range_eq_empty, Subalgebra.centralizer_eq_top_iff_subset]
  exact Set.empty_subset _

/-- Example. In degree `2` Jimbo's R-matrix itself is in the q-Schur algebra, as the Hecke algebra
of degree `2` is commutative. -/
theorem jimboRMatrix_mem :
    TensorPower.adjacentOperator k (Fin N → k) 2 0 (jimboRMatrix q N) ∈ algebra q N 2 := by
  rw [algebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  intro i
  rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]

/-- The permutation of the factors, as an endomorphism of the tensor power. -/
noncomputable def permute (k : Type*) [CommRing k] (N : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Module.End k (⨂[k]^n (Fin N → k)) :=
  (PiTensorProduct.reindex k (fun _ => Fin N → k) σ).toLinearMap

/-- Property. At `q = 1` the q-Schur algebra is the classical Schur algebra: the endomorphisms that
commute with all permutations of the factors. -/
theorem mem_algebra_one (x : Module.End k (⨂[k]^n (Fin N → k))) :
    x ∈ algebra (1 : kˣ) N n ↔ ∀ σ : Equiv.Perm (Fin n), Commute x (permute k N σ) := by
  have hswap : ∀ i : Fin (n - 1), TensorPower.adjacentOperator k (Fin N → k) n i
      (jimboRMatrix (1 : kˣ) N) =
        permute k N (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) := fun i => by
    rw [JimboRMatrixSanity.at_one]
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      TensorPower.AdjacentOperatorSanity.adjacentOperator_comm_tprod n i ⟨i, by omega⟩
        ⟨i + 1, by omega⟩ rfl rfl, permute, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
    rfl
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), permute k N (σ * τ) = permute k N σ * permute k N τ :=
    fun σ τ => PiTensorProduct.ext (MultilinearMap.ext fun f => by
      simp only [permute, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        Module.End.mul_apply, PiTensorProduct.reindex_tprod]
      rfl)
  have hone : permute k N (1 : Equiv.Perm (Fin n)) = 1 :=
    PiTensorProduct.ext (MultilinearMap.ext fun f => by
      simp only [permute, LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
        Module.End.one_apply, PiTensorProduct.reindex_tprod]
      rfl)
  rw [algebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine ⟨fun h σ => ?_, fun h i => ?_⟩
  · obtain _ | n := n
    · rw [Subsingleton.elim σ 1, hone]
      exact Commute.one_right x
    · have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction hσ using Submonoid.closure_induction with
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hτ
        have := h i
        rw [hswap] at this
        exact this.symm
      | one =>
        rw [hone]
        exact Commute.one_right x
      | mul σ τ _ _ hσ hτ =>
        rw [hmul]
        exact hσ.mul_right hτ
  · rw [hswap]
    exact (h _).eq.symm

/-- Example. In degree `2` the projection of the first factor to the first basis vector is not in
the q-Schur algebra. -/
theorem notMem_algebra_two [Nontrivial k] :
    TensorPower.adjacentOperator k (Fin 2 → k) 2 0
      (TensorProduct.map (LinearMap.single k (fun _ => k) 0 ∘ₗ LinearMap.proj 0) LinearMap.id) ∉
        algebra q 2 2 := by
  intro h
  rw [algebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range] at h
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have hput : ∀ v w x y : Fin 2 → k, TensorPower.insertTwo h01 ![v, w] (x ⊗ₜ[k] y) =
      PiTensorProduct.tprod k ![x, y] := fun v w x y => by
    rw [TensorPower.insertTwo_tmul]
    congr 1
    ext i j
    fin_cases i <;> simp
  have hR := JimboRMatrixSanity.apply_lt q (N := 2) (a := 0) (b := 1) Fin.zero_lt_one
  have hp : (LinearMap.single k (fun _ => k) 0 ∘ₗ LinearMap.proj 0 : Module.End k (Fin 2 → k))
      (Pi.single 0 1) = Pi.single 0 1 := by simp
  have hp' : (LinearMap.single k (fun _ => k) 0 ∘ₗ LinearMap.proj 0 : Module.End k (Fin 2 → k))
      (Pi.single 1 1) = 0 := by simp
  have h' := LinearMap.congr_fun (h 0) (PiTensorProduct.tprod k ![Pi.single 0 1, Pi.single 1 1])
  simp only [Module.End.mul_apply, TensorPower.adjacentOperator_tprod 0 h01 rfl rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, TensorProduct.map_tmul, hR, hp, hput, hp',
    LinearMap.id_apply, TensorProduct.zero_tmul, map_zero] at h'
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap
    fun i => (LinearMap.proj (1 - i) : (Fin 2 → k) →ₗ[k] k))) h'
  simp at this

/-- Example. A sequence with this term in degree `2` is not in the product of the q-Schur
algebras. -/
theorem notMem_product [Nontrivial k] (x : ∀ n, Module.End k (⨂[k]^n (Fin 2 → k)))
    (hx : x 2 = TensorPower.adjacentOperator k (Fin 2 → k) 2 0 (TensorProduct.map
      (LinearMap.single k (fun _ => k) 0 ∘ₗ LinearMap.proj 0) LinearMap.id)) :
    x ∉ product q 2 := fun h =>
  notMem_algebra_two q (hx ▸ h 2 (Set.mem_univ 2))

end General

section Field

variable {k : Type*} [Field k] (q : kˣ) {N n : ℕ}

/-- Property. For `q` not a root of unity the q-Schur algebra is the image of `U_q(gl_N)`. -/
theorem range_tensorPowerRep (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) :
    (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range = algebra q N n := by
  have hroot : ∀ m : ℕ, 0 < m → (q : k) ^ m ≠ 1 := fun m hm h =>
    hq m hm (Units.ext (by simpa using h))
  ext x
  rw [algebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  have h : x ∈ (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range ↔
      QuantumSchurWeyl.toWords k N n x ∈ QuantumSchurWeyl.actionAlgebra (q : k) := by
    rw [← QuantumSchurWeyl.map_range_tensorPowerRep q (hq 2 two_pos)]
    exact ((QuantumSchurWeyl.toWords k N n).injective.mem_set_image (s := (Hopf.tensorPowerRep
      (glVectorRep q N (hq 2 two_pos)) n).range)).symm
  rw [h]
  constructor
  · intro hx i
    refine ((QuantumSchurWeyl.toWords k N n).injective ?_).symm
    rw [map_mul, map_mul, QuantumSchurWeyl.conj_adjacentOperator]
    exact (QuantumSchurWeyl.commute_exchange_of_mem q.ne_zero hx rfl).eq
  · intro hx
    refine QuantumSchurWeyl.mem_actionAlgebra_of_commute q.ne_zero hroot fun u v huv => ?_
    have := congrArg (QuantumSchurWeyl.toWords k N n) (hx ⟨u, by omega⟩)
    rw [map_mul, map_mul, QuantumSchurWeyl.conj_adjacentOperator] at this
    have hv : HeckeAlgebraB.TensorRep.posR (⟨u, by omega⟩ : Fin (n - 1)) = v := Fin.ext huv.symm
    rw [hv] at this
    exact this.symm

/-- Property. The operators of an element of `U_q(gl_N)` on all tensor powers form a sequence in the
product of the q-Schur algebras. -/
theorem tensorPowerRep_mem_product (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (u : Uq k q (glLattice N)) :
    (fun n => Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n u) ∈ product q N :=
  fun n _ => by
    change _ ∈ algebra q N n
    rw [← range_tensorPowerRep q hq]
    exact ⟨u, rfl⟩

end Field

end Published2.QSchur.Sanity
