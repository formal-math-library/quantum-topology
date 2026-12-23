import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots


open TensorProduct

namespace BraidedVectorSpace

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def braidingOneTwo (c : Module.End k (V ⊗[k] V)) : Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  c.rTensor V

def braidingTwoThree (c : Module.End k (V ⊗[k] V)) : Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ c.lTensor V ∘ₗ
    (TensorProduct.assoc k V V V).toLinearMap

end BraidedVectorSpace

structure BraidedVectorSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  braiding : V ⊗[k] V ≃ₗ[k] V ⊗[k] V
  braid_eq : BraidedVectorSpace.braidingOneTwo braiding.toLinearMap *
      BraidedVectorSpace.braidingTwoThree braiding.toLinearMap *
      BraidedVectorSpace.braidingOneTwo braiding.toLinearMap =
    BraidedVectorSpace.braidingTwoThree braiding.toLinearMap *
      BraidedVectorSpace.braidingOneTwo braiding.toLinearMap *
      BraidedVectorSpace.braidingTwoThree braiding.toLinearMap

namespace BraidedVectorSpace

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def IsHeckeType (B : BraidedVectorSpace k V) (q : k) : Prop :=
  q ≠ 0 ∧ (B.braiding.toLinearMap - algebraMap k (Module.End k (V ⊗[k] V)) q) *
    (B.braiding.toLinearMap + 1) = 0

def IsSymmetry (B : BraidedVectorSpace k V) : Prop := B.IsHeckeType 1

structure TypeAData (k : Type*) [Field k] (n : ℕ) where
  order : ℕ
  two_lt_order : 2 < order
  q : kˣ
  isPrimitiveRoot : IsPrimitiveRoot q order
  scalar : Fin n → Fin n → kˣ
  exists_pow_eq_one : ∀ i j, ∃ m : ℕ, 0 < m ∧ scalar i j ^ m = 1
  scalar_self : ∀ i, scalar i i = q
  scalar_mul_adjacent : ∀ i j : Fin n, (i : ℕ) + 1 = j → scalar i j * scalar j i = q⁻¹
  scalar_mul_far : ∀ i j : Fin n, (i : ℕ) + 1 < j → scalar i j * scalar j i = 1

noncomputable def typeA {n : ℕ} (d : TypeAData k n) : BraidedVectorSpace k (Fin n →₀ k) where
  braiding := finsuppTensorFinsupp' k (Fin n) (Fin n) ≪≫ₗ
    LinearEquiv.ofLinearMap
      (Finsupp.lsum k fun p => ((d.scalar p.1 p.2 : kˣ) : k) • Finsupp.lsingle p.swap)
      (Finsupp.lsum k fun p => (((d.scalar p.2 p.1)⁻¹ : kˣ) : k) • Finsupp.lsingle p.swap)
      (Finsupp.lhom_ext fun p a => by
        simp only [Units.val_inv_eq_inv_val, LinearMap.coe_comp, Finsupp.coe_lsum,
          LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply, Finsupp.lsingle_apply,
          Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, Finsupp.smul_single,
          smul_eq_mul, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap, ne_eq, Units.ne_zero,
          not_false_eq_true, mul_inv_cancel_left₀, LinearMap.id_coe, id_eq])
      (Finsupp.lhom_ext fun p a => by
        simp only [Units.val_inv_eq_inv_val, LinearMap.coe_comp, Finsupp.coe_lsum,
          LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply, Finsupp.lsingle_apply,
          Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, Finsupp.smul_single,
          smul_eq_mul, Prod.snd_swap, Prod.fst_swap, Prod.swap_swap, ne_eq, Units.ne_zero,
          not_false_eq_true, inv_mul_cancel_left₀, LinearMap.id_coe, id_eq]) ≪≫ₗ
    (finsuppTensorFinsupp' k (Fin n) (Fin n)).symm
  braid_eq := by
    refine ((Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).tensorProduct
      Finsupp.basisSingleOne).ext fun p => ?_
    simp only [braidingOneTwo, Units.val_inv_eq_inv_val, braidingTwoThree, mul_assoc,
      Module.Basis.tensorProduct_apply', Finsupp.coe_basisSingleOne, Module.End.mul_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      finsuppTensorFinsupp'_single_tmul_single, Prod.mk.eta, mul_one,
      LinearEquiv.coe_ofLinearMap, Finsupp.coe_lsum, LinearMap.coe_smul, Pi.smul_apply,
      Finsupp.lsingle_apply, Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, map_smul,
      finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, Prod.fst_swap, Prod.snd_swap,
      ← smul_tmul', LinearMap.coe_comp, Function.comp_apply, assoc_tmul, LinearMap.lTensor_tmul,
      Prod.swap_prod_mk, tmul_smul, assoc_symm_tmul, smul_smul, mul_comm, mul_left_comm]

end BraidedVectorSpace

namespace BraidGroup

variable {n : ℕ}

noncomputable def matsumotoSection (ω : Equiv.Perm (Fin n)) : BraidGroup n :=
  permBraid ω⁻¹

noncomputable def quantumSymmetrizer (k : Type*) [CommRing k] (n : ℕ) :
    MonoidAlgebra k (BraidGroup n) :=
  ∑ ω : Equiv.Perm (Fin n), MonoidAlgebra.of k _ (matsumotoSection ω)

def shuffles (i j : ℕ) : Finset (Equiv.Perm (Fin (i + j))) :=
  Finset.univ.filter fun ω => ∀ a b : Fin (i + j), a < b → ((b : ℕ) < i ∨ i ≤ (a : ℕ)) → ω a < ω b

noncomputable def shuffleSum (k : Type*) [CommRing k] (i j : ℕ) :
    MonoidAlgebra k (BraidGroup (i + j)) :=
  ∑ ω ∈ shuffles i j, MonoidAlgebra.of k _ (matsumotoSection ω⁻¹)

end BraidGroup

abbrev HeckeAlgebraTypeA (k : Type*) [CommRing k] (q : k) (n : ℕ) : Type _ :=
  RingQuot fun a b : MonoidAlgebra k (BraidGroup n) => ∃ i : Fin (n - 1),
    a = (MonoidAlgebra.of k _ (BraidGroup.sigma i) - algebraMap k _ q) *
      (MonoidAlgebra.of k _ (BraidGroup.sigma i) + 1) ∧ b = 0

namespace HeckeAlgebraTypeA

variable {k : Type*} [CommRing k] {q : k} {n : ℕ}

noncomputable def T (i : Fin (n - 1)) : HeckeAlgebraTypeA k q n :=
  RingQuot.mkAlgHom k _ (MonoidAlgebra.of k _ (BraidGroup.sigma i))

end HeckeAlgebraTypeA
