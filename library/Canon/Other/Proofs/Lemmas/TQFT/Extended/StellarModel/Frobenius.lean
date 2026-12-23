import Canon.Other.Proofs.Lemmas.Category.FrobeniusTriple
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Elbows
import Canon.Other.Proofs.TQFT.Extended.StellarFrobenius

/-!
# The trace on the elbows of a stellar Frobenius algebra

The trace does not see in which algebra, `A` or its opposite, the elbows are paired, nor which of
them is flipped. Separability of a symmetric Frobenius algebra provides an element which inverts
the window: inserted between the two factors of the copairing, in either order, it gives the unit.
-/

universe u

open scoped TensorProduct

namespace Canon

namespace FrobeniusTriple

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (F : FrobeniusTriple k A)

/-- The copairing of a symmetric Frobenius triple is symmetric. -/
theorem IsSymmetric.sum_swap_eq (hF : F.IsSymmetric) {ι : Type*} {s : Finset ι} {a b : ι → A}
    (hS : F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i) : ∑ i ∈ s, b i ⊗ₜ[k] a i = F.copairing := by
  calc ∑ i ∈ s, b i ⊗ₜ[k] a i
      = ∑ i ∈ s, (∑ j ∈ s, F.counit (b j * b i) • a j) ⊗ₜ[k] a i :=
        Finset.sum_congr rfl fun i _ => by rw [F.sum_counit_mul_smul hS]
    _ = ∑ j ∈ s, a j ⊗ₜ[k] ∑ i ∈ s, F.counit (b i * b j) • a i := by
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hF]
    _ = ∑ j ∈ s, a j ⊗ₜ[k] b j :=
        Finset.sum_congr rfl fun j _ => by rw [F.sum_counit_mul_smul hS]
    _ = F.copairing := hS.symm

/-- On a separable symmetric Frobenius algebra, some element inserted between the two factors of
the copairing, in either order, gives the unit. -/
theorem exists_sum_mul_mul_eq_one (hF : F.IsSymmetric) (h : IsSeparableAlgebra k A) :
    ∃ z : A, ∀ {ι : Type u} (s : Finset ι) (a b : ι → A),
      F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i →
        ∑ i ∈ s, a i * z * b i = 1 ∧ ∑ i ∈ s, b i * z * a i = 1 := by
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset e
  refine ⟨∑ l ∈ T, F.counit l.1 • l.2, fun s a b hS => ?_⟩
  set z := ∑ l ∈ T, F.counit l.1 • l.2 with hz
  have key : ∀ i, ∑ l ∈ T, F.counit (b i * l.1) • l.2 = z * b i := fun i => by
    simpa [hz, Finset.sum_mul] using he.sum_apply ((LinearMap.lsmul k A).comp F.counit) (b i)
  have hfst : ∑ i ∈ s, a i * z * b i = 1 :=
    calc ∑ i ∈ s, a i * z * b i
        = ∑ i ∈ s, a i * ∑ l ∈ T, F.counit (b i * l.1) • l.2 :=
          Finset.sum_congr rfl fun i _ => by rw [key, mul_assoc]
      _ = ∑ l ∈ T, (∑ i ∈ s, F.counit (b i * l.1) • a i) * l.2 := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
          exact Finset.sum_comm
      _ = ∑ l ∈ T, l.1 * l.2 := Finset.sum_congr rfl fun l _ => by rw [F.sum_counit_mul_smul hS]
      _ = 1 := by simpa using h1
  have hswap := congrArg (TensorProduct.lift ((LinearMap.mul k A).comp (LinearMap.mulRight k z)))
    ((IsSymmetric.sum_swap_eq F hF hS).trans hS)
  refine ⟨hfst, Eq.trans ?_ hfst⟩
  simpa using hswap

end FrobeniusTriple

namespace StellarFrobenius

open Alg2 CategoryTheory

variable {k : Type u} [CommRing k] (X : StellarFrobenius k)

/-- Before taking the trace, either factor of a pairing may be flipped. -/
lemma counit_unitPairing_flipInv (n : space X.stellar.context.inv)
    (m : space X.stellar.context.hom) :
    X.frobenius.counit (unitPairing X.stellar.context (X.stellar.flipInv n) m) =
      X.frobenius.counit (unitPairing X.stellar.context n (X.stellar.flip m)) :=
  X.compatible n m

/-- The trace does not see in which of the two algebras two elements of the context are paired. -/
lemma counit_counitPairing (m : space X.stellar.context.hom)
    (n : space X.stellar.context.inv) :
    X.frobenius.counit ((opLin X.algebra).symm (counitPairing X.stellar.context m n)) =
      X.frobenius.counit (unitPairing X.stellar.context n m) := by
  rw [X.stellar.counitPairing_eq, LinearEquiv.symm_apply_apply, X.counit_unitPairing_flipInv,
    X.stellar.flip_flip]

end StellarFrobenius

end Canon
