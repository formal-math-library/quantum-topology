/-
Tests of the counit of a quantum affine algebra and of the trivial representation.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignCentral
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignWeight
import Canon.Published3.QuantumGroup.AffineCounit
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.QuantumGroup.QuantumSlTwo.Hopf
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `Published3.QuantumAffine.counit` and `Published3.trivialRep`

* the values on the generators, which determine the counit;
* the values of the source on the Drinfeld–Jimbo generators of the node `0`;
* there are other characters, with `k_i ↦ -1` or `c^{1/2} ↦ -1`;
* the trivial representation of a bialgebra is the unit for the tensor product;
* the trivial representation of `U_q(sl₂)` is that of the source, the one of a group algebra is
  Mathlib's, and that of a quantum affine algebra is the trivial module of the library.
-/

namespace Published3.QuantumAffine.AffineCounitSanity

open QuantumGroup QuantumGroup.QuantumAffine
open scoped TensorProduct

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- Value. The counit kills the `x^±_{i,r}`. -/
theorem counit_x (s : ℤˣ) (i : I) (r : ℤ) : counit C q (x C q s i r) = 0 := by
  simp [counit, x, freeX, counitGen]

/-- Value. The counit kills the `h_{i,r}`. -/
theorem counit_h (i : I) (r : {r : ℤ // r ≠ 0}) : counit C q (h C q i r) = 0 := by
  simp [counit, h, freeH, counitGen]

/-- Value. The counit sends the `k_i^{±1}` to `1`. -/
theorem counit_k (s : ℤˣ) (i : I) : counit C q (k C q s i) = 1 := by
  simp [counit, k, freeK, counitGen]

/-- Value. The counit sends `c^{±1/2}` to `1`. -/
theorem counit_cHalf (s : ℤˣ) : counit C q (cHalf C q s) = 1 := by
  simp [counit, cHalf, freeC, counitGen]

/-- Property. The counit is the only character with these values. -/
theorem eq_counit (f : QuantumAffine C q →ₐ[ℂ] ℂ) (hx : ∀ s i r, f (x C q s i r) = 0)
    (hh : ∀ i r, f (h C q i r) = 0) (hk : ∀ s i, f (k C q s i) = 1)
    (hc : ∀ s, f (cHalf C q s) = 1) : f = counit C q := by
  refine algHom_ext fun g => ?_
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact (hx s i r).trans (counit_x C q s i r).symm
  · exact (hh i r).trans (counit_h C q i r).symm
  · exact (hk s i).trans (counit_k C q s i).symm
  · exact (hc s).trans (counit_cHalf C q s).symm

/-- Non-example. The algebra has other characters: one with `k_i ↦ -1` and one with
`c^{1/2} ↦ -1`. -/
theorem exists_ne_counit (i : I) :
    (∃ f : QuantumAffine C q →ₐ[ℂ] ℂ, f (k C q 1 i) = -1 ∧ f ≠ counit C q) ∧
      ∃ f : QuantumAffine C q →ₐ[ℂ] ℂ, f (cHalf C q 1) = -1 ∧ f ≠ counit C q := by
  have hk : signWeightHom C q (k C q 1 i) = -1 := by
    simp [signWeightHom, k, freeK, signWeightGen]
  have hc : signCentralHom C q (cHalf C q 1) = -1 := by
    simp [signCentralHom, cHalf, freeC, signCentralGen]
  refine ⟨⟨_, hk, fun h => ?_⟩, ⟨_, hc, fun h => ?_⟩⟩
  · rw [h, counit_k] at hk
    norm_num at hk
  · rw [h, counit_cHalf] at hc
    norm_num at hc

/-- Property. The counit sends the monomials in the `k_i^{±1}` to `1`. -/
theorem counit_kMonomial (μ : I →₀ ℤ) :
    counit C q (kMonomial C q μ : (QuantumAffine C q)ˣ) = 1 := by
  have h : Units.map (counit C q : QuantumAffine C q →* ℂ) (kMonomial C q μ) = 1 := by
    induction μ using Finsupp.induction_linear with
    | zero => rw [kMonomial_zero, map_one]
    | add μ ν hμ hν => rw [kMonomial_add, map_mul, hμ, hν, one_mul]
    | single i n =>
      have h : Units.map (counit C q : QuantumAffine C q →* ℂ) (kUnit C q i) = 1 :=
        Units.ext (counit_k C q 1 i)
      rw [kMonomial_single, map_zpow, h, one_zpow]
  exact congrArg Units.val h

/-- Property of the source. The counit sends the Drinfeld–Jimbo generators `e_0`, `f_0` of the node
`0` to `0`, and `k_0^{±1} = k_θ^{∓1}` to `1`. -/
theorem counit_nodeZero [Fintype I] [DecidableEq I] (l : List I) (j : I) (s : ℤˣ) :
    counit C q (eZero C q l j) = 0 ∧ counit C q (fZero C q l j) = 0 ∧
      counit C q (kTheta C q l j s) = 1 := by
  have hw : ∀ (s : ℤˣ) (a : QuantumAffine C q), counit C q a = 0 →
      counit C q (l.foldr (wOperator C q s) a) = 0 := by
    intro s a ha
    induction l with
    | nil => exact ha
    | cons i l _ =>
      rw [List.foldr_cons, wOperator, map_sub, map_mul, map_mul, counit_x, zero_mul, mul_zero,
        sub_zero]
  exact ⟨by rw [eZero, map_mul, hw _ _ (counit_x ..), zero_mul],
    by rw [fZero, map_mul, hw _ _ (counit_x ..), mul_zero], counit_kMonomial C q _⟩

section TrivialRep

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] (ε : A →ₐ[k] k)

/-- Property. An element acts on the trivial representation as the scalar that the counit gives. -/
theorem trivialRep_apply (a : A) (x : k) : trivialRep ε a x = ε a * x :=
  rfl

/-- Property. The trivial representation is the unit: for every representation `ρ` of a bialgebra on
a module `V`, the module `k ⊗ V` is `V` as a representation. -/
theorem lid_trivialRep {k A V : Type*} [CommRing k] [Ring A] [Bialgebra k A] [AddCommGroup V]
    [Module k V] (ρ : A →ₐ[k] Module.End k V) (a : A) (t : k ⊗[k] V) :
    TensorProduct.lid k V (TensorProduct.homTensorHomMap (RingHom.id k) k V k V (TensorProduct.map
      (trivialRep (Bialgebra.counitAlgHom k A)).toLinearMap ρ.toLinearMap (Coalgebra.comul a)) t) =
        ρ a (TensorProduct.lid k V t) := by
  have h (u : A ⊗[k] A) : TensorProduct.lid k V (TensorProduct.homTensorHomMap (RingHom.id k) k V
      k V (TensorProduct.map (trivialRep (Bialgebra.counitAlgHom k A)).toLinearMap ρ.toLinearMap u)
      t) = ρ (TensorProduct.lid k A (Coalgebra.counit.rTensor A u)) (TensorProduct.lid k V t) := by
    induction u with
    | zero => simp
    | add u v hu hv => simp_all
    | tmul b c =>
      induction t with
      | zero => simp
      | add s t hs ht => simp_all
      | tmul x v => simp [trivialRep_apply, mul_smul, smul_comm x]
  rw [h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- Agreement. For a group algebra this is the trivial representation of the group. -/
theorem trivialRep_counitAlgHom (k G : Type*) [CommSemiring k] [Group G] :
    trivialRep (Bialgebra.counitAlgHom k (MonoidAlgebra k G)) =
      (Representation.trivial k G k).asAlgebraHom :=
  MonoidAlgebra.algHom_ext (fun g => LinearMap.ext fun v => by simp [trivialRep_apply])
    (Subsingleton.elim _ _)

/-- Example. On the trivial representation of `U_q(sl₂)` the generators `E` and `F` act as zero and
`K` as the identity. -/
theorem trivialRep_quantumSlTwo {k : Type*} [Field k] (q : kˣ) (v : k) :
    trivialRep (QuantumSlTwo.counitAlgHom q) (.E q) v = 0 ∧
      trivialRep (QuantumSlTwo.counitAlgHom q) (.F q) v = 0 ∧
        trivialRep (QuantumSlTwo.counitAlgHom q) (.K q) v = v := by
  simp [trivialRep_apply]

end TrivialRep

/-- Example. The trivial representation of a quantum affine algebra is the trivial module of the
library. -/
theorem exists_isTrivialModule :
    ∃ V : TypeOneModule C q, IsTrivialModule C q V ∧ ∃ e : ℂ ≃ₗ[ℂ] V, ∀ z w,
      e (trivialRep (counit C q) z w) = z • e w := by
  have hmul : ∀ (z : QuantumAffine C q) (v : RepModule (trivialRep (counit C q))),
      z • v = counit C q z • v := fun z v => rfl
  refine ⟨{ carrier := RepModule (trivialRep (counit C q))
            finite := inferInstanceAs (Module.Finite ℂ ℂ)
            typeOne := ⟨fun v => ?_, ?_⟩ }, ⟨?_, ?_⟩, RepModule.of _, fun z w => rfl⟩
  · rw [hmul, counit_cHalf, one_smul]
  · refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 fun i => ?_
    rw [hmul, counit_k, Pi.zero_apply, zpow_zero, Units.val_one]
  · exact Module.finrank_self ℂ
  · intro v i
    refine ⟨?_, fun s r => ?_⟩
    · exact (hmul _ _).trans (by rw [counit_k, one_smul])
    · exact (hmul _ _).trans (by rw [counit_x, zero_smul])

end Published3.QuantumAffine.AffineCounitSanity
