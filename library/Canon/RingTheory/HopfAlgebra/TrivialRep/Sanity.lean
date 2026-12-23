import Canon.RingTheory.HopfAlgebra.TrivialRep
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Data.ZMod.Basic

namespace Bialgebra

universe u v w

section

variable (k : Type u) (G : Type v) [CommSemiring k] [Semiring G] [Bialgebra k G]

/-- Each element acts on the one-dimensional space `k` as multiplication by its counit. -/
theorem trivialRep_apply (ξ : G) : trivialRep k G ξ = Coalgebra.counit ξ :=
  rfl

/-- As an action on `k`: the endomorphism `c ↦ ε(ξ) c`. -/
theorem lmul_trivialRep_apply (ξ : G) (c : k) :
    Algebra.lmul k k (trivialRep k G ξ) c = Coalgebra.counit ξ * c :=
  rfl

/-- The trivial representation is the action on the unit object of the library's representation
category of a bialgebra. -/
theorem unitRep_apply (ξ : G) (c : k) : unitRep k G ξ c = trivialRep k G ξ * c := by
  simp [unitRep, trivialRep, Algebra.ofId_apply, mul_comm]

/-- Left unit: for a representation `τ` on `V`, the tensor product `(ε ⊗ τ)(Δ ξ)`, an element
of `k ⊗ End V`, is `τ ξ` once `k ⊗ End V` is identified with `End V`. -/
theorem lid_map_trivialRep_comul {V : Type w} [AddCommMonoid V] [Module k V]
    (τ : G →ₐ[k] Module.End k V) (ξ : G) :
    _root_.TensorProduct.lid k (Module.End k V)
      (_root_.TensorProduct.map (trivialRep k G).toLinearMap τ.toLinearMap (Coalgebra.comul ξ)) =
      τ ξ := by
  have h : _root_.TensorProduct.map (trivialRep k G).toLinearMap τ.toLinearMap =
      _root_.TensorProduct.map LinearMap.id τ.toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := G)).rTensor G := by
    ext x y
    simp [trivialRep]
  rw [h, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

/-- Right unit: `(τ ⊗ ε)(Δ ξ)` is `τ ξ` once `End V ⊗ k` is identified with `End V`. -/
theorem rid_map_trivialRep_comul {V : Type w} [AddCommMonoid V] [Module k V]
    (τ : G →ₐ[k] Module.End k V) (ξ : G) :
    _root_.TensorProduct.rid k (Module.End k V)
      (_root_.TensorProduct.map τ.toLinearMap (trivialRep k G).toLinearMap (Coalgebra.comul ξ)) =
      τ ξ := by
  have h : _root_.TensorProduct.map τ.toLinearMap (trivialRep k G).toLinearMap =
      _root_.TensorProduct.map τ.toLinearMap LinearMap.id ∘ₗ
        (Coalgebra.counit (R := k) (A := G)).lTensor G := by
    ext x y
    simp [trivialRep]
  rw [h, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

/-- The trivial representation of the ground ring, a Hopf algebra over itself, is the
identity. -/
theorem trivialRep_self (c : k) : trivialRep k k c = c :=
  rfl

end

section

variable (k : Type u) [Field k] (G : Type v) [Ring G] [HopfAlgebra k G]

/-- For a Hopf algebra over a field, the source's setting: the trivial representation does not
see the antipode, `ε (S ξ) = ε ξ`. -/
theorem trivialRep_antipode (ξ : G) :
    trivialRep k G (HopfAlgebra.antipode k ξ) = trivialRep k G ξ :=
  HopfAlgebra.counit_antipode ξ

end

section

variable (k : Type u) [CommSemiring k] (Γ : Type v) [Group Γ]

/-- In the trivial representation of a group algebra, every group element acts as the
identity. -/
theorem trivialRep_monoidAlgebra_of (g : Γ) :
    trivialRep k (MonoidAlgebra k Γ) (MonoidAlgebra.of k Γ g) = 1 := by
  simp [trivialRep]

/-- On the group algebra, the trivial representation sends a linear combination of group
elements to the sum of its coefficients. -/
theorem trivialRep_monoidAlgebra_sum {ι : Type w} (s : Finset ι) (c : ι → k) (g : ι → Γ) :
    trivialRep k (MonoidAlgebra k Γ) (∑ i ∈ s, c i • MonoidAlgebra.of k Γ (g i)) =
      ∑ i ∈ s, c i := by
  simp only [map_sum, map_smul, trivialRep_monoidAlgebra_of, smul_eq_mul, mul_one]

/-- So the difference of two group elements acts as zero. -/
theorem trivialRep_monoidAlgebra_of_sub_of (k' : Type u) [CommRing k'] (g h : Γ) :
    trivialRep k' (MonoidAlgebra k' Γ) (MonoidAlgebra.of k' Γ g - MonoidAlgebra.of k' Γ h) =
      0 := by
  rw [map_sub, trivialRep_monoidAlgebra_of, trivialRep_monoidAlgebra_of, sub_self]

end

/-- The trivial representation is not the only representation on a one-dimensional space: on
the rational group algebra of the group of order two, the sign character sends the generator to
`-1`, while the trivial representation sends it to `1`. -/
theorem exists_algHom_ne_trivialRep :
    ∃ χ : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] ℚ,
      χ (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1)) = -1 ∧
        trivialRep ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
          (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1)) = 1 := by
  have hmul : ∀ a b : Multiplicative (ZMod 2),
      (if Multiplicative.toAdd (a * b) = 0 then (1 : ℤ) else -1) =
        (if Multiplicative.toAdd a = 0 then 1 else -1) *
          (if Multiplicative.toAdd b = 0 then 1 else -1) := by
    decide
  refine ⟨MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2))
    ⟨⟨fun g => ((if Multiplicative.toAdd g = 0 then (1 : ℤ) else -1 : ℤ) : ℚ), by simp⟩,
      fun a b => by
        change ((_ : ℤ) : ℚ) = ((_ : ℤ) : ℚ) * ((_ : ℤ) : ℚ)
        rw [hmul, Int.cast_mul]⟩, ?_, ?_⟩
  · simp
  · exact trivialRep_monoidAlgebra_of ℚ _ _

end Bialgebra
