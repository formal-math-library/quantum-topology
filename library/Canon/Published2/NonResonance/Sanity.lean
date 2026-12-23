import Canon.Lemmas.Links2.Algebra.CommutatorEigenvalue
import Canon.Published2.NonResonance
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Instances.Int

/-!
# Tests for non-resonant equations

Relative to all operators on a space of finite dimension an equation is non-resonant exactly when no
two eigenvalues of its coefficient differ by a nonzero integer; relative to a commutative algebra it
always is. Diagonal matrices and a nilpotent matrix are examples. The numbers `ħ` for which `ħ A` is
non-resonant form an open set with a countable complement.
-/

namespace Published2.NonResonance.Sanity

open Module

section Operators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Relative to the algebra of all operators on a space of finite dimension the equation is
non-resonant exactly when the eigenvalues of its coefficient do not differ by nonzero integers. -/
theorem isNonResonant_iff (A : Module.End ℂ V) :
    IsNonResonant A ↔
      ∀ a b : ℂ, A.HasEigenvalue a → A.HasEigenvalue b → ∀ n : ℤ, a - b = n → n = 0 := by
  simp only [IsNonResonant, hasEigenvalue_commutator_iff]
  exact ⟨fun h a b ha hb n hn => h n ⟨a, b, ha, hb, hn⟩,
    fun h n ⟨a, b, ha, hb, hn⟩ => h a b ha hb n hn⟩

end Operators

section Algebra

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- An equation with commuting coefficients is non-resonant relative to the algebra that they
generate. -/
theorem isNonResonant_of_commute (A : 𝒜) (h : ∀ B : 𝒜, A * B = B * A) : IsNonResonant A := by
  intro n hn
  obtain ⟨X, hX⟩ := hn.exists_hasEigenvector
  have h1 := hX.apply_eq_smul
  rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h, sub_self,
    eq_comm, smul_eq_zero] at h1
  exact_mod_cast h1.resolve_right hX.2

/-- A multiple `ħ A` is non-resonant exactly when no eigenvalue of the commutator with `A` becomes a
nonzero integer when it is multiplied by `ħ`. -/
theorem isNonResonant_smul_iff (A : 𝒜) (ħ : ℂ) :
    IsNonResonant (ħ • A) ↔ ∀ c : ℂ,
      Module.End.HasEigenvalue (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A) c →
        ∀ n : ℤ, ħ * c = n → n = 0 := by
  have hs : LinearMap.mulLeft ℂ (ħ • A) - LinearMap.mulRight ℂ (ħ • A) =
      ħ • (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A) := by
    ext B
    simp [smul_sub]
  change (∀ n : ℤ, _) ↔ _
  rw [hs]
  generalize LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A = f
  constructor
  · intro h c hc n hn
    obtain ⟨X, hX⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hc
    refine h n (Module.End.hasEigenvalue_of_hasEigenvector (x := X)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hX.2⟩)
    rw [LinearMap.smul_apply, hX.apply_eq_smul, smul_smul, hn]
  · intro h n hn
    obtain ⟨X, hX⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hn
    have h1 := hX.apply_eq_smul
    rw [LinearMap.smul_apply] at h1
    rcases eq_or_ne ħ 0 with rfl | hħ
    · rw [zero_smul, eq_comm, smul_eq_zero] at h1
      exact_mod_cast h1.resolve_right hX.2
    · refine h (ħ⁻¹ * n) (Module.End.hasEigenvalue_of_hasEigenvector (x := X)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, hX.2⟩) n (mul_inv_cancel_left₀ hħ _)
      rw [mul_smul, ← h1, inv_smul_smul₀ hħ]

/-- In an algebra of finite dimension all but countably many multiples of an element are
non-resonant, and the factors of these multiples form an open set. -/
theorem isOpen_setOf_isNonResonant_smul [FiniteDimensional ℂ 𝒜] (A : 𝒜) :
    IsOpen {ħ : ℂ | IsNonResonant (ħ • A)} ∧ {ħ : ℂ | IsNonResonant (ħ • A)}ᶜ.Countable := by
  have hf := Module.End.finite_hasEigenvalue (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A)
  have h : {ħ : ℂ | IsNonResonant (ħ • A)} = ⋂ c ∈ {c | Module.End.HasEigenvalue
      (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A) c},
      {ħ : ℂ | ħ * c ∉ ((↑) : ℤ → ℂ) '' {0}ᶜ} := by
    ext ħ
    simp only [isNonResonant_smul_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_exists, not_and]
    exact ⟨fun H c hc n hn he => hn (H c hc n he.symm),
      fun H c hc n hn => by_contra fun h0 => H c hc n h0 hn.symm⟩
  constructor
  · rw [h]
    refine hf.isOpen_biInter fun p _ => ?_
    have hc : IsClosed (((↑) : ℤ → ℂ) '' {0}ᶜ) :=
      (Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real).isClosedMap _
        (isClosed_discrete _)
    exact hc.isOpen_compl.preimage (continuous_id.mul continuous_const)
  · rw [h]
    simp only [Set.compl_iInter]
    refine hf.countable.biUnion fun c _ =>
      (Set.countable_range fun n : ℤ => (n : ℂ) / c).mono fun ħ hħ => ?_
    obtain ⟨n, hn, h'⟩ := not_not.1 hħ
    have hc : c ≠ 0 := fun h0 => hn (by rw [h0, mul_zero] at h'; exact_mod_cast h')
    exact ⟨n, (div_eq_iff hc).2 h'⟩

end Algebra

/-- A diagonal matrix with the entries `0` and `c` is non-resonant unless `c` is a nonzero integer.
So the entries `0` and `1 / 2` are allowed, while `0` and `1` are not. -/
theorem isNonResonant_diagonal_iff (c : ℂ) :
    IsNonResonant (Matrix.toLin' (Matrix.diagonal ![0, c])) ↔ ∀ n : ℤ, c = n → n = 0 := by
  simp only [isNonResonant_iff, hasEigenvalue_toLin'_diagonal_iff]
  constructor
  · intro h n hn
    exact h c 0 ⟨1, rfl⟩ ⟨0, rfl⟩ n (by rw [sub_zero, hn])
  · rintro h _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ n hn
    fin_cases i <;> fin_cases j <;> simp at hn
    · exact_mod_cast hn.symm
    · exact neg_eq_zero.1 (h (-n) (by rw [Int.cast_neg, ← hn, neg_neg]))
    · exact h n hn
    · exact_mod_cast hn.symm

/-- A nilpotent matrix and its multiples are non-resonant. -/
theorem isNonResonant_nilpotent (ħ : ℂ) :
    IsNonResonant (ħ • Matrix.toLin' !![(0 : ℂ), 1; 0, 0]) := by
  have h0 : ∀ a, Module.End.HasEigenvalue (Matrix.toLin' !![(0 : ℂ), 1; 0, 0]) a → a = 0 := by
    intro a ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have h := hv.apply_eq_smul
    by_contra h0
    refine hv.2 (funext fun i => ?_)
    have h1 := congrFun h 1
    have h2 := congrFun h 0
    simp [Matrix.mulVec, dotProduct, h0] at h1 h2
    fin_cases i <;> simp_all
  rw [isNonResonant_smul_iff]
  intro c hc n hn
  obtain ⟨a, b, ha, hb, rfl⟩ := (hasEigenvalue_commutator_iff _ _).1 hc
  rw [h0 a ha, h0 b hb, sub_zero, mul_zero] at hn
  exact_mod_cast hn.symm

end Published2.NonResonance.Sanity
