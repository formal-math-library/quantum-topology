import Canon.Skein.Hecke.Limit
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory YoungDiagram Homfly Homfly.LabelledFramedPoints HeckeAlgebra
open scoped Manifold

universe u v w

namespace LimitSanity

section Trace

variable {k : Type*} [Field k] {x : kˣ} {N K : ℕ} (C : CompletedHeckeCategory x N K)
  (T : ∀ ℓ, MarkovTrace x N ℓ) (h : box ∈ admissible N K)

/-- `tr_{N,K}(1) = 1` when `tr_n^{N,K}(Id) ≠ 0`. -/
theorem normalizedTrace_one (n : ℕ)
    (hT : (T (boxes n h).expand).toFun (HeckeCategory.id x N _) ≠ 0) :
    C.normalizedTrace T h n 1 = 1 := by
  rw [CompletedHeckeCategory.normalizedTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    C.heckeRep_one, smul_eq_mul, inv_mul_cancel₀ hT]

/-- `tr_n^{N,K}(a) = tr_n^{N,K}(Id) · tr_{N,K}(a)` when `tr_n^{N,K}(Id) ≠ 0`. -/
theorem trace_eq_mul_normalizedTrace (n : ℕ)
    (hT : (T (boxes n h).expand).toFun (HeckeCategory.id x N _) ≠ 0) (a : SlNParam x N n) :
    (T (boxes n h).expand).toFun (C.heckeRep n h a) =
      (T (boxes n h).expand).toFun (HeckeCategory.id x N _) * C.normalizedTrace T h n a := by
  rw [CompletedHeckeCategory.normalizedTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, mul_inv_cancel_left₀ hT]

/-- Degenerate case: `tr_{N,K} = 0` when `tr_n^{N,K}(Id) = 0`. -/
theorem normalizedTrace_eq_zero (n : ℕ)
    (hT : (T (boxes n h).expand).toFun (HeckeCategory.id x N _) = 0) :
    C.normalizedTrace T h n = 0 := by
  rw [CompletedHeckeCategory.normalizedTrace, hT, inv_zero, zero_smul]

end Trace

section Nets

variable {C : Type v} {S S' : LabeledSurface.{u} C} {g g' : ℕ}

/-- `H₁(Σ_{g,1}; ℤ)` has rank `2g`. -/
theorem finrank_homology_one (hS : S.IsGenusWithOneHole g) :
    Module.finrank ℤ (AlgebraicTopology.integralSingularHomology 1 S) = 2 * g := by
  obtain ⟨e⟩ := hS.2.2
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The genus of `Σ_{g,1}` is determined by the surface. -/
theorem genus_unique (h₁ : S.IsGenusWithOneHole g) (h₂ : S.IsGenusWithOneHole g') : g = g' := by
  have := (finrank_homology_one h₁).symm.trans (finrank_homology_one h₂)
  omega

/-- `Σ_{g,1}` has exactly one boundary circle. -/
theorem boundary_unique (hS : S.IsGenusWithOneHole g) :
    Nonempty (Unique (ConnectedComponents ((𝓡∂ 2).boundary S))) := by
  obtain ⟨_, ⟨a⟩⟩ := Nat.card_eq_one_iff_unique.1 hS.2.1
  exact ⟨⟨⟨a⟩, fun b => Subsingleton.elim b a⟩⟩

/-- Degenerate case: an empty surface, or one with empty boundary, is not `Σ_{g,1}`. -/
theorem not_isGenusWithOneHole (hS : IsEmpty S ∨ IsEmpty ((𝓡∂ 2).boundary S)) :
    ¬ S.IsGenusWithOneHole g := by
  rintro ⟨hc, hb, -⟩
  rcases hS with hS | hS
  · exact not_isEmpty_of_nonempty S hS
  · obtain ⟨⟨c⟩, -⟩ := Nat.card_pos_iff.mp (hb ▸ Nat.one_pos)
    obtain ⟨p, -⟩ := ConnectedComponents.surjective_coe c
    exact hS.elim p

end Nets

end LimitSanity
