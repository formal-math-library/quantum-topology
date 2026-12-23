/-
Tests for the degree filtration of a quantum torus.
-/
import Canon.Published2.QuantumTorus.DegreeFiltration
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.FilteredAlgebra.Basic

/-!
# Tests for the degree filtration

An element belongs to a term of the filtration when its monomials do.  The terms are a filtration of
the ring in the sense of Mathlib, and they exhaust it.  In rank one they are given by the degree of
Laurent polynomials.
-/

namespace Published2.QuantumTorus.DegreeFiltrationSanity

open Skein

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)
  (ℓ : Λ →+ ℤ)

/-- Property. An element has degree at most `m` when all monomials that occur in it do. -/
theorem mem_degreeFiltration_iff {m : ℤ} {x : Skein.QuantumTorus R q ω} :
    x ∈ degreeFiltration q ω ℓ m ↔
      ∀ a, (Skein.QuantumTorus.basis q ω).repr x a ≠ 0 → ℓ a ≤ m := by
  have h : (Skein.QuantumTorus.e q ω : Λ → Skein.QuantumTorus R q ω) =
      Skein.QuantumTorus.basis q ω := funext fun a => (Skein.QuantumTorus.basis_apply a).symm
  rw [degreeFiltration, h, Module.Basis.mem_span_image]
  exact ⟨fun h a ha => h (Finsupp.mem_support_iff.2 ha),
    fun h a ha => h a (Finsupp.mem_support_iff.1 ha)⟩

/-- Value. A monomial `e a` has degree at most `m` exactly when `ℓ a ≤ m`. -/
theorem e_mem_degreeFiltration_iff [Nontrivial R] {m : ℤ} {a : Λ} :
    Skein.QuantumTorus.e q ω a ∈ degreeFiltration q ω ℓ m ↔ ℓ a ≤ m := by
  rw [mem_degreeFiltration_iff, ← Skein.QuantumTorus.basis_apply, Module.Basis.repr_self]
  refine ⟨fun h => h a (by simp), fun h b hb => ?_⟩
  rwa [← (Finsupp.single_apply_ne_zero.1 hb).1] at h

/-- Property. The terms are a filtration of the quantum torus, in the sense of Mathlib. -/
theorem isRingFiltration : IsRingFiltration (degreeFiltration q ω ℓ)
    fun m => degreeFiltration q ω ℓ (m - 1) :=
  have : SetLike.GradedMonoid (degreeFiltration q ω ℓ) :=
    { one_mem := Submodule.subset_span ⟨0, (map_zero ℓ).le, Skein.QuantumTorus.e_zero⟩
      mul_mem := fun i j x y hx hy => by
        have h := Submodule.mul_mem_mul hx hy
        rw [degreeFiltration, degreeFiltration, Submodule.span_mul_span] at h
        refine Submodule.span_le.2 ?_ h
        rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        change Skein.QuantumTorus.e q ω a * Skein.QuantumTorus.e q ω b ∈ _
        rw [Skein.QuantumTorus.e_mul_e]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨a + b, (map_add ℓ a b).le.trans (add_le_add ha hb), rfl⟩) }
  IsRingFiltration.mk_int _ fun _ _ h =>
    Submodule.span_mono (Set.image_mono fun _ ha => le_trans ha h)

/-- Property. Every element has a degree: the terms exhaust the quantum torus. -/
theorem exists_mem_degreeFiltration (x : Skein.QuantumTorus R q ω) :
    ∃ m, x ∈ degreeFiltration q ω ℓ m := by
  obtain ⟨m, hm⟩ := (((Skein.QuantumTorus.basis q ω).repr x).support.image ℓ).bddAbove
  exact ⟨m, (mem_degreeFiltration_iff q ω ℓ).2 fun a ha =>
    hm (Finset.mem_image_of_mem ℓ (Finsupp.mem_support_iff.2 ha))⟩

/-- Example. When all monomials have degree zero, every element does: the terms are everything from
the index zero on, and zero before. -/
theorem degreeFiltration_zero (m : ℤ) :
    degreeFiltration q ω 0 m = if 0 ≤ m then ⊤ else ⊥ := by
  split_ifs with h
  · simp [degreeFiltration, h, Skein.QuantumTorus.span_e]
  · simp [degreeFiltration, h]

/-- Example. In the quantum torus of `ℤ × ℤ`, with the total degree `p + r` of the monomial
`e (p, r)`, the product of `e (1, 0)` and `e (0, 1)` has degree two and not one. -/
theorem e_mul_e_mem_iff [Nontrivial R] (m : ℤ) :
    Skein.QuantumTorus.e q detForm (1, 0) * Skein.QuantumTorus.e q detForm (0, 1) ∈
        degreeFiltration q detForm (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) m ↔ 2 ≤ m := by
  rw [Skein.QuantumTorus.e_mul_e, ← Units.smul_def, Submodule.smul_mem_iff',
    e_mem_degreeFiltration_iff]
  norm_num

/-- Link. In rank one, where the quantum torus is the ring of Laurent polynomials, the terms of the
filtration are given by Mathlib's degree. -/
theorem mem_degreeFiltration_iff_degree_le {m : ℤ}
    {x : Skein.QuantumTorus R q (0 : ℤ →+ ℤ →+ ℤ)} :
    x ∈ degreeFiltration q 0 (AddMonoidHom.id ℤ) m ↔
      LaurentPolynomial.degree (Skein.QuantumTorus.equivAddMonoidAlgebra q ℤ x) ≤ m := by
  have h : ((Skein.QuantumTorus.basis q (0 : ℤ →+ ℤ →+ ℤ)).repr : _ →ₗ[R] _) =
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
        (Skein.QuantumTorus.equivAddMonoidAlgebra q ℤ).toLinearMap :=
    (Skein.QuantumTorus.basis q 0).ext fun a =>
      ((Skein.QuantumTorus.basis q 0).repr_self a).trans (congrArg AddMonoidAlgebra.coeff
        ((congrArg _ (Skein.QuantumTorus.basis_apply a)).trans
          (Skein.QuantumTorus.equivAddMonoidAlgebra_e a))).symm
  have hx : (Skein.QuantumTorus.basis q 0).repr x =
      (Skein.QuantumTorus.equivAddMonoidAlgebra q ℤ x).coeff := LinearMap.congr_fun h x
  rw [mem_degreeFiltration_iff, hx, LaurentPolynomial.degree, Finset.max_le_iff]
  simp

end Published2.QuantumTorus.DegreeFiltrationSanity
