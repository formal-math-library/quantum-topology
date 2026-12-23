import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic

open CategoryTheory MonoidalCategory

namespace AlmostAdjointsWidening

/-- The ideal `m = (2)` of `ℤ`.
See more: scholze-torsion-locally-symmetric, p. 13, prose.

Catalogue: nt-con-almostification-adjoints-m-m. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span {2}

/-- The dropped assumption fails at this instance: `(2)·(2) ≠ (2)` in `ℤ`, whereas the source's
ideal `𝔪_K` satisfies `𝔪_K² = 𝔪_K`.
See more: scholze-torsion-locally-symmetric, p. 13, prose.
Catalogue: nt-con-almostification-adjoints-m-m. -/
theorem twoIdeal_mul_self_ne : twoIdeal * twoIdeal ≠ twoIdeal := by
  intro h
  have h2 : (2 : ℤ) ∈ twoIdeal * twoIdeal := by
    rw [h]
    exact Ideal.mem_span_singleton_self 2
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at h2
  omega

/-- `N = ℤ/2` is almost zero for `m = (2)`: every `a ∈ m` kills it.
See more: scholze-torsion-locally-symmetric, p. 13, prose.
Catalogue: nt-con-almostification-adjoints-m-m. -/
theorem twoIdeal_smul_zmod_two (a : ℤ) (ha : a ∈ twoIdeal) (x : ZMod 2) : a • x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
  have hx : x + x = 0 := by revert x; decide
  rw [mul_comm, mul_smul, two_smul, hx, smul_zero]

/-- The map `m = (2) → ℤ/2`, `2k ↦ k mod 2`: a nonzero element of `Hom_ℤ(m, ℤ/2)`.
See more: scholze-torsion-locally-symmetric, p. 13, prose.

Catalogue: nt-con-almostification-adjoints-m-m. -/
noncomputable def half : ModuleCat.of ℤ twoIdeal ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ 2 two_ne_zero).symm.toLinearMap)

/-- `half` sends the generator `2` to `1`.
See more: scholze-torsion-locally-symmetric, p. 13, prose.

Catalogue: nt-con-almostification-adjoints-m-m. -/
theorem half_two : half.hom ⟨2, Ideal.mem_span_singleton_self 2⟩ = 1 := by
  have h : (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ 2 two_ne_zero).symm
      ⟨2, Ideal.mem_span_singleton_self 2⟩ = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (LinearEquiv.toSpanNonzeroSingleton_one ℤ ℤ 2 _).symm
  simp [half, h]

/-- `M_*` at the non-idempotent ideal: `(almostStar (2)).obj (ℤ/2) = Hom_ℤ((2), ℤ/2)` is nonzero
although `(2)` kills `ℤ/2`; for an idempotent `m` it would be `0`.
See more: scholze-torsion-locally-symmetric, p. 13, prose.
Catalogue: nt-con-almostification-adjoints-m-m. -/
theorem almostStar_twoIdeal_nontrivial :
    Nontrivial ((ModuleCat.almostStar twoIdeal).obj (ModuleCat.of ℤ (ZMod 2))) := by
  refine ⟨⟨half, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun k : ModuleCat.of ℤ twoIdeal ⟶ ModuleCat.of ℤ (ZMod 2) =>
    k.hom ⟨2, Ideal.mem_span_singleton_self 2⟩) h
  have h2 : half.hom ⟨2, Ideal.mem_span_singleton_self 2⟩ = 0 := h1
  rw [half_two] at h2
  exact one_ne_zero h2

/-- Evaluation `m × Hom_ℤ(m, ℤ/2) → ℤ/2`, `(a, f) ↦ f(a)`, as a bilinear map.
See more: scholze-torsion-locally-symmetric, p. 13, prose.

Catalogue: nt-con-almostification-adjoints-m-m. -/
noncomputable def evalMap : twoIdeal →ₗ[ℤ]
    (ModuleCat.almostStar twoIdeal).obj (ModuleCat.of ℤ (ZMod 2)) →ₗ[ℤ] ZMod 2 :=
  LinearMap.mk₂ ℤ
    (fun a (f : ModuleCat.of ℤ twoIdeal ⟶ ModuleCat.of ℤ (ZMod 2)) => f.hom a)
    (fun a b f => map_add f.hom a b)
    (fun c a f => map_smul f.hom c a)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- `M_!` at the non-idempotent ideal: `(almostShriek (2)).obj (ℤ/2) = (2) ⊗ Hom_ℤ((2), ℤ/2)`
is nonzero (`2 ⊗ half` evaluates to `1`) although `(2)` kills `ℤ/2`; for an idempotent `m` it would
be `0`, as `M_*` would be (not proved here).
See more: scholze-torsion-locally-symmetric, p. 13, prose.
Catalogue: nt-con-almostification-adjoints-m-m. -/
theorem almostShriek_twoIdeal_nontrivial :
    Nontrivial ((ModuleCat.almostShriek twoIdeal).obj (ModuleCat.of ℤ (ZMod 2))) := by
  change Nontrivial (TensorProduct ℤ twoIdeal
    ((ModuleCat.almostStar twoIdeal).obj (ModuleCat.of ℤ (ZMod 2))))
  refine ⟨⟨(⟨2, Ideal.mem_span_singleton_self 2⟩ : twoIdeal) ⊗ₜ
    (half : (ModuleCat.almostStar twoIdeal).obj (ModuleCat.of ℤ (ZMod 2))), 0, fun h => ?_⟩⟩
  have h1 := congrArg (TensorProduct.lift evalMap) h
  erw [TensorProduct.lift.tmul, map_zero] at h1
  change half.hom ⟨2, Ideal.mem_span_singleton_self 2⟩ = 0 at h1
  rw [half_two] at h1
  exact one_ne_zero h1

end AlmostAdjointsWidening
