/-
The morphisms out of a simple object of a C*-category as an inner product space.
-/
import Canon.Lemmas.Links3.TensorCat.HomInner
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.Unitary.CStarTensor
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Spaces of morphisms as Hilbert spaces

The morphisms from a simple object of a C*-category to another object are an inner product space.

## Main definition

* `Published3.homCore`: its inner product, with the laws.
-/

open CategoryTheory TensorCat DaggerCategory

namespace Published3

/-- The morphisms from a simple object `S` of a C*-category to an object `X` are an
**inner product space**: the inner product of `f` and `g` is the number `f† ∘ g`.

See more: standard textbooks
Convention: `S` is simple in the sense that each endomorphism of `S` is `c • 𝟙 S` for exactly one number `c`; the norm is that of the C*-category, for which the space is complete. -/
@[reducible] noncomputable def homCore {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [IsCStarCategory C] {S : C}
    (hS : Function.Bijective (algebraMap ℂ (End S))) (X : C) :
    InnerProductSpace.Core ℂ (S ⟶ X) where
  inner := homInner hS
  conj_inner_symm f g := by
    refine (homInner_eq_iff.2 ?_).symm
    rw [← dagger_id S, ← dagger_smul, ← comp_dagger_eq, dagger_comp, dagger_dagger]
  re_inner_nonneg f := by
    obtain ⟨g, hg⟩ := IsCStarCategory.cstarPositive (C := C) f
    obtain ⟨c, rfl⟩ := hS.2 g
    have h : homInner hS f f = c * starRingEnd ℂ c := homInner_eq_iff.2 <| by
      rw [hg]
      change (c • 𝟙 S) ≫ dagger (c • 𝟙 S) = _
      rw [dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [h, Complex.mul_conj]
    exact Complex.normSq_nonneg c
  add_left f g h := homInner_eq_iff.2 <| by
    rw [map_add, Preadditive.comp_add, add_smul, ← comp_dagger_eq, ← comp_dagger_eq]
  smul_left f g c := homInner_eq_iff.2 <| by
    rw [dagger_smul, Linear.comp_smul, mul_smul, ← comp_dagger_eq]
  definite f hf := by
    obtain ⟨N, hN, -, -, hsq⟩ := IsCStarCategory.exists_cstarNorm (C := C)
    refine hN S X f (pow_eq_zero_iff two_ne_zero |>.1 ((hsq S X f).symm.trans ?_))
    rw [homInner_eq_iff.1 (show homInner hS f f = 0 from hf), zero_smul, map_zero]

end Published3
