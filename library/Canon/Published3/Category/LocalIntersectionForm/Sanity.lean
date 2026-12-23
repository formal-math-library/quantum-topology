/-
Tests for the local intersection form.
-/
import Canon.Published3.Category.LocalIntersectionForm
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests: the local intersection form

* The inclusion and the projection of a summand `B` pair to the identity, and `B` is a summand of
  `X` exactly if the identity is a value of the form.
* If the endomorphisms of `B` are the scalars, the rank of the form is the number of summands `B` in
  `X`.
* At `X = B` no map but zero pairs to zero with all maps.
* The cyclic group of order two is no summand of that of order four, and the form is zero.
-/

namespace Published3.localIntersectionForm.Sanity

open CategoryTheory

section

variable {k : Type*} [CommRing k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

theorem retract {B X : C} (r : Retract B X) : localIntersectionForm k B X r.i r.r = 𝟙 B :=
  r.retract

theorem nonempty_retract_iff {B X : C} :
    Nonempty (Retract B X) ↔ ∃ f g, localIntersectionForm k B X f g = 𝟙 B :=
  ⟨fun ⟨r⟩ => ⟨r.i, r.r, r.retract⟩, fun ⟨f, g, h⟩ => ⟨⟨f, g, h⟩⟩⟩

theorem ker_self (B : C) : LinearMap.ker (localIntersectionForm k B B) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun f h =>
    (Category.comp_id f).symm.trans (LinearMap.congr_fun h (𝟙 B))

end

/-- The rank of the form is the number of summands `B`: if `X` is the sum of `n` copies of `B`, with
inclusions `i a` and projections `p a`, and of a rest through which no nonzero endomorphism of `B`
factors, then the maps modulo the kernel have dimension `n`. -/
theorem finrank_quotient {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] {B X : C} (hB : Function.Bijective fun c : k => c • 𝟙 B) {n : ℕ}
    (i : Fin n → (B ⟶ X)) (p : Fin n → (X ⟶ B)) (hi : ∀ a b, i a ≫ p b = if a = b then 𝟙 B else 0)
    (hrest : ∀ (f : B ⟶ X) (g : X ⟶ B), f ≫ (𝟙 X - ∑ a, p a ≫ i a) ≫ g = 0) :
    Module.finrank k ((B ⟶ X) ⧸ LinearMap.ker (localIntersectionForm k B X)) = n := by
  let e : k ≃ₗ[k] (B ⟶ B) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 B)) hB
  let Φ : (B ⟶ X) →ₗ[k] (Fin n → k) :=
    LinearMap.pi fun a => e.symm.toLinearMap ∘ₗ (Linear.comp B X B).flip (p a)
  have hΦ : ∀ f a, e (Φ f a) = f ≫ p a := fun f a => e.apply_symm_apply _
  have hker : LinearMap.ker Φ = LinearMap.ker (localIntersectionForm k B X) := by
    ext f
    constructor
    · intro h
      refine LinearMap.ext fun g => ?_
      change f ≫ g = 0
      have h₁ : ∀ a, f ≫ p a = 0 := fun a => by rw [← hΦ, LinearMap.mem_ker.1 h]; exact map_zero e
      have h₂ := hrest f g
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, sub_eq_zero] at h₂
      rw [h₂, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Category.assoc, ← Category.assoc, h₁, Limits.zero_comp]
    · exact fun h => funext fun a => e.injective
        ((hΦ f a).trans ((LinearMap.congr_fun h (p a)).trans (map_zero e).symm))
  have hsurj : Function.Surjective Φ := fun v => by
    refine ⟨∑ a, v a • i a, funext fun b => e.injective ?_⟩
    rw [hΦ, Preadditive.sum_comp, Finset.sum_eq_single b]
    · rw [Linear.smul_comp, hi, if_pos rfl]
      rfl
    · intro a _ h
      rw [Linear.smul_comp, hi, if_neg h, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hker, (Φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fin_fun]

/-- The group of order two is not a summand of the cyclic group of order four. -/
theorem eq_zero_zmod :
    localIntersectionForm ℤ (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 4)) = 0 := by
  refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h₁ : ∀ x : ZMod 2, (2 : ℤ) • x = 0 := by decide
  have h₂ : ∀ y : ZMod 4, (2 : ℤ) • y = 0 → ∃ z : ZMod 4, (2 : ℤ) • z = y := by decide
  obtain ⟨z, hz⟩ := h₂ (f.hom x) (by rw [← map_smul, h₁ x, map_zero])
  show g.hom (f.hom x) = 0
  rw [← hz, map_smul]
  exact h₁ _

end Published3.localIntersectionForm.Sanity
