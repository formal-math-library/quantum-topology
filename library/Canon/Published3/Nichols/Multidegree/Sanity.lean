/-
Tests for the multidegrees of an algebra with generators.
-/
import Canon.Lemmas.Links3.Nichols.Weight
import Canon.Published3.Nichols.Algebra
import Canon.Published3.Nichols.Multidegree

/-!
# Tests for multidegrees

* The generator `x i` has the degree `α i`, and degrees add up under products.
* In the free algebra the parts are the weight spaces.
* The Nichols algebra of a diagonal braiding is the direct sum of its parts.
-/

namespace Published3.Nichols.MultidegreeSanity

open FreeAlgebra

section Generators

variable (k : Type*) {I A : Type*} [CommRing k] [Ring A] [Algebra k A] (x : I → A)

/-- The generator `x i` has the degree `α i`. -/
theorem gen_mem (i : I) : x i ∈ multidegreePart k x (Finsupp.single i 1) :=
  Submodule.subset_span ⟨[i], by simp, by simp⟩

/-- Degrees add up under products. -/
theorem mul_mem {μ ν : I →₀ ℤ} {a b : A} (ha : a ∈ multidegreePart k x μ)
    (hb : b ∈ multidegreePart k x ν) : a * b ∈ multidegreePart k x (μ + ν) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [multidegreePart, multidegreePart, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, rfl, rfl⟩, _, ⟨v, rfl, rfl⟩, rfl⟩
  exact ⟨u ++ v, by simp, by simp⟩

/-- In the free algebra these are the weight spaces. -/
theorem multidegreePart_ι [DecidableEq I] (ν : I →₀ ℤ) :
    multidegreePart k (ι k) ν = weightSpace k I ν :=
  rfl

/-- An algebra map carries the parts onto the parts for the images of the generators. -/
theorem map_multidegreePart {B : Type*} [Ring B] [Algebra k B] (f : A →ₐ[k] B) (ν : I →₀ ℤ) :
    (multidegreePart k x ν).map f.toLinearMap = multidegreePart k (fun i => f (x i)) ν := by
  rw [multidegreePart, Submodule.map_span, multidegreePart]
  congr 1
  ext b
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by simp [map_list_prod, Function.comp_def]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, by simp [map_list_prod, Function.comp_def]⟩

end Generators

section Nichols

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)

/-- The Nichols algebra of a diagonal braiding is the direct sum of its parts: it is graded by the
free abelian group on the `α i`. -/
theorem isInternal_multidegreePart : DirectSum.IsInternal
    (multidegreePart k fun i => (Ideal.Quotient.mkₐ k (nicholsIdeal q) (ι k i) : NicholsAlgebra q)) := by
  have hp (ν : I →₀ ℤ) := map_multidegreePart k (ι k) (Ideal.Quotient.mkₐ k (nicholsIdeal q)) ν
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hs μ hμ
    choose! a ha hav using fun ν (hν : ν ∈ s) => (hp ν).symm ▸ hv ν hν
    have h0 : ∑ ν ∈ s, a ν ∈ nicholsIdeal q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hs]
      exact Finset.sum_congr rfl hav
    rw [← hav μ hμ]
    refine Ideal.Quotient.eq_zero_iff_mem.2 fun w => ?_
    by_cases hw : (w.map fun i => Finsupp.single i 1).sum = μ
    · have h := h0 w
      rwa [map_sum, map_sum, Finset.sum_eq_single_of_mem μ hμ fun ν hν hνμ =>
        algebraMapInv_wordDerivation_of_ne q (ha ν hν) fun h => hνμ (h.symm.trans hw)] at h
    · exact algebraMapInv_wordDerivation_of_ne q (ha μ hμ) hw
  · have h : (Ideal.Quotient.mkₐ k (nicholsIdeal q)).toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective k _)
    rw [← h, ← Submodule.map_top,
      ← (DirectSum.Decomposition.isInternal (weightSpace k I)).submodule_iSup_eq_top,
      Submodule.map_iSup]
    exact iSup_congr fun ν => (hp ν).symm

end Nichols

end Published3.Nichols.MultidegreeSanity
