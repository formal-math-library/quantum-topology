/-
Loops put together from pieces of two parametrised sets.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Loops made of pieces of two curves

A function on a set of times which is one map composed with a parameter on a subset and another
map composed with a parameter off it is injective when both parameters are and the two images do
not meet.  Its times in a set are then at most the parameters of either map in that set.  A
function on the unit interval with equal ends repeats to a periodic continuous map.

## Main results

* `NormalSurfaces.Conjugacy.injOn_of_params`, `NormalSurfaces.Conjugacy.encard_le_of_params`.
* `NormalSurfaces.Conjugacy.periodic_comp_fract`,
  `NormalSurfaces.Conjugacy.injective_mod_comp_fract`.
-/

open Set Function

namespace NormalSurfaces.Conjugacy

variable {X : Type*} {c d f : ℝ → X} {T S : Set ℝ} {P Q : ℝ → ℝ}

/-- A function made of two injective pieces with disjoint images is injective. -/
theorem injOn_of_params (hS : ∀ t ∈ T ∩ S, f t = c (P t)) (hD : ∀ t ∈ T \ S, f t = d (Q t))
    (hP : InjOn P (T ∩ S)) (hQ : InjOn Q (T \ S)) (hc : InjOn c (P '' (T ∩ S)))
    (hd : InjOn d (Q '' (T \ S))) (hne : ∀ t ∈ T ∩ S, ∀ t' ∈ T \ S, c (P t) ≠ d (Q t')) :
    InjOn f T := by
  have h1 : InjOn f (T ∩ S) := fun t ht t' ht' e =>
    hP ht ht' <| hc ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ <| by
      rwa [hS t ht, hS t' ht'] at e
  have h2 : InjOn f (T \ S) := fun t ht t' ht' e =>
    hQ ht ht' <| hd ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ <| by
      rwa [hD t ht, hD t' ht'] at e
  rw [← inter_union_sdiff T S, injOn_union (disjoint_sdiff_inter.symm)]
  exact ⟨h1, h2, fun t ht t' ht' e => hne t ht t' ht' (by rwa [hS t ht, hD t' ht'] at e)⟩

/-- The times in a set are at most the parameters of the two pieces in it. -/
theorem encard_le_of_params (hS : ∀ t ∈ T ∩ S, f t = c (P t)) (hD : ∀ t ∈ T \ S, f t = d (Q t))
    (hP : InjOn P (T ∩ S)) (hQ : InjOn Q (T \ S)) {A : Set X} {I J : Set ℝ}
    (hI : ∀ t ∈ T ∩ S, c (P t) ∈ A → P t ∈ I) (hJ : ∀ t ∈ T \ S, d (Q t) ∈ A → Q t ∈ J) :
    (T ∩ f ⁻¹' A).encard ≤ (I ∩ c ⁻¹' A).encard + (J ∩ d ⁻¹' A).encard := by
  rw [← inter_union_sdiff (T ∩ f ⁻¹' A) S]
  refine (encard_union_le _ _).trans (add_le_add ?_ ?_)
  · refine encard_le_encard_of_injOn (f := P) ?_
      (hP.mono fun _ ht => show _ ∈ T ∩ S from ⟨ht.1.1, ht.2⟩)
    rintro t ⟨⟨htT, htA⟩, htS⟩
    have hA : c (P t) ∈ A := hS t ⟨htT, htS⟩ ▸ htA
    exact ⟨hI t ⟨htT, htS⟩ hA, hA⟩
  · refine encard_le_encard_of_injOn (f := Q) ?_
      (hQ.mono fun _ ht => show _ ∈ T \ S from ⟨ht.1.1, ht.2⟩)
    rintro t ⟨⟨htT, htA⟩, htS⟩
    have hA : d (Q t) ∈ A := hD t ⟨htT, htS⟩ ▸ htA
    exact ⟨hJ t ⟨htT, htS⟩ hA, hA⟩

/-- The periodic repetition has period one. -/
theorem periodic_comp_fract (f : ℝ → X) : Periodic (f ∘ Int.fract) 1 := fun t => by simp

/-- The periodic repetition of a function injective on a period is injective up to periods. -/
theorem injective_mod_comp_fract (hf : InjOn f (Ico 0 1)) (s t : ℝ)
    (h : (f ∘ Int.fract) s = (f ∘ Int.fract) t) : ∃ n : ℤ, t = s + n := by
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1
    (hf ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ h.symm)
  exact ⟨n, by linarith⟩

/-- A map injective up to periods is injective on parameters less than a period apart. -/
theorem eq_of_abs_sub_lt (hf : ∀ s t, f s = f t → ∃ n : ℤ, t = s + n) {s t : ℝ} (h : f s = f t)
    (hst : |t - s| < 1) : s = t := by
  obtain ⟨n, rfl⟩ := hf s t h
  rw [add_sub_cancel_left, ← Int.cast_abs] at hst
  have hn : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
  rw [hn, Int.cast_zero, add_zero]

/-- The periodic repetition takes its values of a period as the function does. -/
theorem Ico_inter_preimage_comp_fract (f : ℝ → X) (A : Set X) :
    Ico (0 : ℝ) 1 ∩ (f ∘ Int.fract) ⁻¹' A = Ico (0 : ℝ) 1 ∩ f ⁻¹' A := by
  ext t
  refine and_congr_right fun ht => ?_
  rw [mem_preimage, mem_preimage, comp_apply, Int.fract_eq_self.2 ⟨ht.1, ht.2⟩]

end NormalSurfaces.Conjugacy
