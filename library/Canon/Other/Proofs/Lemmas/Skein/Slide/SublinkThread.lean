import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue

/-!
# Threading one on a component deletes it

A link in space threaded with the constant polynomial one outside a selection of its components
has the bracket of that selection threaded with the others.

## Main results

* `Canon.Skein.SpaceBracket.threadValue_sublink`
-/

noncomputable section

open Finset
open scoped Manifold

namespace Canon.Skein.SpaceBracket

open WritheForm FrameParity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Parallel copies with none of the components outside a selection are parallel copies of the
selection. -/
theorem isParallelCopies_sublink {K L : FramedLink (𝓡 3) E3} {k : ℕ}
    (ι : Fin k ↪ Fin K.numComponents) {i : Fin K.numComponents → ℕ}
    (h0 : ∀ c, c ∉ Set.range ι → i c = 0) (h : K.IsParallelCopies i L) :
    (K.sublink ι).IsParallelCopies (i ∘ ι) L := by
  obtain ⟨e, δ, he, hd, hK, f, s, hs, hsδ, hL⟩ := h
  have hbij : Function.Bijective
      fun p : (Σ c : Fin k, Fin (i (ι c))) => (⟨ι p.1, p.2⟩ : Σ c, Fin (i c)) := by
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ hab => ?_, fun ⟨c, x⟩ => ?_⟩
    · obtain rfl : a = b := ι.injective (congrArg Sigma.fst hab)
      exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.1 hab).2)
    · obtain ⟨a, rfl⟩ : c ∈ Set.range ι := by
        by_contra hc
        have := x.isLt
        have := h0 c hc
        omega
      exact ⟨⟨a, x⟩, rfl⟩
  set g := Equiv.ofBijective _ hbij with hg
  have hf : ∀ j, (f j).1 = ι (g.symm (f j)).1 := fun j => by
    conv_lhs => rw [← g.apply_symm_apply (f j)]
    rfl
  refine ⟨fun c => e (ι c), δ, fun c => he _, fun c c' t t' u u' hu hu' hh =>
      ι.injective (hd _ _ _ _ _ _ hu hu' hh), fun c t => hK _ t, f.trans g.symm, s,
    fun j j' hj hjs => hs j j' ((hf j).trans ((congrArg ι hj).trans (hf j').symm)) hjs, hsδ,
    fun j t => (hL j t).trans (by rw [hf j]; rfl)⟩

/-- Threading one outside a selection of the components leaves the selection. -/
theorem threadValue_sublink (K : FramedLink (𝓡 3) E3) {k : ℕ} (ι : Fin k ↪ Fin K.numComponents)
    (P : Fin K.numComponents → Polynomial R) (h1 : ∀ c, c ∉ Set.range ι → P c = 1) :
    threadValue A K P = threadValue A (K.sublink ι) fun c : Fin k => P (ι c) := by
  classical
  have hcoe : ∀ c, c ∉ Set.range ι → (P c).support ⊆ {0} := fun c hc => by
    rw [h1 c hc, ← Polynomial.C_1]
    exact Polynomial.support_C_subset _
  rw [threadValue_eq_sum_of_subset A K P
    (s := fun c => if c ∈ Set.range ι then (P c).support else {0})
    (fun c => by split_ifs with hc <;> [exact subset_rfl; exact hcoe c hc])]
  show _ = ∑ j ∈ Fintype.piFinset fun c : Fin k => (P (ι c)).support,
    (∏ c : Fin k, (P (ι c)).coeff (j c)) * linkValue A ((K.sublink ι).parallel j)
  refine sum_nbij' (fun i (c : Fin k) => i (ι c)) (fun j => Function.extend ι j 0) (fun i hi => ?_)
    (fun j hj => ?_) (fun i hi => ?_) (fun j _ => funext fun c => ι.injective.extend_apply _ _ _)
    fun i hi => ?_
  · exact Fintype.mem_piFinset.2 fun (c : Fin k) => by
      simpa using Fintype.mem_piFinset.1 hi (ι c)
  · refine Fintype.mem_piFinset.2 fun c => ?_
    by_cases hc : c ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hc
      rw [if_pos (Set.mem_range_self a), ι.injective.extend_apply]
      exact Fintype.mem_piFinset.1 hj a
    · rw [if_neg hc, Function.extend_apply' _ _ _ hc]
      simp
  · funext c
    by_cases hc : c ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hc
      exact ι.injective.extend_apply _ _ _
    · have := Fintype.mem_piFinset.1 hi c
      rw [if_neg hc, mem_singleton] at this
      rw [Function.extend_apply' _ _ _ hc, this]
      rfl
  have hz : ∀ c, c ∉ Set.range ι → i c = 0 := fun c hc => by
    have := Fintype.mem_piFinset.1 hi c
    rwa [if_neg hc, mem_singleton] at this
  congr 1
  · show ∏ c, (P c).coeff (i c) = ∏ c : Fin k, (P (ι c)).coeff (i (ι c))
    rw [← prod_map univ ι fun c => (P c).coeff (i c)]
    refine (prod_subset (subset_univ _) fun c _ hc => ?_).symm
    have hc' : c ∉ Set.range ι := fun ⟨a, ha⟩ => hc (mem_map.2 ⟨a, mem_univ _, ha⟩)
    rw [h1 c hc', hz c hc']
    simp
  · exact linkValue_eq_of_isIsotopic A
      ((isParallelCopies_sublink ι hz (K.isParallelCopies_parallel i)).isIsotopic
        ((K.sublink ι).isParallelCopies_parallel _))

end Canon.Skein.SpaceBracket

end
