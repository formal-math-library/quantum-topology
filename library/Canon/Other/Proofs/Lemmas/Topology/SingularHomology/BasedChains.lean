import Canon.Other.Proofs.Lemmas.Algebra.Homology.BasedElementComplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Singular chains modulo those at a base point

The complex of free groups on the singular simplices that are not constant at a given point: the
singular chains modulo the chains at that point.
-/

noncomputable section

open Set

namespace Canon

open ElementComplex

variable {X : Type} [TopologicalSpace X] (x₀ : X) {n : ℕ}

/-- The singular simplices that are not constant at `x₀`. -/
abbrev OffBase (n : ℕ) : Type := {σ : SingularSimplex X n // σ ≠ ContinuousMap.const _ x₀}

/-- The chain of a combination of simplices off the base point. -/
def offBaseLift (n : ℕ) : (OffBase x₀ n →₀ ℤ) →+ singularChains X n :=
  ofValues fun σ => σ.1.toChain

open scoped Classical in
/-- A chain with the simplices at the base point forgotten. -/
def offBasePart (n : ℕ) : singularChains X n →+ (OffBase x₀ n →₀ ℤ) :=
  evalChain fun σ => if h : σ = ContinuousMap.const _ x₀ then 0 else Finsupp.single ⟨σ, h⟩ 1

theorem offBasePart_toChain (σ : OffBase x₀ n) :
    offBasePart x₀ n σ.1.toChain = Finsupp.single σ 1 := by
  rw [offBasePart, evalChain_toChain, dif_neg σ.2]

theorem offBasePart_lift (y : OffBase x₀ n →₀ ℤ) :
    offBasePart x₀ n (offBaseLift x₀ n y) = y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single σ t =>
    rw [offBaseLift, ofValues_single, map_zsmul, offBasePart_toChain, Finsupp.smul_single_one]

theorem offBaseLift_part_sub_mem (c : singularChains X n) :
    offBaseLift x₀ n (offBasePart x₀ n c) - c ∈ chainsWithin {x₀} n := by
  have hc : c ∈ chainsOf (fun _ : SingularSimplex X n => True) := by
    rw [chainsOf_true]
    trivial
  refine map_mem_of_mem_chainsOf
    ((offBaseLift x₀ n).comp (offBasePart x₀ n) - AddMonoidHom.id _) (fun σ _ => ?_) hc
  rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, offBasePart,
    evalChain_toChain]
  split_ifs with h
  · rw [map_zero, zero_sub, neg_mem_iff]
    exact toChain_mem_chainsOf (by rw [h]; rintro _ ⟨t, rfl⟩; rfl)
  · rw [offBaseLift, ofValues_single, one_smul, sub_self]
    exact zero_mem _

theorem offBasePart_eq_zero {c : singularChains X n} (hc : c ∈ chainsWithin {x₀} n) :
    offBasePart x₀ n c = 0 := by
  refine AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (offBasePart x₀ n) (fun σ hσ => ?_) hc)
  rw [AddSubgroup.mem_bot, offBasePart, evalChain_toChain,
    dif_pos (show σ = ContinuousMap.const _ x₀ from ContinuousMap.ext fun t => hσ ⟨t, rfl⟩)]

theorem mem_chainsWithin_of_offBasePart_eq_zero {c : singularChains X n}
    (h : offBasePart x₀ n c = 0) : c ∈ chainsWithin {x₀} n := by
  have := offBaseLift_part_sub_mem x₀ c
  rwa [h, map_zero, zero_sub, neg_mem_iff] at this

/-- A chain agrees with one in a set through the base point only if it lies in that set. -/
theorem mem_chainsWithin_of_offBasePart_mem {A : Set X} (hA : x₀ ∈ A) {c : singularChains X n}
    (h : offBasePart x₀ n c ∈ (chainsWithin A n).map (offBasePart x₀ n)) :
    c ∈ chainsWithin A n := by
  obtain ⟨c', hc', e⟩ := AddSubgroup.mem_map.1 h
  have h0 := mem_chainsWithin_of_offBasePart_eq_zero x₀
    (show offBasePart x₀ n (c - c') = 0 by rw [map_sub, e, sub_self])
  rw [← sub_add_cancel c c']
  exact add_mem (chainsWithin_mono (singleton_subset_iff.2 hA) h0) hc'

/-- The differential of the chains modulo those at the base point. -/
def offBaseBoundary (n : ℕ) : (OffBase x₀ (n + 1) →₀ ℤ) →+ (OffBase x₀ n →₀ ℤ) :=
  (offBasePart x₀ n).comp ((singularBoundary X n).comp (offBaseLift x₀ (n + 1)))

theorem offBaseBoundary_part (c : singularChains X (n + 1)) :
    offBaseBoundary x₀ n (offBasePart x₀ (n + 1) c) =
      offBasePart x₀ n (singularBoundary X n c) := by
  rw [← sub_eq_zero, offBaseBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_sub,
    ← map_sub]
  exact offBasePart_eq_zero x₀ (singularBoundary_mem_chainsWithin (offBaseLift_part_sub_mem x₀ c))

theorem offBaseBoundary_offBaseBoundary (n : ℕ) (y : OffBase x₀ (n + 1 + 1) →₀ ℤ) :
    offBaseBoundary x₀ n (offBaseBoundary x₀ (n + 1) y) = 0 := by
  show offBaseBoundary x₀ n (offBasePart x₀ (n + 1) _) = 0
  rw [offBaseBoundary_part, AddMonoidHom.comp_apply, singularBoundary_boundary, map_zero]

/-- The complex of chains modulo those at the base point. -/
abbrev offBaseComplex : ElementComplex :=
  ofBasis (offBaseBoundary x₀) (offBaseBoundary_offBaseBoundary x₀)

end Canon

end
