/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Smooth structures of non-compact surfaces

A second countable Hausdorff space with plane charts has a smooth family of charts covering it.

Route: a smooth family over each set of a compact exhaustion, each keeping the charts of the one
before near the smaller set.

## Main results

* `Canon.exists_isSmoothFamily_cover`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Families connected by restrictions near a set change regularly into each other there. -/
private def IsRefinedOn (𝒜 ℬ : Set (OpenPartialHomeomorph X ℂ)) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ χ ∈ 𝒜, x ∈ χ.source →
    ∃ χ' ∈ ℬ, x ∈ χ'.source ∧ χ'.source ⊆ χ.source ∧ EqOn χ' χ χ'.source

private theorem IsRefinedOn.trans {𝒜 ℬ 𝒞 : Set (OpenPartialHomeomorph X ℂ)} {K : Set X}
    (h : IsRefinedOn 𝒜 ℬ K) (h' : IsRefinedOn ℬ 𝒞 K) : IsRefinedOn 𝒜 𝒞 K := by
  intro x hx χ hχ hxχ
  obtain ⟨χ₁, h₁, hx₁, hs₁, he₁⟩ := h x hx χ hχ hxχ
  obtain ⟨χ₂, h₂, hx₂, hs₂, he₂⟩ := h' x hx χ₁ h₁ hx₁
  exact ⟨χ₂, h₂, hx₂, hs₂.trans hs₁, fun z hz => (he₂ hz).trans (he₁ (hs₂ hz))⟩

private theorem IsRefinedOn.isRegularAt_comp_symm {𝒜 ℬ : Set (OpenPartialHomeomorph X ℂ)}
    {K : Set X} (h : IsRefinedOn 𝒜 ℬ K) (hℬ : IsSmoothFamily ℬ) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ 𝒜) {χ : OpenPartialHomeomorph X ℂ} (hχ : χ ∈ ℬ) {x : X} (hx : x ∈ K)
    (hxe : x ∈ e.source) (hxχ : x ∈ χ.source) :
    IsRegularAt (e ∘ χ.symm) (χ x) ∧ IsRegularAt (χ ∘ e.symm) (e x) := by
  obtain ⟨e', he', hxe', hs, heq⟩ := h x hx e he hxe
  refine ⟨(hℬ e' he' x hxe' χ hχ hxχ).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(χ.continuousAt_symm (χ.map_source hxχ)).preimage_mem_nhds
      (e'.open_source.mem_nhds (by rwa [χ.left_inv hxχ]))] with z hz
    exact (heq hz).symm
  · rw [← heq hxe']
    refine (hℬ χ hχ x hxχ e' he' hxe').congr_of_eventuallyEq ?_
    filter_upwards [e'.open_target.mem_nhds (e'.map_source hxe')] with z hz
    refine congrArg χ (e.injOn ?_ (hs (e'.map_target hz)) ?_)
    · refine e.map_target ?_
      rw [← e'.right_inv hz, heq (e'.map_target hz)]
      exact e.map_source (hs (e'.map_target hz))
    · rw [← heq (e'.map_target hz), e'.right_inv hz, e.right_inv]
      rw [← e'.right_inv hz, heq (e'.map_target hz)]
      exact e.map_source (hs (e'.map_target hz))

/-- **Radó's theorem.** A second countable Hausdorff space with plane charts has a smooth family
of charts covering it. -/
theorem exists_isSmoothFamily_cover [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (hX : HasPlaneCharts X) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), IsSmoothFamily 𝒜 ∧ ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source := by
  classical
  set L : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  let Good : ℕ → Set (OpenPartialHomeomorph X ℂ) → Prop := fun m 𝒜 =>
    IsSmoothFamily 𝒜 ∧ ∀ x ∈ L m, ∃ χ ∈ 𝒜, x ∈ χ.source
  have h0 : Good 0 ∅ := ⟨fun e he => absurd he (notMem_empty e),
    fun x hx => by simp [show L 0 = ∅ from rfl] at hx⟩
  have hnext : ∀ m 𝒜, Good m 𝒜 → ∃ ℬ, Good (m + 1) ℬ ∧ IsRefinedOn 𝒜 ℬ (L m) := by
    rintro m 𝒜 ⟨h, hc⟩
    obtain ⟨ℬ, h1, h2, h3⟩ :=
      exists_isSmoothFamily_extend hX h (L.isCompact m) hc (L.isCompact (m + 1))
    exact ⟨ℬ, ⟨h1, fun x hx => h2 x (Or.inr hx)⟩, h3⟩
  choose next hgood hrel using hnext
  let stage : ∀ m, {𝒜 // Good m 𝒜} :=
    Nat.rec ⟨_, h0⟩ fun m 𝒜 => ⟨next m 𝒜.1 𝒜.2, hgood m 𝒜.1 𝒜.2⟩
  have hlater : ∀ m l, m ≤ l → IsRefinedOn (stage m).1 (stage l).1 (L m) := by
    intro m l hml
    induction l, hml using Nat.le_induction with
    | base => exact fun x _ χ hχ hxχ => ⟨χ, hχ, hxχ, subset_rfl, eqOn_refl _ _⟩
    | succ l hml ih =>
      exact ih.trans fun x hx => hrel l (stage l).1 (stage l).2 x (L.subset hml hx)
  refine ⟨⋃ m, (fun χ => χ.restrOpen (interior (L m)) isOpen_interior) '' (stage m).1,
    fun e he x hxe χ hχ hxχ => ?_, fun x => ?_⟩
  · obtain ⟨m, e, hem, rfl⟩ := mem_iUnion.1 he
    obtain ⟨l, χ, hχl, rfl⟩ := mem_iUnion.1 hχ
    rcases le_total m l with hml | hml
    · exact ((hlater m l hml).isRegularAt_comp_symm (stage l).2.1 hem hχl (interior_subset hxe.2)
        hxe.1 hxχ.1).1
    · exact ((hlater l m hml).isRegularAt_comp_symm (stage m).2.1 hχl hem (interior_subset hxχ.2)
        hxχ.1 hxe.1).2
  · obtain ⟨m, hm⟩ := L.exists_mem x
    obtain ⟨χ, hχ, hxχ⟩ := (stage (m + 1)).2.2 x (L.subset (Nat.le_succ m) hm)
    exact ⟨_, mem_iUnion.2 ⟨m + 1, χ, hχ, rfl⟩, hxχ, L.subset_interior_succ m hm⟩

end Canon

end
