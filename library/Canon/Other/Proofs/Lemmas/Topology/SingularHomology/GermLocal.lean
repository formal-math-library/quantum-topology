import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Germs

/-!
# Germs of cochains at a point from acyclic neighbourhoods

If the twisted chains of a set modulo those of a subset are acyclic, every cocycle there is a
coboundary: the chains have a contraction, built simplex by simplex. So the germs at a point are
acyclic as soon as it has arbitrarily small neighbourhoods with acyclic chains.

## Main results

* `Canon.EdgeTwist.IsRelAcyclic.exists_sub_coboundary_eq_zero`
* `Canon.isGermAcyclic_singleton_of_isRelAcyclic`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

namespace EdgeTwist

variable (θ : EdgeTwist Y R) {V S : Set Y}

/-- The twisted chains of `V` modulo those of `S` are acyclic in every degree. -/
structure IsRelAcyclic (V S : Set Y) : Prop where
  zero : ∀ c ∈ twistedWithin R V 0, ∃ w ∈ twistedWithin R V 1,
    c - θ.boundary 0 w ∈ twistedWithin R S 0
  succ : ∀ k, ∀ c ∈ twistedWithin R V (k + 1), θ.boundary k c ∈ twistedWithin R S k →
    ∃ w ∈ twistedWithin R V (k + 2), c - θ.boundary (k + 1) w ∈ twistedWithin R S (k + 1)

variable {θ}

open scoped Classical in
/-- A linear map given on the simplices of `V` outside `S`, and zero on the others. -/
lemma exists_linearMap_on_within (P : SingularSimplex Y k → TwistedChains Y R (k + 1) → Prop)
    (hP : ∀ σ : SingularSimplex Y k, range σ ⊆ V → ∃ w ∈ twistedWithin R V (k + 1), P σ w) :
    ∃ h : TwistedChains Y R k →ₗ[R] TwistedChains Y R (k + 1),
      (∀ c, h c ∈ twistedWithin R V (k + 1)) ∧
      (∀ c ∈ twistedWithin R S k, h c = 0) ∧
      ∀ σ : SingularSimplex Y k, range σ ⊆ V → ¬ range σ ⊆ S → P σ (h (single σ 1)) := by
  choose! w hwV hw using hP
  refine ⟨linearCombination R fun σ ↦ if range σ ⊆ V ∧ ¬ range σ ⊆ S then w σ else 0,
    fun c ↦ ?_, fun c hc ↦ ?_, fun σ hσ hσ' ↦ by simp [hσ, hσ', hw σ hσ]⟩
  · rw [linearCombination_apply, Finsupp.sum]
    refine sum_mem fun σ _ ↦ Submodule.smul_mem _ _ ?_
    split_ifs with h
    · exact hwV σ h.1
    · exact zero_mem _
  · rw [linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun σ hσ ↦ by
      rw [if_neg fun h ↦ h.2 (hc hσ), smul_zero]

/-- A property of chains holds on a set once it does so, linearly, on its simplices. -/
lemma forall_mem_within {n : ℕ} {A : Set Y} {M : Type*} [AddCommGroup M] [Module R M]
    (g : TwistedChains Y R n →ₗ[R] M) {N : Submodule R M}
    (h : ∀ σ : SingularSimplex Y n, range σ ⊆ A → g (single σ 1) ∈ N)
    {c : TwistedChains Y R n} (hc : c ∈ twistedWithin R A n) : g c ∈ N := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [← smul_single_one, map_smul]
  exact Submodule.smul_mem _ _ (h σ (hc hσ))

/-- The step of the contraction: it inverts the boundary on the cycles modulo `S`. -/
def IsContraction (θ : EdgeTwist Y R) (V S : Set Y) (k : ℕ)
    (h : TwistedChains Y R k →ₗ[R] TwistedChains Y R (k + 1)) : Prop :=
  (∀ c, h c ∈ twistedWithin R V (k + 1)) ∧ (∀ c ∈ twistedWithin R S k, h c = 0) ∧
    ∀ c ∈ twistedWithin R V (k + 1), θ.boundary k c - θ.boundary k (h (θ.boundary k c)) ∈
      twistedWithin R S k

/-- The contraction in degree zero. -/
lemma IsRelAcyclic.exists_contraction_zero (hV : θ.IsRelAcyclic V S) :
    ∃ h, IsContraction θ V S 0 h ∧
      ∀ σ : SingularSimplex Y 0, range σ ⊆ V →
        single σ 1 - θ.boundary 0 (h (single σ 1)) ∈ twistedWithin R S 0 := by
  obtain ⟨h, hhV, hhS, hh⟩ := exists_linearMap_on_within (k := 0) (V := V) (S := S)
    (fun σ w ↦ single σ (1 : R) - θ.boundary 0 w ∈ twistedWithin R S 0)
    fun σ hσ ↦ hV.zero _ (single_mem_supported R 1 hσ)
  have hall : ∀ σ : SingularSimplex Y 0, range σ ⊆ V →
      single σ 1 - θ.boundary 0 (h (single σ 1)) ∈ twistedWithin R S 0 := fun σ hσ ↦ by
    by_cases hS : range σ ⊆ S
    · rw [hhS _ (single_mem_supported R 1 hS), map_zero, sub_zero]
      exact single_mem_supported R 1 hS
    · exact hh σ hσ hS
  refine ⟨h, ⟨hhV, hhS, fun c hc ↦ ?_⟩, hall⟩
  exact forall_mem_within (LinearMap.id - θ.boundary 0 ∘ₗ h) hall (θ.boundary_mem_within hc)

/-- The contraction in the next degree. -/
lemma IsRelAcyclic.exists_contraction_succ (hV : θ.IsRelAcyclic V S)
    {h : TwistedChains Y R k →ₗ[R] TwistedChains Y R (k + 1)} (hh : IsContraction θ V S k h) :
    ∃ h', IsContraction θ V S (k + 1) h' ∧ ∀ σ : SingularSimplex Y (k + 1), range σ ⊆ V →
      single σ 1 - h (θ.boundary k (single σ 1)) - θ.boundary (k + 1) (h' (single σ 1)) ∈
        twistedWithin R S (k + 1) := by
  obtain ⟨hhV, hhS, hh⟩ := hh
  obtain ⟨h', h'V, h'S, h'h⟩ := exists_linearMap_on_within (k := k + 1) (V := V) (S := S)
    (fun σ w ↦ single σ (1 : R) - h (θ.boundary k (single σ 1)) - θ.boundary (k + 1) w ∈
      twistedWithin R S (k + 1))
    fun σ hσ ↦ hV.succ k _ (sub_mem (single_mem_supported R 1 hσ) (hhV _))
      (by rw [map_sub]; exact hh _ (single_mem_supported R 1 hσ))
  have hall : ∀ σ : SingularSimplex Y (k + 1), range σ ⊆ V →
      single σ 1 - h (θ.boundary k (single σ 1)) - θ.boundary (k + 1) (h' (single σ 1)) ∈
        twistedWithin R S (k + 1) := fun σ hσ ↦ by
    by_cases hS : range σ ⊆ S
    · have hm : single σ (1 : R) ∈ twistedWithin R S (k + 1) := single_mem_supported R 1 hS
      rw [h'S _ hm, hhS _ (θ.boundary_mem_within hm), map_zero, sub_zero, sub_zero]
      exact hm
    · exact h'h σ hσ hS
  refine ⟨h', ⟨h'V, h'S, fun c hc ↦ ?_⟩, hall⟩
  have := forall_mem_within (LinearMap.id - h ∘ₗ θ.boundary k - θ.boundary (k + 1) ∘ₗ h') hall
    (θ.boundary_mem_within hc)
  simpa [boundary_boundary] using this

/-- The contraction in every degree. -/
lemma IsRelAcyclic.exists_contraction (hV : θ.IsRelAcyclic V S) :
    ∀ k, ∃ h, IsContraction θ V S k h
  | 0 => hV.exists_contraction_zero.imp fun _ h ↦ h.1
  | k + 1 => by
    obtain ⟨h, hh⟩ := hV.exists_contraction k
    exact (hV.exists_contraction_succ hh).imp fun _ h ↦ h.1

/-- A cochain vanishing on the simplices in `S` evaluates to zero on chains in `S`. -/
lemma linearCombination_eq_zero_of_zeroWithin {φ : SingularSimplex Y k → R}
    (hφ : φ ∈ zeroWithin R S k) {c : TwistedChains Y R k} (hc : c ∈ twistedWithin R S k) :
    linearCombination R φ c = 0 := by
  rw [linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ ↦ by rw [hφ σ (hc hσ), smul_zero]

/-- On an acyclic set a relative cocycle of degree zero vanishes. -/
theorem IsRelAcyclic.eq_zero (hV : θ.IsRelAcyclic V S) {φ : SingularSimplex Y 0 → R}
    (hφ : φ ∈ zeroWithin R S 0)
    (hd : ∀ σ : SingularSimplex Y 1, range σ ⊆ V → θ.coboundary 0 φ σ = 0)
    {σ : SingularSimplex Y 0} (hσ : range σ ⊆ V) : φ σ = 0 := by
  obtain ⟨w, hwV, hw⟩ := hV.zero _ (single_mem_supported R 1 hσ)
  have h := linearCombination_eq_zero_of_zeroWithin hφ hw
  rw [map_sub, linearCombination_single, one_smul, linearCombination_boundary,
    linearCombination_eq_zero_of_zeroWithin (S := V) (fun τ hτ ↦ hd τ hτ) hwV, sub_zero] at h
  exact h

open scoped Classical in
/-- On an acyclic set a relative cocycle of positive degree is a coboundary. -/
theorem IsRelAcyclic.exists_sub_coboundary_eq_zero (hV : θ.IsRelAcyclic V S)
    {φ : SingularSimplex Y (k + 1) → R} (hφ : φ ∈ zeroWithin R S (k + 1))
    (hd : ∀ σ : SingularSimplex Y (k + 2), range σ ⊆ V → θ.coboundary (k + 1) φ σ = 0) :
    ∃ ψ ∈ zeroWithin R S k,
      ∀ σ : SingularSimplex Y (k + 1), range σ ⊆ V → (φ - θ.coboundary k ψ) σ = 0 := by
  obtain ⟨h, hh⟩ := hV.exists_contraction k
  obtain ⟨h', ⟨h'V, -, -⟩, hall⟩ := hV.exists_contraction_succ hh
  refine ⟨fun τ ↦ linearCombination R φ (h (single τ 1)), fun τ hτ ↦ ?_, fun σ hσ ↦ ?_⟩
  · show linearCombination R φ (h (single τ 1)) = 0
    rw [hh.2.1 _ (single_mem_supported R 1 hτ), map_zero]
  · have key := linearCombination_eq_zero_of_zeroWithin hφ (hall σ hσ)
    rw [map_sub, map_sub, linearCombination_single, one_smul, linearCombination_boundary,
      linearCombination_eq_zero_of_zeroWithin (S := V) (fun τ hτ ↦ hd τ hτ) (h'V _),
      sub_zero] at key
    rw [Pi.sub_apply, ← key]
    congr 1
    rw [coboundary_apply]
    simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul, smul_eq_mul]

end EdgeTwist

variable {f : C(Y, X)} {θ : EdgeTwist Y R} {S : Set Y} {x : X}

/-- Germs at a point with arbitrarily small acyclic neighbourhoods are acyclic. -/
theorem isGermAcyclic_singleton_of_isRelAcyclic
    (h : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ θ.IsRelAcyclic (f ⁻¹' V) S) :
    IsGermAcyclic f θ (zeroWithin R S) {x} k := by
  intro φ hφ hd
  obtain ⟨U, hU, hU'⟩ := hd x rfl
  obtain ⟨V, hV, hVU, hVa⟩ := h U hU
  have hd' : ∀ σ : SingularSimplex Y (k + 1), range σ ⊆ f ⁻¹' V → θ.coboundary k φ σ = 0 :=
    fun σ hσ ↦ hU' σ (by rintro _ ⟨t, rfl⟩; exact hVU (hσ ⟨t, rfl⟩))
  cases k with
  | zero =>
    rintro y rfl
    exact ⟨V, hV, fun σ hσ ↦ hVa.eq_zero hφ hd' (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)⟩
  | succ k =>
    obtain ⟨ψ, hψ, hψ'⟩ := hVa.exists_sub_coboundary_eq_zero hφ hd'
    refine ⟨ψ, hψ, ?_⟩
    rintro y rfl
    exact ⟨V, hV, fun σ hσ ↦ hψ' σ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)⟩

end Canon
