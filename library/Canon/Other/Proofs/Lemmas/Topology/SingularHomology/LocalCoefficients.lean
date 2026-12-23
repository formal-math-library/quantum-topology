import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairTransfer
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermLocal

/-!
# Local classes with arbitrary coefficients

The chains of a pair at a point form a complex of free modules on the simplices that meet the
point outside the second member. When over the integers its classes vanish outside one degree and
are free on one generator there, a contraction onto the generator exists, and its linear
extension gives the same over every commutative ring.

## Main results

* `Canon.isRelAcyclicAbove_of_int`
* `Canon.IsLocalGenerator.mapCoeffs_int`
-/

noncomputable section

open Finsupp Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B : Set X} {x : X} {m k : ℕ}

/-- A chain is away from a set exactly when each of its simplices misses the set or lies in the
second member. -/
lemma mem_awayChains_iff {K : Set X} {c : TwistedChains X R k} :
    c ∈ awayChains R B K k ↔
      ∀ σ ∈ c.support, range σ ⊆ Kᶜ ∨ range σ ⊆ B := by
  rw [awayChains_eq_small, twistedSmall, mem_supported]
  refine forall₂_congr fun σ hσ ↦ ⟨?_, ?_⟩
  · rintro ⟨(_ | _), h⟩
    exacts [Or.inr h, Or.inl h]
  · rintro (h | h)
    exacts [⟨true, h⟩, ⟨false, h⟩]

/-- A map given on simplices that vanishes on those away from a set kills the chains away from
it. -/
lemma linearCombination_eq_zero_of_mem_awayChains {K : Set X} {M : Type*} [AddCommGroup M]
    [Module R M] {v : SingularSimplex X k → M}
    (hv : ∀ σ : SingularSimplex X k, range σ ⊆ Kᶜ ∨ range σ ⊆ B → v σ = 0) {c : TwistedChains X R k}
    (hc : c ∈ awayChains R B K k) : linearCombination R v c = 0 := by
  rw [linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ ↦ by rw [hv σ (mem_awayChains_iff.1 hc σ hσ), smul_zero]

/-- A linear map lands in a submodule when it does so on simplices. -/
lemma forall_apply_mem_of_single {M : Type*} [AddCommGroup M] [Module R M]
    (g : TwistedChains X R k →ₗ[R] M) {N : Submodule R M}
    (h : ∀ σ, g (single σ 1) ∈ N) (c : TwistedChains X R k) : g c ∈ N :=
  EdgeTwist.forall_mem_within g (A := univ) (fun σ _ ↦ h σ) (by rw [twistedWithin_univ]; trivial)

/-- A system of simplexwise choices contracting the pair at a point below degree `k + 1`. -/
def IsContractionBelow (B : Set X) (x : X) (k : ℕ)
    (v : SingularSimplex X k → TwistedChains X ℤ (k + 1)) : Prop :=
  (∀ σ : SingularSimplex X k, range σ ⊆ {x}ᶜ ∨ range σ ⊆ B → v σ = 0) ∧
    ∀ c : TwistedChains X ℤ (k + 1),
      IsRelCycle B {x} (c - linearCombination ℤ v (chainBoundary X ℤ k c))

/-- The choices one degree up, with the multiples of a given chain. -/
lemma IsContractionBelow.exists_next {v : SingularSimplex X k → TwistedChains X ℤ (k + 1)}
    (hv : IsContractionBelow B x k v) (g : TwistedChains X ℤ (k + 1))
    (hgen : ∀ z, IsRelCycle B {x} z → ∃ a : ℤ, IsRelNull B {x} (z - a • g)) :
    ∃ (ε : SingularSimplex X (k + 1) → ℤ)
      (w : SingularSimplex X (k + 1) → TwistedChains X ℤ (k + 2)),
      (∀ σ : SingularSimplex X (k + 1), range σ ⊆ {x}ᶜ ∨ range σ ⊆ B → ε σ = 0 ∧ w σ = 0) ∧
      ∀ c : TwistedChains X ℤ (k + 1),
        c - linearCombination ℤ v (chainBoundary X ℤ k c) -
            chainBoundary X ℤ (k + 1) (linearCombination ℤ w c) -
          linearCombination ℤ ε c • g ∈ awayChains ℤ B {x} (k + 1) := by
  classical
  choose a w hw using fun σ ↦ hgen _ (hv.2 (single σ 1))
  let P : SingularSimplex X (k + 1) → Prop := fun σ ↦ range σ ⊆ {x}ᶜ ∨ range σ ⊆ B
  refine ⟨fun σ ↦ if P σ then 0 else a σ, fun σ ↦ if P σ then 0 else w σ,
    fun σ hσ ↦ ⟨if_pos hσ, if_pos hσ⟩, fun c ↦ ?_⟩
  refine forall_apply_mem_of_single (LinearMap.id -
    linearCombination ℤ v ∘ₗ chainBoundary X ℤ k -
    chainBoundary X ℤ (k + 1) ∘ₗ linearCombination ℤ (fun σ ↦ if P σ then 0 else w σ) -
    (linearCombination ℤ fun σ ↦ if P σ then 0 else a σ).smulRight g) (fun σ ↦ ?_) c
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, linearCombination_single, one_smul]
  by_cases hσ : P σ
  · have hmem : single σ (1 : ℤ) ∈ awayChains ℤ B {x} (k + 1) := mem_awayChains_iff.2 fun τ hτ ↦ by
      rwa [Finset.mem_singleton.1 (support_single_subset hτ)]
    rw [if_pos hσ, if_pos hσ, map_zero, zero_smul, sub_zero, sub_zero,
      linearCombination_eq_zero_of_mem_awayChains hv.1 (chainBoundary_mem_awayChains hmem),
      sub_zero]
    exact hmem
  · rw [if_neg hσ, if_neg hσ, sub_right_comm]
    exact hw σ

/-- The next choices contract one degree higher when the multiples of the chain disappear on
boundaries. -/
lemma isContractionBelow_of_eq {v : SingularSimplex X k → TwistedChains X ℤ (k + 1)}
    {g : TwistedChains X ℤ (k + 1)} {ε : SingularSimplex X (k + 1) → ℤ}
    {w : SingularSimplex X (k + 1) → TwistedChains X ℤ (k + 2)}
    (h0 : ∀ σ : SingularSimplex X (k + 1), range σ ⊆ {x}ᶜ ∨ range σ ⊆ B → ε σ = 0 ∧ w σ = 0)
    (h : ∀ c : TwistedChains X ℤ (k + 1),
      c - linearCombination ℤ v (chainBoundary X ℤ k c) -
          chainBoundary X ℤ (k + 1) (linearCombination ℤ w c) -
        linearCombination ℤ ε c • g ∈ awayChains ℤ B {x} (k + 1))
    (hε : ∀ c, linearCombination ℤ ε (chainBoundary X ℤ (k + 1) c) • g = 0) :
    IsContractionBelow B x (k + 1) w := by
  refine ⟨fun σ hσ ↦ (h0 σ hσ).2, fun c ↦ ?_⟩
  have := h (chainBoundary X ℤ (k + 1) c)
  rw [EdgeTwist.boundary_boundary, map_zero, sub_zero, hε, sub_zero] at this
  rwa [IsRelCycle, map_sub]

/-- The boundaries have multiple zero of a chain that generates freely. -/
lemma linearCombination_boundary_eq_zero {v : SingularSimplex X k → TwistedChains X ℤ (k + 1)}
    {g : TwistedChains X ℤ (k + 1)} (hg : IsLocalGenerator B x g)
    {ε : SingularSimplex X (k + 1) → ℤ}
    {w : SingularSimplex X (k + 1) → TwistedChains X ℤ (k + 2)}
    (h : ∀ c : TwistedChains X ℤ (k + 1),
      c - linearCombination ℤ v (chainBoundary X ℤ k c) -
          chainBoundary X ℤ (k + 1) (linearCombination ℤ w c) -
        linearCombination ℤ ε c • g ∈ awayChains ℤ B {x} (k + 1))
    (c : TwistedChains X ℤ (k + 2)) :
    linearCombination ℤ ε (chainBoundary X ℤ (k + 1) c) = 0 := by
  refine hg.eq_zero _ ⟨c - linearCombination ℤ w (chainBoundary X ℤ (k + 1) c), ?_⟩
  have := neg_mem (h (chainBoundary X ℤ (k + 1) c))
  rw [EdgeTwist.boundary_boundary, map_zero, sub_zero] at this
  convert this using 1
  rw [map_sub]
  abel

/-- Contractions exist in every degree. -/
lemma exists_isContractionBelow (h₀ : ∀ c : TwistedChains X ℤ 0, IsRelNull B {x} c)
    (hne : ∀ k, k ≠ m → IsRelAcyclicAbove ℤ B {x} k) {g : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) (k : ℕ) : ∃ v, IsContractionBelow B x k v := by
  classical
  induction k with
  | zero =>
    choose v hv using fun σ ↦ h₀ (single σ 1)
    let P : SingularSimplex X 0 → Prop := fun σ ↦ range σ ⊆ {x}ᶜ ∨ range σ ⊆ B
    have key : ∀ e, e - chainBoundary X ℤ 0
        (linearCombination ℤ (fun σ ↦ if P σ then 0 else v σ) e) ∈ awayChains ℤ B {x} 0 :=
      forall_apply_mem_of_single (LinearMap.id - chainBoundary X ℤ 0 ∘ₗ
        linearCombination ℤ fun σ ↦ if P σ then 0 else v σ) fun σ ↦ by
          simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            linearCombination_single, one_smul]
          by_cases hσ : P σ
          · rw [if_pos hσ, map_zero, sub_zero]
            exact mem_awayChains_iff.2 fun τ hτ ↦ by
              rwa [Finset.mem_singleton.1 (support_single_subset hτ)]
          · rw [if_neg hσ]
            exact hv σ
    exact ⟨_, fun σ hσ ↦ if_pos hσ, fun c ↦ by
      rw [IsRelCycle, map_sub]
      exact key _⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases hk : k = m
    · subst hk
      obtain ⟨ε, w, h0, h⟩ := hv.exists_next g hg.exists_smul
      exact ⟨w, isContractionBelow_of_eq h0 h fun c ↦ by
        rw [linearCombination_boundary_eq_zero hg h c, zero_smul]⟩
    · obtain ⟨ε, w, h0, h⟩ := hv.exists_next 0 fun z hz ↦ ⟨0, by simpa using hne k hk z hz⟩
      exact ⟨w, isContractionBelow_of_eq h0 h fun c ↦ smul_zero _⟩

/-- The linear extension to other coefficients of integral choices on simplices. -/
def extendCoeffs (R : Type) [CommRing R] {l : ℕ}
    (v : SingularSimplex X k → TwistedChains X ℤ l) :
    TwistedChains X R k →ₗ[R] TwistedChains X R l :=
  linearCombination R fun σ ↦ mapCoeffs (Int.castRingHom R) l (v σ)

/-- Reading integral chains in another ring commutes with the boundary. -/
lemma mapCoeffs_chainBoundary (c : TwistedChains X ℤ (k + 1)) :
    mapCoeffs (Int.castRingHom R) k (chainBoundary X ℤ k c) =
      chainBoundary X R k (mapCoeffs (Int.castRingHom R) (k + 1) c) := by
  rw [boundary_mapCoeffs]
  congr 2
  simp [EdgeTwist.mapRing, EdgeTwist.trivial]

lemma extendCoeffs_mapCoeffs {l : ℕ} (v : SingularSimplex X k → TwistedChains X ℤ l)
    (c : TwistedChains X ℤ k) :
    extendCoeffs R v (mapCoeffs (Int.castRingHom R) k c) =
      mapCoeffs (Int.castRingHom R) l (linearCombination ℤ v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [extendCoeffs, mapCoeffs_single, map_smulₛₗ]

lemma mapCoeffs_mem_awayChains {K : Set X} {c : TwistedChains X ℤ k}
    (hc : c ∈ awayChains ℤ B K k) :
    mapCoeffs (Int.castRingHom R) k c ∈ awayChains R B K k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup (mapCoeffs_mem_within _ ha) (mapCoeffs_mem_within _ hb)

/-- The identity of integral contractions holds with any coefficients. -/
lemma extendCoeffs_identity {v : SingularSimplex X k → TwistedChains X ℤ (k + 1)}
    {g : TwistedChains X ℤ (k + 1)} {ε : SingularSimplex X (k + 1) → ℤ}
    {w : SingularSimplex X (k + 1) → TwistedChains X ℤ (k + 2)}
    (h : ∀ c : TwistedChains X ℤ (k + 1),
      c - linearCombination ℤ v (chainBoundary X ℤ k c) -
          chainBoundary X ℤ (k + 1) (linearCombination ℤ w c) -
        linearCombination ℤ ε c • g ∈ awayChains ℤ B {x} (k + 1))
    (c : TwistedChains X R (k + 1)) :
    c - extendCoeffs R v (chainBoundary X R k c) -
        chainBoundary X R (k + 1) (extendCoeffs R w c) -
      linearCombination R (fun σ ↦ ((ε σ : ℤ) : R)) c •
        mapCoeffs (Int.castRingHom R) (k + 1) g ∈ awayChains R B {x} (k + 1) := by
  refine forall_apply_mem_of_single (LinearMap.id -
    extendCoeffs R v ∘ₗ chainBoundary X R k - chainBoundary X R (k + 1) ∘ₗ extendCoeffs R w -
    (linearCombination R fun σ ↦ ((ε σ : ℤ) : R)).smulRight
      (mapCoeffs (Int.castRingHom R) (k + 1) g)) (fun σ ↦ ?_) c
  have := mapCoeffs_mem_awayChains (R := R) (h (single σ 1))
  simp only [map_sub, map_smulₛₗ, mapCoeffs_chainBoundary, ← extendCoeffs_mapCoeffs,
    mapCoeffs_single, map_one, linearCombination_single, one_smul] at this
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, linearCombination_single, one_smul]
  simpa [eq_intCast, extendCoeffs] using this

/-- Where the integral classes at a point vanish outside one degree and are free there, those
with any coefficients vanish outside it. -/
theorem isRelAcyclicAbove_of_int (h₀ : ∀ c : TwistedChains X ℤ 0, IsRelNull B {x} c)
    (hne : ∀ k, k ≠ m → IsRelAcyclicAbove ℤ B {x} k) {g : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) (hk : k ≠ m) : IsRelAcyclicAbove R B {x} k := fun c hc ↦ by
  obtain ⟨v, hv⟩ := exists_isContractionBelow h₀ hne hg k
  obtain ⟨ε, w, -, h⟩ := hv.exists_next 0 fun z hz ↦ ⟨0, by simpa using hne k hk z hz⟩
  refine ⟨extendCoeffs R w c, ?_⟩
  have := extendCoeffs_identity (R := R) h c
  rwa [extendCoeffs, linearCombination_eq_zero_of_mem_awayChains
    (fun σ hσ ↦ by rw [hv.1 σ hσ, map_zero]) hc, sub_zero, map_zero, smul_zero, sub_zero] at this

/-- An integral local generator generates freely with any coefficients. -/
theorem IsLocalGenerator.mapCoeffs_int (h₀ : ∀ c : TwistedChains X ℤ 0, IsRelNull B {x} c)
    (hne : ∀ k, k ≠ m → IsRelAcyclicAbove ℤ B {x} k) {g : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) :
    IsLocalGenerator B x (mapCoeffs (Int.castRingHom R) (m + 1) g) := by
  obtain ⟨v, hv⟩ := exists_isContractionBelow h₀ hne hg m
  obtain ⟨ε, w, h0, h⟩ := hv.exists_next g hg.exists_smul
  have hgR : IsRelCycle B {x} (mapCoeffs (Int.castRingHom R) (m + 1) g) := by
    rw [IsRelCycle, ← mapCoeffs_chainBoundary]
    exact mapCoeffs_mem_awayChains hg.isRelCycle
  refine ⟨hgR, fun c hc ↦ ?_, fun a ha ↦ ?_⟩
  · refine ⟨linearCombination R (fun σ ↦ ((ε σ : ℤ) : R)) c, extendCoeffs R w c, ?_⟩
    have := extendCoeffs_identity (R := R) h c
    rw [extendCoeffs, linearCombination_eq_zero_of_mem_awayChains
      (fun σ hσ ↦ by rw [hv.1 σ hσ, map_zero]) hc, sub_zero] at this
    rwa [sub_right_comm]
  have hεg : linearCombination ℤ ε g = 1 := by
    refine (sub_eq_zero.1 (hg.eq_zero (1 - linearCombination ℤ ε g)
      ⟨linearCombination ℤ w g, ?_⟩)).symm
    have := h g
    rw [linearCombination_eq_zero_of_mem_awayChains hv.1 hg.isRelCycle, sub_zero] at this
    rwa [sub_smul, one_smul, sub_right_comm]
  have hεR : ∀ (c : TwistedChains X ℤ (m + 1)),
      linearCombination R (fun σ ↦ ((ε σ : ℤ) : R)) (mapCoeffs (Int.castRingHom R) (m + 1) c) =
        ((linearCombination ℤ ε c : ℤ) : R) := fun c ↦ by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Int.cast_add]
    | single σ a => simp [mapCoeffs_single]
  obtain ⟨W, hW⟩ := ha
  have h1 := linearCombination_eq_zero_of_mem_awayChains
    (v := fun σ ↦ ((ε σ : ℤ) : R)) (fun σ hσ ↦ by simp [(h0 σ hσ).1]) hW
  have h2 : linearCombination R (fun σ ↦ ((ε σ : ℤ) : R)) (chainBoundary X R (m + 1) W) = 0 := by
    refine (Submodule.mem_bot R).1 (forall_apply_mem_of_single
      (linearCombination R (fun σ ↦ ((ε σ : ℤ) : R)) ∘ₗ chainBoundary X R (m + 1))
      (fun σ ↦ (Submodule.mem_bot R).2 ?_) W)
    rw [LinearMap.comp_apply, ← map_one (Int.castRingHom R), ← mapCoeffs_single,
      ← mapCoeffs_chainBoundary, hεR, linearCombination_boundary_eq_zero hg h, Int.cast_zero]
  rwa [map_sub, h2, sub_zero, map_smul, hεR, hεg, Int.cast_one, smul_eq_mul, mul_one] at h1

end Canon
