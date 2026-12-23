import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology
import Mathlib.RingTheory.Localization.Defs

/-!
# Twisted homology along a change of rings

A ring homomorphism carries twists, twisted chains and their homology along. Along a localisation,
a class that vanishes is killed by a denominator and every class becomes one that comes from the
smaller ring after multiplication by a denominator.
-/

noncomputable section

open Finsupp

namespace Canon

variable {X : Type} [TopologicalSpace X] {R R' : Type} [CommRing R] [CommRing R']

/-- The twist with its units read in another ring. -/
def EdgeTwist.mapRing (θ : EdgeTwist X R) (φ : R →+* R') : EdgeTwist X R' where
  val σ := Units.map φ.toMonoidHom (θ.val σ)
  val_face_one σ := by rw [θ.val_face_one, map_mul]

/-- Twisted chains with their coefficients read in another ring. -/
def mapCoeffs (φ : R →+* R') (k : ℕ) : TwistedChains X R k →ₛₗ[φ] TwistedChains X R' k where
  toFun := Finsupp.mapRange φ (map_zero φ)
  map_add' := Finsupp.mapRange_add (map_add φ)
  map_smul' r c := by ext σ; simp

@[simp]
lemma mapCoeffs_apply (φ : R →+* R') {k : ℕ} (c : TwistedChains X R k) (σ : SingularSimplex X k) :
    mapCoeffs φ k c σ = φ (c σ) := rfl

lemma mapCoeffs_single (φ : R →+* R') {k : ℕ} (σ : SingularSimplex X k) (a : R) :
    mapCoeffs φ k (single σ a) = single σ (φ a) :=
  Finsupp.mapRange_single (hf := map_zero φ)

/-- Reading coefficients in another ring does not enlarge the support. -/
lemma mapCoeffs_mem_within (φ : R →+* R') {A : Set X} {k : ℕ} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R A k) : mapCoeffs φ k c ∈ twistedWithin R' A k :=
  fun _ hσ ↦ hc (Finsupp.support_mapRange (hf := map_zero φ) hσ)

/-- Reading coefficients in another ring is a chain map. -/
lemma boundary_mapCoeffs (θ : EdgeTwist X R) (φ : R →+* R') (k : ℕ)
    (c : TwistedChains X R (k + 1)) :
    mapCoeffs φ k (θ.boundary k c) = (θ.mapRing φ).boundary k (mapCoeffs φ (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    simp only [mapCoeffs_single, EdgeTwist.boundary, linearCombination_single, map_smulₛₗ,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_one, RingHom.map_mul, map_pow, map_neg, map_one]
    rfl

/-- The chains within the empty set vanish. -/
lemma twistedWithin_empty {k : ℕ} : twistedWithin R (∅ : Set X) k = ⊥ := by
  refine eq_bot_iff.2 fun c hc ↦ (Submodule.mem_bot R).2 ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ ↦ ?_)
  exact hc hσ ⟨simplexVertex 0, rfl⟩

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The homology of a pair with coefficients read in another ring. -/
def changeRing (φ : R →+* R') (A B : Set X) (k : ℕ) :
    θ.PairHomology A B k →ₛₗ[φ] (θ.mapRing φ).PairHomology A B k :=
  relMap (mapCoeffs φ) (fun _ _ h ↦ mapCoeffs_mem_within φ h)
    (fun _ _ h ↦ mapCoeffs_mem_within φ h) (boundary_mapCoeffs θ φ) k

section Localization

variable (M : Submonoid R) [Algebra R R'] [IsLocalization M R']

omit θ in
/-- A chain whose image lies within a set is carried into it by a denominator. -/
lemma exists_smul_mem_within {B : Set X} {k : ℕ} {c : TwistedChains X R k}
    (hc : mapCoeffs (algebraMap R R') k c ∈ twistedWithin R' B k) :
    ∃ s ∈ M, s • c ∈ twistedWithin R B k := by
  classical
  have h : ∀ σ : SingularSimplex X k, ∃ s ∈ M, ¬ Set.range σ ⊆ B → s * c σ = 0 := fun σ ↦ by
    by_cases hσ : Set.range σ ⊆ B
    · exact ⟨1, M.one_mem, fun h ↦ (h hσ).elim⟩
    · have h0 : algebraMap R R' (c σ) = 0 := by
        by_contra h0
        exact hσ (hc (Finsupp.mem_support_iff.2 h0))
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M R' _).1 h0
      exact ⟨s, s.2, fun _ ↦ hs⟩
  choose s hsM hs using h
  refine ⟨∏ σ ∈ c.support, s σ, M.prod_mem fun σ _ ↦ hsM σ, fun τ hτ ↦ ?_⟩
  by_contra hnot
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hτ
  refine hτ ?_
  have hmem : τ ∈ c.support := Finsupp.mem_support_iff.2 fun h ↦ hτ (by rw [h, mul_zero])
  rw [← Finset.prod_erase_mul _ _ hmem, mul_assoc, hs τ hnot, mul_zero]

omit θ in
/-- Every chain over the localisation becomes, after multiplication by a denominator, the image
of a chain with no larger support. -/
lemma exists_mapCoeffs_eq_smul {k : ℕ} (c : TwistedChains X R' k) :
    ∃ (s : R) (c₀ : TwistedChains X R k), s ∈ M ∧ c₀.support ⊆ c.support ∧
      mapCoeffs (algebraMap R R') k c₀ = algebraMap R R' s • c := by
  classical
  induction c using Finsupp.induction with
  | zero => exact ⟨1, 0, M.one_mem, subset_rfl, by simp⟩
  | single_add σ a c hσ ha ih =>
    obtain ⟨s, c₀, hs, hsupp, heq⟩ := ih
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj M a
    refine ⟨s * t, single σ (s * r) + (t : R) • c₀, M.mul_mem hs t.2, fun τ hτ ↦ ?_, ?_⟩
    · rw [Finsupp.support_single_add hσ ha, Finset.mem_cons]
      by_cases h : τ = σ
      · exact Or.inl h
      · refine Or.inr (hsupp (Finsupp.mem_support_iff.2 fun h0 ↦ ?_))
        rw [Finsupp.mem_support_iff] at hτ
        exact hτ (by simp [h0, Finsupp.single_eq_of_ne h])
    · rw [map_add, map_smulₛₗ, mapCoeffs_single, heq, map_mul, map_mul, smul_add, smul_single,
        smul_eq_mul, smul_smul, ← hrt]
      congr 1
      · rw [mul_assoc, mul_comm a]
      · rw [mul_comm]

/-- Along a localisation, a class of a pair that vanishes is killed by a denominator. -/
theorem exists_smul_eq_zero_of_changeRing {A B : Set X} {k : ℕ} {z : θ.PairHomology A B k}
    (hz : θ.changeRing (algebraMap R R') A B k z = 0) : ∃ s ∈ M, s • z = 0 := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective z
  rw [changeRing, relMap_relClass, relClass_eq_zero] at hz
  obtain ⟨w', hw', h⟩ := hz
  obtain ⟨s, w, hs, hsupp, heq⟩ := exists_mapCoeffs_eq_smul M w'
  have hw : w ∈ twistedWithin R A (k + 1) := fun σ hσ ↦ hw' (hsupp hσ)
  have hmem : mapCoeffs (algebraMap R R') k (s • c - θ.boundary k w) ∈ twistedWithin R' B k := by
    rw [map_sub, map_smulₛₗ, boundary_mapCoeffs, heq, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h
  obtain ⟨u, hu, hmem'⟩ := exists_smul_mem_within M hmem
  refine ⟨u * s, M.mul_mem hu hs, ?_⟩
  rw [← map_smul, relClass_eq_zero]
  refine ⟨u • w, Submodule.smul_mem _ _ hw, ?_⟩
  simpa [smul_sub, smul_smul] using hmem'

/-- Along a localisation, every class of a pair becomes one that comes from the smaller ring after
multiplication by a denominator. -/
theorem exists_changeRing_eq_smul {A B : Set X} {k : ℕ}
    (y : (θ.mapRing (algebraMap R R')).PairHomology A B k) :
    ∃ (s : R) (z : θ.PairHomology A B k), s ∈ M ∧
      θ.changeRing (algebraMap R R') A B k z = algebraMap R R' s • y := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective y
  obtain ⟨s, c₀, hs, hsupp, heq⟩ := exists_mapCoeffs_eq_smul M c
  have hmem : c₀ ∈ twistedWithin R A k :=
    fun σ hσ ↦ mem_of_mem_relCycles hc (hsupp hσ)
  have key : ∃ (u : R), u ∈ M ∧
      u • c₀ ∈ relCycles θ.boundary (twistedWithin R A) (twistedWithin R B) k := by
    cases k with
    | zero => exact ⟨1, M.one_mem, Submodule.smul_mem _ _ hmem⟩
    | succ m =>
      have hd : mapCoeffs (algebraMap R R') m (θ.boundary m c₀) ∈ twistedWithin R' B m := by
        rw [boundary_mapCoeffs, heq, map_smul]
        exact Submodule.smul_mem _ _ hc.2
      obtain ⟨u, hu, hu'⟩ := exists_smul_mem_within M hd
      exact ⟨u, hu, Submodule.smul_mem _ _ hmem, by simpa [map_smul] using hu'⟩
  obtain ⟨u, hu, hcyc⟩ := key
  refine ⟨u * s, relClass _ _ _ k ⟨u • c₀, hcyc⟩, M.mul_mem hu hs, ?_⟩
  rw [changeRing, relMap_relClass, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  show mapCoeffs (algebraMap R R') k (u • c₀) = algebraMap R R' (u * s) • c
  rw [map_smulₛₗ, heq, smul_smul, map_mul]

end Localization

end EdgeTwist

end Canon

end
