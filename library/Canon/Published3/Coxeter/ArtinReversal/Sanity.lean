/-
Tests for the reversal of an Artin monoid.
-/
import Canon.Published3.Coxeter.ArtinReversal

/-!
# Tests for the reversal of an Artin monoid

* The reversal is an anti-automorphism that reads words backwards and fixes the generators, the only
  one, and an involution.
* It sends the simple element of `w` to that of `w⁻¹`, and is not the identity in type `A₂`.
-/

namespace Published3.Coxeter.ArtinReversalSanity

open ArtinMonoid CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B}

/-- The reversal fixes the generators. -/
theorem reverse_generator (s : B) : reverse (generator M s) = generator M s := rfl

/-- The reversal is an anti-homomorphism. -/
theorem reverse_mul (x y : ArtinMonoid M) : reverse (x * y) = reverse y * reverse x := by
  rw [reverse, map_mul]
  rfl

/-- The reversal reads words backwards. -/
theorem reverse_prod (ω : List B) :
    reverse (ω.map (generator M)).prod = (ω.reverse.map (generator M)).prod := by
  induction ω with
  | nil => rfl
  | cons s ω ih => simp [ih, reverse_generator, reverse_mul]

theorem exists_word (x : ArtinMonoid M) : ∃ ω : List B, x = (ω.map (generator M)).prod := by
  have h : x ∈ Submonoid.closure (Set.range (generator M)) :=
    (PresentedMonoid.closure_range_of (braidRel M)).symm ▸ Submonoid.mem_top x
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨[s], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ω, rfl⟩ := hx
    obtain ⟨ω', rfl⟩ := hy
    exact ⟨ω ++ ω', by simp⟩

/-- The reversal is an involution. -/
theorem reverse_reverse (x : ArtinMonoid M) : reverse (reverse x) = x := by
  obtain ⟨ω, rfl⟩ := exists_word x
  rw [reverse_prod, reverse_prod, List.reverse_reverse]

/-- The reversal is the only anti-homomorphism that fixes the generators. -/
theorem eq_reverse {f : ArtinMonoid M → ArtinMonoid M} (h1 : f 1 = 1)
    (hm : ∀ x y, f (x * y) = f y * f x) (hf : ∀ s, f (generator M s) = generator M s) :
    f = reverse := by
  funext x
  obtain ⟨ω, rfl⟩ := exists_word x
  rw [reverse_prod]
  induction ω with
  | nil => exact h1
  | cons s ω ih => simp [hm, hf, ih]

/-- The reversal sends the simple element of `w` to that of `w⁻¹`. -/
theorem reverse_simpleElement (w : M.Group) :
    reverse (simpleElement M w) = simpleElement M w⁻¹ := by
  obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced w
  rw [simpleElement_wordProd M hω, ← wordProd_reverse,
    simpleElement_wordProd M hω.reverse, reverse_prod]

/-- In type `A₂` the products of the two generators are different and are exchanged. -/
theorem reverse_typeA :
    reverse (generator (.A 2) 0 * generator (.A 2) 1) = generator (.A 2) 1 * generator (.A 2) 0 ∧
      generator (.A 2) 0 * generator (.A 2) 1 ≠ generator (.A 2) 1 * generator (.A 2) 0 := by
  refine ⟨reverse_mul _ _, fun h => ?_⟩
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  let φ : ArtinMonoid (.A 2) →* (CoxeterMatrix.A 2).Group :=
    PresentedMonoid.lift cs.simple (by
      rintro _ _ ⟨s, t, -, -, rfl, rfl⟩
      simpa [FreeMonoid.lift_ofList, wordProd] using cs.wordProd_braidWord_eq s t)
  have h1 : cs.simple 0 * cs.simple 1 = cs.simple 1 * cs.simple 0 := by
    have h2 := congrArg φ h
    rwa [φ.map_mul, φ.map_mul] at h2
  have h3 := (simple_mul_simple_pow_eq_one_iff cs 0 1 2).1 (by
    rw [pow_two]
    nth_rw 2 [h1]
    simp [mul_assoc])
  exact absurd h3 (by decide)

end Published3.Coxeter.ArtinReversalSanity
