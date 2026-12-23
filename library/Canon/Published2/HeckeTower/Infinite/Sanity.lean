/-
Tests for the inductive limit of the tower of Hecke algebras of type A.
-/
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Published2.HeckeTower.Infinite
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the Hecke algebra on infinitely many strands

The limit contains the algebra on `n` strands for every `n`, is the union of these algebras and is
equal to none of them.  Over a finite field it is countable, unlike the product of the stages.
Compatible homomorphisms out of the stages extend to it in one way, and its characters are the roots
of the quadratic relation.
-/

namespace Published2.HeckeTower.InfiniteSanity

open HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The algebra is the direct limit of the tower. -/
theorem infiniteAlgebra_eq :
    InfiniteAlgebra R a b = DirectLimit (HeckeAlgebraB R a b) fun _ _ h => incl a b h :=
  rfl

/-- Every element comes from a finite number of strands. -/
theorem exists_stage (y : InfiniteAlgebra R a b) : ∃ (n : ℕ) (x : HeckeAlgebraB R a b n),
    toLimit a b n x = y :=
  exists_toLimit_eq a b y

/-- The algebra on `n` strands is contained in the limit, compatibly with the maps of the tower. -/
theorem stage_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (toLimit a b n : HeckeAlgebraB R a b n → InfiniteAlgebra R a b) ∧
      ∀ x : HeckeAlgebraB R a b m, toLimit a b n (incl a b h x) = toLimit a b m x :=
  ⟨toLimit_injective a b n, toLimit_incl a b h⟩

/-- Over a nonzero ring the limit is larger than each stage: the last generator on `n + 2` strands
does not come from `n + 1` strands. -/
theorem stage_not_surjective [Nontrivial R] (n : ℕ) : ¬ Function.Surjective
    (toLimit a b (n + 1) : HeckeAlgebraB R a b (n + 1) → InfiniteAlgebra R a b) := by
  intro h
  obtain ⟨x, hx⟩ := h (toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n)))
  rw [← toLimit_incl a b (Nat.le_succ (n + 1))] at hx
  exact T_last_notMem_range_incl a b n ⟨x, toLimit_injective a b (n + 2) hx⟩

/-- Over the field with two elements the limit is countable, because it is a countable union of
finite algebras. -/
theorem countable_zmod : Countable (InfiniteAlgebra (ZMod 2) 0 1) := by
  have h (n : ℕ) : Countable (HeckeAlgebraB (ZMod 2) 0 1 n) := by
    have := HeckeAlgebraB.free (ZMod 2) 0 1 n
    have := HeckeAlgebraB.finite (ZMod 2) 0 1 n
    exact (Module.Free.chooseBasis (ZMod 2) (HeckeAlgebraB (ZMod 2) 0 1 n)).equivFun.toEquiv
      |>.countable_iff.2 inferInstance
  refine Function.Surjective.countable (α := Σ n, HeckeAlgebraB (ZMod 2) 0 1 n)
    (f := fun x => toLimit 0 1 x.1 x.2) fun y => ?_
  obtain ⟨n, x, hx⟩ := exists_toLimit_eq 0 1 y
  exact ⟨⟨n, x⟩, hx⟩

/-- It is infinite, because it contains the infinitely many generators. -/
theorem infinite_zmod : Infinite (InfiniteAlgebra (ZMod 2) 0 1) := by
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  refine Infinite.of_injective
    (fun n : ℕ => toLimit (0 : ZMod 2) 1 (n + 2) (T 0 1 (n := n + 2) (Fin.last n))) ?_
  have h (m n : ℕ) (hmn : m < n) :
      toLimit (0 : ZMod 2) 1 (m + 2) (T 0 1 (n := m + 2) (Fin.last m)) ≠
        toLimit (0 : ZMod 2) 1 (n + 2) (T 0 1 (n := n + 2) (Fin.last n)) := by
    intro h
    rw [← toLimit_incl 0 1 (show m + 2 ≤ n + 1 by omega),
      ← toLimit_incl 0 1 (Nat.le_succ (n + 1))] at h
    exact T_last_notMem_range_incl 0 1 n ⟨_, toLimit_injective 0 1 (n + 2) h⟩
  intro m n hmn
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd hmn (h m n hlt)
  · exact heq
  · exact absurd hmn.symm (h n m hgt)

/-- Homomorphisms out of the stages that are compatible with the tower are the restrictions of
exactly one homomorphism out of the limit. -/
theorem existsUnique_lift {A : Type*} [Semiring A] [Algebra R A]
    (φ : ∀ n, HeckeAlgebraB R a b n →ₐ[R] A)
    (hφ : ∀ m n (h : m ≤ n) (x : HeckeAlgebraB R a b m), φ n (incl a b h x) = φ m x) :
    ∃! ψ : InfiniteAlgebra R a b →ₐ[R] A, ∀ n x, ψ (toLimit a b n x) = φ n x :=
  ⟨DirectLimit.Algebra.lift (HeckeAlgebraB R a b) (fun _ _ h => incl a b h) A φ hφ,
    fun _ _ => rfl, fun ψ hψ => AlgHom.ext fun y => by
      obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b y
      exact hψ n x⟩

/-- The algebra has a character exactly when the quadratic relation has a root: every generator is
sent to the same root. -/
theorem nonempty_character_iff :
    Nonempty (InfiniteAlgebra R a b →ₐ[R] R) ↔ ∃ r : R, r * r = a * r + b := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ (toLimit a b 2 (T a b (n := 2) 0)), ?_⟩
    rw [← map_mul, ← map_mul, T_mul_self, map_add, map_smul, map_add, map_smul, AlgHom.commutes,
      AlgHom.commutes]
    rfl
  · rintro ⟨r, hr⟩
    exact ⟨limitCharacter a b r hr⟩

/-- Over the integers, with the relation `x ^ 2 = 2 x + 3` the algebra has a character, and with
the relation `x ^ 2 = 3 x + 2` it has none. -/
theorem character_int : Nonempty (InfiniteAlgebra ℤ 2 3 →ₐ[ℤ] ℤ) ∧
    ¬ Nonempty (InfiniteAlgebra ℤ 3 2 →ₐ[ℤ] ℤ) := by
  rw [nonempty_character_iff, nonempty_character_iff]
  refine ⟨⟨3, by norm_num⟩, ?_⟩
  rintro ⟨r, hr⟩
  rcases le_or_gt r (-1) with h | h
  · nlinarith
  · rcases le_or_gt 4 r with h' | h'
    · nlinarith
    · interval_cases r <;> omega

end Published2.HeckeTower.InfiniteSanity
